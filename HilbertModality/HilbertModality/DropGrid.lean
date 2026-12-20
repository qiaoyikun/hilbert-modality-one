import HilbertModality.DropLaw
import HilbertModality.Narrow

/-! Separate cutoffs for the two chains. Indices start at zero. -/
noncomputable section
namespace HilbertModality.Drop
open Module

section
variable {e k d i j r s : ℕ} (B : Frame e k d)

def allowed (i j : ℕ) : Words e k → Prop
  | .inl a => i ≤ a.val
  | .inr (.inl a) => j ≤ a.val
  | .inr (.inr _) => False

def grid (i j : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (B '' {a | allowed i j a})

theorem entry {v} (hv : v ∈ grid B i j) {a} (ha : ¬allowed i j a) :
    B.repr v a = 0 := by
  by_contra hh
  exact ha (B.mem_span_image.mp hv (Finsupp.mem_support_iff.mpr hh))

theorem pmem {a} (ha : i ≤ a) : P B a ∈ grid B i j := by
  unfold P
  split
  · exact Submodule.subset_span ⟨.inl ⟨a,by omega⟩,ha,rfl⟩
  · exact Submodule.zero_mem _

theorem mmem {a} (ha : j ≤ a) : M B a ∈ grid B i j := by
  unfold M
  split
  · exact Submodule.subset_span ⟨.inr (.inl ⟨a,by omega⟩),ha,rfl⟩
  · exact Submodule.zero_mem _

theorem anti (hi : r ≤ i) (hj : s ≤ j) : grid B i j ≤ grid B r s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  refine Submodule.subset_span ⟨a,?_,rfl⟩
  change allowed i j a at ha
  change allowed r s a
  rcases a with a|a|a <;> simp only [allowed] at * <;> omega

theorem rank (i j : ℕ) : finrank ℂ (grid B i j) = (e-i)+(k-j) := by
  let f : Fin (e-i) ⊕ Fin (k-j) → {a : Words e k // allowed i j a}
    | .inl a => ⟨.inl ⟨a.val+i,by omega⟩,show i ≤ a.val+i by omega⟩
    | .inr a => ⟨.inr (.inl ⟨a.val+j,by omega⟩),show j ≤ a.val+j by omega⟩
  have hb : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) <;> simp [f,Fin.ext_iff]
    · rintro ⟨a,ha⟩
      rcases a with a|a|a <;> simp only [allowed] at ha
      · exact ⟨.inl ⟨a.val-i,by omega⟩,by simp [f,Fin.ext_iff,Nat.sub_add_cancel ha]⟩
      · exact ⟨.inr ⟨a.val-j,by omega⟩,by simp [f,Fin.ext_iff,Nat.sub_add_cancel ha]⟩
  haveI := Fintype.ofEquiv _ (Equiv.ofBijective f hb)
  have hs : LinearIndependent ℂ (fun a : {a : Words e k // allowed i j a} ↦ B a.val) :=
    B.linearIndependent.comp _ Subtype.val_injective
  rw [grid,Set.image_eq_range]
  change finrank ℂ (Submodule.span ℂ
    (Set.range (fun a : {a : Words e k // allowed i j a} ↦ B a.val))) = _
  rw [finrank_span_eq_card hs,← Fintype.card_congr (Equiv.ofBijective f hb)]
  simp

theorem last (hi : e ≤ i) (hj : k ≤ j) : grid B i j = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [rank]
  omega

theorem line {v} (hv : v ∈ grid B (e-1) k) : ∃ a : ℂ, v = a • Xtop B := by
  have hl : grid B (e-1) k ≤ Submodule.span ℂ {Xtop B} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change allowed (e-1) k w at hw
    rcases w with w|w|w <;> simp only [allowed] at hw
    · rw [← P_fin,show w.val=e-1 by omega]
      exact Submodule.subset_span (Set.mem_singleton _)
    · omega
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hl hv)
  exact ⟨a,ha.symm⟩

end

variable {e k d i j r s : ℕ} (B : Frame e k d) (c : ℂ) (h : Fits e k)

theorem grid_mul {u v : Vec d} (hu : u ∈ grid B i j) (hv : v ∈ grid B r s)
    (ht : 1 ≤ j ∨ 1 ≤ s) :
    law B c u v ∈ grid B (i+r+1) (min (i+s+1) (j+r+1)) := by
  suffices hl : Submodule.map₂ (law B c) (grid B i j) (grid B r s) ≤
      grid B (i+r+1) (min (i+s+1) (j+r+1)) from hl (Submodule.apply_mem_map₂ _ hu hv)
  rw [grid,grid,Submodule.map₂_span_span,Submodule.span_le]
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change allowed i j a at ha
  change allowed r s b at hb
  change law B c (B a) (B b) ∈ _
  rw [on_basis]
  rcases a with a|a|a <;> rcases b with b|b|b <;> simp only [allowed,pair] at ha hb ⊢
  · apply pmem;omega
  · apply mmem;omega
  · apply mmem;omega
  · rw [if_neg (by omega)]
    exact Submodule.zero_mem _

theorem zkill {v} (hv : v ∈ grid B i j) (hj : 1 ≤ j) : law B c (Z B) v = 0 := by
  suffices grid B i j ≤ LinearMap.ker (law B c (Z B)) from this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change allowed i j a at ha
  change law B c (Z B) (B a) = 0
  rw [Z,on_basis]
  rcases a with a|a|a <;> simp only [allowed,pair] at ha ⊢
  rw [if_neg (by omega)]

include h in
theorem base (u v : Vec d) : law B c u v ∈ grid B 1 1 := by
  suffices hl : Submodule.map₂ (law B c) ⊤ ⊤ ≤ grid B 1 1 from
    hl (Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top)
  rw [← B.span_eq,Submodule.map₂_span_span,Submodule.span_le]
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  change law B c (B a) (B b) ∈ _
  rw [on_basis]
  have := h.lt
  have := h.lo
  have hx : Xtop B ∈ grid B 1 1 := pmem B (by omega)
  have hr : R B ∈ grid B 1 1 := mmem B (by omega)
  have ht := Submodule.add_mem _ hr hx
  rcases a with a|a|a <;> rcases b with b|b|b <;> simp only [pair,zzVec,yyVec]
  all_goals try split_ifs
  all_goals first | assumption | exact Submodule.zero_mem _ |
    exact Submodule.smul_mem _ _ hx | apply pmem;omega | apply mmem;omega

theorem decomp (u : Vec d) : ∃ a : ℂ, ∃ v ∈ grid B 0 0, u = a • Z B + v := by
  refine ⟨B.repr u (.inr (.inr ())),u - _ • Z B,?_,by abel⟩
  apply B.mem_span_image.mpr
  intro w hw
  change allowed 0 0 w
  rcases w with w|w|w <;> simp [allowed]
  simp [Finsupp.mem_support_iff,Z] at hw

include h in
theorem powers (n : ℕ) :
    powerFromOne (law B c) (n+1) = grid B (n+1) (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  rw [powerFromOne]
  have hlo : grid B n n ≤ powerFromOne (law B c) n := by
    cases n with
    | zero => rw [powerFromOne];exact le_top
    | succ n => rw [ih n (by omega)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,v,hv,rfl⟩
    cases n with
    | zero => exact base B c h u v
    | succ n =>
      rw [ih n (by omega)] at hv
      obtain ⟨a,w,hw,rfl⟩ := decomp B u
      rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
        zkill B c hv (by omega),smul_zero,zero_add]
      simpa using grid_mul B c hw hv (.inr (by omega))
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change allowed (n+1) (n+1) a at ha
    apply Submodule.subset_span
    rcases a with a|a|a <;> simp only [allowed] at ha
    · refine ⟨P B 0,P B (a.val-1),hlo (pmem B (by omega)),?_⟩
      rw [pp,show 0+(a.val-1)+1=a.val by omega,P_fin]
    · refine ⟨P B 0,M B (a.val-1),hlo (mmem B (by omega)),?_⟩
      rw [pm B c h,show 0+(a.val-1)+1=a.val by omega,M_fin]

theorem mem_X (D : Frame (k+s) k (radicalDim (narrow k s))) (hk : Fits (k+s) k) :
    law D c ∈ X (narrow k s) := by
  have := hk.lo
  refine ⟨by simp [wellFormed,narrow,block],comm D c,assoc D c hk,?_,?_⟩
  · rw [show lastDegree (narrow k s) = k+s-1+1 by simp [lastDegree,narrow,block];omega,
      powers D c hk,last D (by omega) (by omega)]
  · rintro (_|n) _
    · simp [powerFromOne,Vec,radicalDim]
    rw [powers D c hk,rank]
    change _ = ((List.replicate (k-1) 2 ++ List.replicate s 1).drop n).sum
    simp [List.drop_append_eq_append_drop,List.drop_replicate,List.sum_replicate]
    omega
end HilbertModality.Drop
