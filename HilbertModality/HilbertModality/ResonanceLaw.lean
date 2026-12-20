import HilbertModality.MonomialLaw

/-! A weighted family on x, y, z with y² = x^(2r), xz = 0,
yz = x^e and z² = c x^(e−1)y. -/
noncomputable section
namespace HilbertModality.Resonance
section
open Module

structure Fits (e r : ℕ) : Prop where
  lo : 2 ≤ r
  degree : e+1 = 3*r

variable {d e : ℕ}
abbrev Words (e : ℕ) := Fin e ⊕ Fin e ⊕ Unit
abbrev Frame (e d : ℕ) := Basis (Words e) ℂ (Vec d)
variable (B : Frame e d) (r : ℕ) (c : ℂ)

def P (n : ℕ) : Vec d := if h : n < e then B (.inl ⟨n,h⟩) else 0
def M (n : ℕ) : Vec d := if h : n < e then B (.inr (.inl ⟨n,h⟩)) else 0

@[simp] theorem P_fin (i : Fin e) : P B i.val = B (.inl i) := by simp [P]
@[simp] theorem M_fin (i : Fin e) : M B i.val = B (.inr (.inl i)) := by simp [M]
theorem P_zero {i : ℕ} (hi : e ≤ i) : P B i = 0 := dif_neg (not_lt_of_ge hi)
theorem M_zero {i : ℕ} (hi : e ≤ i) : M B i = 0 := dif_neg (not_lt_of_ge hi)

def Z : Vec d := B (.inr (.inr ()))

def pair : Words e → Words e → Vec d
  | .inl i, .inl j => P B (i.val+j.val+1)
  | .inl i, .inr (.inl j) => M B (i.val+j.val+1)
  | .inr (.inl i), .inl j => M B (i.val+j.val+1)
  | .inr (.inl i), .inr (.inl j) => P B (i.val+j.val+(2*r-1))
  | .inr (.inl i), .inr (.inr _) => P B (i.val+(e-1))
  | .inr (.inr _), .inr (.inl j) => P B (j.val+(e-1))
  | .inr (.inr _), .inr (.inr _) => c • M B (e-1)
  | _, _ => 0

def law : Law d := B.constr ℂ (fun i ↦ B.constr ℂ (pair B r c i))

theorem on_basis (i j : Words e) : law B r c (B i) (B j) = pair B r c i j := by
  simp only [law,Basis.constr_basis]

theorem comm (u v : Vec d) : law B r c u v = law B r c v u := by
  have h : law B r c = LinearMap.flip (law B r c) := by
    apply B.ext
    intro i
    apply B.ext
    intro j
    change law B r c (B i) (B j) = law B r c (B j) (B i)
    rw [on_basis,on_basis]
    rcases i with i | i | _ <;> rcases j with j | j | _ <;> simp [pair,Nat.add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem pp (i j : ℕ) : law B r c (P B i) (P B j) = P B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show P B j = _ from P_fin B ⟨j,hj⟩,on_basis];rfl
    rw [P_zero B (le_of_not_gt hj),map_zero,P_zero B (by omega : e ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,P_zero B (by omega : e ≤ i+j+1)]

theorem pm (i j : ℕ) : law B r c (P B i) (M B j) = M B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show M B j = _ from M_fin B ⟨j,hj⟩,on_basis];rfl
    rw [M_zero B (le_of_not_gt hj),map_zero,M_zero B (by omega : e ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,M_zero B (by omega : e ≤ i+j+1)]

theorem mp (i j : ℕ) : law B r c (M B i) (P B j) = M B (i+j+1) := by
  rw [comm,pm,Nat.add_comm j i]

theorem mm (i j : ℕ) : law B r c (M B i) (M B j) =
    P B (i+j+(2*r-1)) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [show M B i = _ from M_fin B ⟨i,hi⟩,show M B j = _ from M_fin B ⟨j,hj⟩,on_basis];rfl
    rw [M_zero B (le_of_not_gt hj),map_zero,P_zero B (by omega : e ≤ i+j+(2*r-1))]
  rw [M_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,
    P_zero B (by omega : e ≤ i+j+(2*r-1))]

theorem pz (i : ℕ) : law B r c (P B i) (Z B) = 0 := by
  unfold P Z
  split
  · rw [on_basis];rfl
  · simp

theorem zp (i : ℕ) : law B r c (Z B) (P B i) = 0 := by rw [comm,pz]

theorem mz (i : ℕ) : law B r c (M B i) (Z B) = P B (i+(e-1)) := by
  by_cases hi : i < e
  · rw [show M B i = _ from M_fin B ⟨i,hi⟩,Z,on_basis];rfl
  rw [M_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,P_zero B (by omega : e ≤ i+(e-1))]

theorem zm (i : ℕ) : law B r c (Z B) (M B i) = P B (i+(e-1)) := by rw [comm,mz]

theorem zz : law B r c (Z B) (Z B) = c • M B (e-1) := by rw [Z,on_basis];rfl

end

variable {e d r : ℕ} (B : Frame e d) (c : ℂ) (h : Fits e r)
theorem z_fin (i : Unit) : Z B = B (.inr (.inr i)) := rfl

include h in
theorem assoc (u v w : Vec d) :
    law B r c (law B r c u v) w = law B r c u (law B r c v w) := by
  let m := law B r c
  have h₁ (i j : Words e) : m (m (B i) (B j)) = (m (B i)).comp (m (B j)) := by
    apply B.ext
    intro k
    change law B r c (law B r c (B i) (B j)) (B k) =
      law B r c (B i) (law B r c (B j) (B k))
    have := h.lo
    have := h.degree
    rcases i with i | i | _ <;> rcases j with j | j | _ <;> rcases k with k | k | _ <;>
      simp only [← P_fin,← M_fin,← z_fin,pp,pm,mp,mm,pz,zp,mz,zm,zz,map_zero,
        LinearMap.zero_apply,map_smul,LinearMap.smul_apply] <;>
      try simp only [P_zero B (by omega : e ≤ e-1+(e-1)),smul_zero]
    all_goals
      first
      | (apply congrArg (P B); omega)
      | (apply congrArg (M B); omega)
      | (rw [P_zero B (by omega)] <;> simp)
      | (rw [M_zero B (by omega)] <;> simp)
  have h₂ (i : Words e) :
      (LinearMap.flip m w).comp (m (B i)) = (m (B i)).comp (LinearMap.flip m w) :=
    B.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : (LinearMap.flip m w).comp (LinearMap.flip m v) = LinearMap.flip m (m v w) :=
    B.ext fun i ↦ DFunLike.congr_fun (h₂ i) v
  exact DFunLike.congr_fun h₃ u
end HilbertModality.Resonance

/-! Ordinary and weighted degree filtrations on the radical. -/
namespace HilbertModality.Resonance
open Module
variable {e d w n l i j r : ℕ} (B : Frame e d)

def wt (w : ℕ) : Words e → ℕ :=
  Sum.elim (fun i ↦ i.val+1) (Sum.elim (fun j ↦ j.val+w) (fun _ ↦ 2*w-1))
abbrev High (e w n : ℕ) := {a : Words e // n ≤ wt w a}
def F (w n : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (Set.range (fun a : High e w n ↦ B a.val))

theorem basic {a : Words e} (ha : n ≤ wt w a) : B a ∈ F B w n :=
  Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩

theorem pure_mem (hi : n ≤ i+1) : P B i ∈ F B w n := by
  unfold P
  split
  · exact basic B hi
  · exact Submodule.zero_mem _

theorem mixed_mem (hi : n ≤ i+w) : M B i ∈ F B w n := by
  unfold M
  split
  · exact basic B hi
  · exact Submodule.zero_mem _

theorem anti (hl : l ≤ n) : F B w n ≤ F B w l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact basic B (hl.trans a.property)

theorem first (hw : 1 ≤ w) : F B w 1 = ⊤ := by
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  apply basic
  rcases a with a | a | a <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] <;> omega

theorem last (hw : e < n) (hm : e+w ≤ n) (hz : 2*w ≤ n) : F B w n = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  rcases a with a | a | a <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at ha <;> omega

theorem entry {v : Vec d} (hv : v ∈ F B w n) {a : Words e} (ha : wt w a < n) :
    B.repr v a = 0 := by
  have hs : v ∈ Submodule.span ℂ (B '' {j | n ≤ wt w j}) := by
    rw [Set.image_eq_range]
    exact hv
  by_contra he
  exact ha.not_ge (B.mem_span_image.mp hs (Finsupp.mem_support_iff.mpr he))

theorem mul (c : ℂ) (h : Fits e r) (hw : w ≤ r)
    {u v : Vec d} (hu : u ∈ F B w i) (hv : v ∈ F B w j) :
    law B r c u v ∈ F B w (i+j) := by
  suffices hl : Submodule.map₂ (law B r c) (F B w i) (F B w j) ≤ F B w (i+j) from
    hl (Submodule.apply_mem_map₂ _ hu hv)
  rw [F, F, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨⟨a,ha⟩,rfl⟩, _, ⟨⟨b,hb⟩,rfl⟩, rfl⟩
  change law B r c (B a) (B b) ∈ F B w (i+j)
  rw [on_basis]
  have := h.lo
  have := h.degree
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [wt,Sum.elim_inl,Sum.elim_inr,pair] at ha hb ⊢
  · apply pure_mem;omega
  · apply mixed_mem;omega
  · exact Submodule.zero_mem _
  · apply mixed_mem;omega
  · apply pure_mem;omega
  · apply pure_mem;omega
  · exact Submodule.zero_mem _
  · apply pure_mem;omega
  · exact Submodule.smul_mem _ _ (mixed_mem B (by omega))

end HilbertModality.Resonance

/-! Compute the ordinary powers before using the auxiliary weight. -/
namespace HilbertModality.Resonance
open Module
variable {e d r t : ℕ} (B : Frame e d) (c : ℂ)

theorem powers (h : Fits e r) (n : ℕ) :
    powerFromOne (law B r c) n = F B 1 (n+1) := by
  have hr := h.lo
  induction n with
  | zero => rw [powerFromOne,first B le_rfl]
  | succ n ih =>
    rw [powerFromOne,ih]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,v,hv,rfl⟩
      have hu : u ∈ F B 1 1 := by rw [first B le_rfl];trivial
      rw [show n+1+1 = 1+(n+1) by omega]
      exact mul B c h (by omega) hu hv
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi⟩,rfl⟩
      apply Submodule.subset_span
      rcases i with i | i | i <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hi
      · refine ⟨P B 0,P B (i.val-1),pure_mem B (by omega),?_⟩
        rw [pp,show 0+(i.val-1)+1=i.val by omega,P_fin]
      · refine ⟨P B 0,M B (i.val-1),mixed_mem B (by omega),?_⟩
        rw [pm,show 0+(i.val-1)+1=i.val by omega,M_fin]
      · omega

private def shift (e n : ℕ) : Fin (e-(n+1)) ⊕ Fin (e-(n+1)) → High e 1 (n+2)
  | .inl i => ⟨.inl ⟨i.val+(n+1),by omega⟩,by simp only [wt,Sum.elim_inl];omega⟩
  | .inr i => ⟨.inr (.inl ⟨i.val+(n+1),by omega⟩),by
    simp only [wt,Sum.elim_inr,Sum.elim_inl];omega⟩

theorem rank (n : ℕ) : finrank ℂ (F B 1 (n+2)) = 2*(e-(n+1)) := by
  have hb : Function.Bijective (shift e n) := by
    constructor
    · rintro (i|i) (j|j) <;> simp [shift,Fin.ext_iff]
    · rintro ⟨i,hi⟩
      rcases i with i | i | i <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hi
      · exact ⟨.inl ⟨i.val-(n+1),by omega⟩,by
          simp [shift,Fin.ext_iff,Nat.sub_add_cancel (by omega : n+1 ≤ i.val)]⟩
      · exact ⟨.inr ⟨i.val-(n+1),by omega⟩,by
          simp [shift,Fin.ext_iff,Nat.sub_add_cancel (by omega : n+1 ≤ i.val)]⟩
      · omega
  have hs : LinearIndependent ℂ (fun i : High e 1 (n+2) ↦ B i.val) :=
    B.linearIndependent.comp _ Subtype.val_injective
  rw [F,finrank_span_eq_card hs,← Fintype.card_congr (Equiv.ofBijective _ hb)]
  simp [two_mul]

def H (t : ℕ) : HF := [1,3] ++ block 2 t

theorem mem_X (hf : wellFormed (H t) = true)
    (D : Frame (t+1) (radicalDim (H t))) (h : Fits (t+1) r) :
    law D r c ∈ X (H t) := by
  refine ⟨hf,comm D r c,assoc D c h,?_,?_⟩
  · rw [show lastDegree (H t) = t+1 by simp [lastDegree,H,block],
      powers D c h,last D (by omega) (by omega) (by omega)]
  · rintro (_|n) _
    · simp [powerFromOne,Vec,radicalDim]
    rw [powers D c h,rank]
    change _ = ((List.replicate t 2).drop n).sum
    simp [List.drop_replicate,List.sum_replicate]
    omega

end HilbertModality.Resonance
