import HilbertModality.StemValid
import HilbertModality.RowNonzero

noncomputable section
namespace HilbertModality.Rows.Stem
open TopLayer

def values (f : Row) := f {1,2} = 0 ∧ f {0,2} = 0 ∧ f {1,1} + f {2,2} = 0

theorem in_plane {f : Row} (hf : f ∈ ({delta (P 2),delta (M 2),R} : Set Row)) : values f := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl <;> norm_num [values,P,M,R,delta,two_eq]

theorem span_plane {f : Row} (hf : f ∈ Submodule.span ℂ {delta (P 2),delta (M 2),R}) :
    values f := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact in_plane hf
  | zero => simp [values]
  | add x y _ _ hx hy =>
    simp only [values,Pi.add_apply,hx.1,hy.1,hx.2.1,hy.2.1,zero_add,true_and]
    rw [add_add_add_comm,hx.2.2,hy.2.2,zero_add]
  | smul c x _ hx =>
    simp only [values,Pi.smul_apply,hx.1,hx.2.1,smul_zero,true_and,← smul_add,hx.2.2]

theorem pull_one {n : ℕ} (A : Subst n) (i : ℕ) (f : Row) :
    pull A {i} f = ∑ j, A i j * f {j.val} := by
  simpa only [pull_zero,smul_eq_mul] using pull_cons A f i 0

theorem p2 (A : Subst 3) (i j : ℕ) : pull A {i,j} (delta (P 2)) = A i 0 * A j 0 := by
  norm_num [pull_cons,pull_one,Fin.sum_univ_succ,delta,P,two_eq]

theorem m2 (A : Subst 3) (i j : ℕ) :
    pull A {i,j} (delta (M 2)) = A i 0 * A j 1 + A i 1 * A j 0 := by
  norm_num [pull_cons,pull_one,Fin.sum_univ_succ,delta,M,P,two_eq]

theorem r2 (A : Subst 3) (i j : ℕ) :
    pull A {i,j} R = A i 1 * A j 1 - A i 2 * A j 2 := by
  norm_num [pull_cons,pull_one,Fin.sum_univ_succ,delta,R,two_eq]
  ring

section
variable {H : HF} {c c' : ℂ} {B : Model H (data H c)} {C : Model H (data H c')}
  (h : Shape H) {u : Arrow B C} {A : TopLayer.Mat 3 3}
include h

theorem constraint (hu : u.Has (sub A)) {f : Row}
    (hf : f ∈ ({delta (P 2),delta (M 2),R} : Set Row)) : values (fun a ↦ pull (sub A) a f) := by
  have ht : f ∈ data H c' 2 := by rw [quad h];exact hf
  obtain ⟨w,hw,he⟩ := u.transport hu (valid h _) (by decide : 0 < 2)
    (read (by decide) ht) ((valid h _).support _ (by decide) f ht)
  rw [quad h] at hw
  simpa only [values,he _ (by decide : ({1,2} : W).card = 2),
    he _ (by decide : ({0,2} : W).card = 2),he _ (by decide : ({1,1} : W).card = 2),
    he _ (by decide : ({2,2} : W).card = 2)] using span_plane hw

theorem tangent (hu : u.Has (sub A)) :
    sub A 0 0 ≠ 0 ∧ sub A 1 0 = 0 ∧ sub A 2 0 = 0 ∧
    sub A 2 1 = 0 ∧ sub A 1 2 = 0 ∧ sub A 2 2 ≠ 0 ∧ (sub A 1 1)^2 = (sub A 2 2)^2 := by
  have hp := constraint h hu (f := delta (P 2)) (by simp)
  have hm := constraint h hu (f := delta (M 2)) (by simp)
  have hr := constraint h hu (f := R) (by simp)
  simp only [values,p2,m2,r2] at hp hm hr
  have hz : sub A 1 0 = 0 ∧ sub A 2 0 = 0 := by
    rcases mul_eq_zero.mp hp.1 with hh|hh
    · exact ⟨hh,by simpa [hh] using hp.2.2⟩
    · exact ⟨by simpa [hh] using hp.2.2,hh⟩
  have h₀ : sub A 0 0 ≠ 0 := by
    obtain ⟨i,hi⟩ := hu.column (low h c') 0
    match i with
    | 0 => exact hi
    | 1 => exact (hi hz.1).elim
    | 2 => exact (hi hz.2).elim
    | i+3 => simp [sub] at hi
  have h₂₁ : sub A 2 1 = 0 := (mul_eq_zero.mp (by
    simpa [hz.2] using hm.2.1 : sub A 0 0 * sub A 2 1 = 0)).resolve_left h₀
  have h₂ : sub A 2 2 ≠ 0 := by
    obtain ⟨i,hi⟩ := hu.row (low h c) (by decide : 2 < 3)
    fin_cases i
    · exact (hi hz.2).elim
    · exact (hi h₂₁).elim
    · exact hi
  have h₁₂ : sub A 1 2 = 0 := (mul_eq_zero.mp (by
    simpa [h₂₁] using hr.1 : sub A 1 2 * sub A 2 2 = 0)).resolve_right h₂
  refine ⟨h₀,hz.1,hz.2,h₂₁,h₁₂,h₂,?_⟩
  simpa [h₁₂,h₂₁,sq,← sub_eq_add_neg,sub_eq_zero] using hr.2.2

end

section
variable {H : HF} {c : ℂ} (h : Shape H)
include h

theorem top_rel (B : Model H (data H c)) :
    B.val {1,2} = B.val (P (lastDegree H)) ∧
    B.val {1,1} + B.val {2,2} = c • B.val (P (lastDegree H)) := by
  have hl := h.len
  have hp : stem H c (lastDegree H) (P (lastDegree H)) = 1 := by
    rw [stem_at (by rw [pc];omega),delta,if_pos rfl]
  have hv (k) (hk : 0 < k) (f) (hf : f ∈ data H c k) :
      f {1,2} = f (P (lastDegree H)) ∧
      f {1,1} + f {2,2} = c * f (P (lastDegree H)) := by
    rcases decomp h hk hf with ⟨ht,hz⟩|⟨rfl,rfl⟩
    · rw [hz,mul_zero]
      by_cases he : k = 2
      · subst k; rw [quad h] at hf
        exact ⟨(in_plane hf).1,(in_plane hf).2.2⟩
      rw [ht _ (by simp;omega),ht _ (by simp;omega),ht _ (by simp;omega),add_zero]
      exact ⟨rfl,rfl⟩
    rw [hp,stem,if_pos rfl,Pi.add_apply,Pi.add_apply,Pi.add_apply,
      sp _ _ (by simp;omega),sp _ _ (by simp;omega),sp _ _ (by simp;omega)]
    norm_num [T,delta,two_eq]
  constructor
  · apply B.test
    intro k hk f hf L hL
    rw [hL _ (by simp),hL _ (by rw [pc];omega)]
    exact (hv k hk f hf).1
  apply B.test
  intro k hk f hf L hL
  rw [map_add,map_smul,hL _ (by simp),hL _ (by simp),hL _ (by rw [pc];omega)]
  exact (hv k hk f hf).2

omit h in
theorem hidden {B : Model H (data H c)} {L} (hl : B.Records L (stem H c (lastDegree H)))
    {i : ℕ} (hi : i ≠ 0) (s : ℂ) : Invisible B L (s • B.val {i}) 1 := by
  apply invisible
  intro a ha
  have hn : i ::ₘ a ≠ P (lastDegree H) := fun he ↦
    hi ((Multiset.eq_replicate.mp he).2 i (Multiset.mem_cons_self _ _))
  rw [map_smul,LinearMap.smul_apply,B.tab _ _ (by simp) (by omega),
    Multiset.singleton_add,map_smul,hl _ (by simp),stem_at (by rw [Multiset.card_cons];omega),
    delta,if_neg hn,smul_zero]

theorem reader (B : Model H (data H c)) :
    ∃ L, B.Records L (stem H c (lastDegree H)) ∧ L (B.val (P (lastDegree H))) = 1 := by
  have he := h.len
  obtain ⟨L,hL⟩ := B.pick (by omega) (stem_mem c he le_rfl)
  refine ⟨L,hL,?_⟩
  rw [hL _ (by rw [pc];omega),stem_at (by rw [pc];omega),delta,if_pos rfl]

end

variable {H : HF} {c c' : ℂ} {B : Model H (data H c)} {C : Model H (data H c')}
  (h : Shape H)
include h

theorem invariant (u : Arrow B C) : c^2 = c'^2 := by
  obtain ⟨A,hA⟩ := u.matrix (letters h B) (letters h C)
  obtain ⟨_,h₁,h₂,h₃,h₄,hf,hs⟩ := tangent h hA
  let b := sub A 1 1
  let f := sub A 2 2
  have hx : u.g (B.val {1}) - b • C.val {1} ∈ powerFromOne C.law 1 := by
    simpa [Model.lin,Fin.sum_univ_succ,h₁,h₄,b] using hA 1
  have hz : u.g (B.val {2}) - f • C.val {2} ∈ powerFromOne C.law 1 := by
    simpa [Model.lin,Fin.sum_univ_succ,h₂,h₃,f] using hA 2
  obtain ⟨L,hL,ht⟩ := reader h C
  obtain ⟨J,hJ,he⟩ := u.functional (change h B) L (by
    intro z hz;rw [C.mem.2.2.2.1,Submodule.mem_bot] at hz; simp [hz])
  have hhigh : C.val (P (lastDegree H)) ∈ powerFromOne C.law (lastDegree H-1) :=
    C.positive (by rw [pc];have := h.len;omega)
  have hj := hJ _ hhigh
  rw [ht,mul_one] at hj
  have hX := hidden hL (by decide : 1 ≠ (0:ℕ)) b
  have hZ := hidden hL (by decide : 2 ≠ (0:ℕ)) f
  have hxz := he {1} {2} 0 0 _ _ rfl rfl rfl hx hz hZ hX
  have hxx := he {1} {1} 0 0 _ _ rfl rfl rfl hx hx hX hX
  have hzz := he {2} {2} 0 0 _ _ rfl rfl rfl hz hz hZ hZ
  have h₅ := congrArg J (top_rel h C).2
  rw [map_add,map_smul,hj,smul_eq_mul] at h₅
  have hm (i j : ℕ) : C.law (C.val {i}) (C.val {j}) = C.val (i ::ₘ {j}) := by
    rw [C.tab _ _ (by simp) (by simp),Multiset.singleton_add]
  simp only [map_smul,LinearMap.smul_apply,hm,smul_eq_mul,correction,Multiset.singleton_add,
    T,Pi.add_apply,Pi.smul_apply,delta,two_eq] at hxz hxx hzz
  norm_num at hxz hxx hzz
  rw [if_neg (by norm_num [two_eq])] at hxx
  have ht' : C.val (1 ::ₘ {2}) = C.val (P (lastDegree H)) := (top_rel h C).1
  rw [ht',hj] at hxz
  have hn : (lastDegree H:ℂ) - 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show lastDegree H ≠ 2 by have := h.len;omega)
  let t := L (u.g (B.val (P (lastDegree H))))
  have he₁ : b*f = t := by
    apply mul_left_cancel₀ hn
    unfold t
    linear_combination hxz
  have he₂ : f^2 * c' = c*t := by
    apply mul_left_cancel₀ hn
    unfold t
    change b^2 = f^2 at hs
    linear_combination hxx + hzz - f^2 * h₅ - J (C.val (1 ::ₘ {1})) * hs
  have he₃ := congrArg (fun z : ℂ ↦ z^2) he₂
  change b^2 = f^2 at hs
  change (f^2*c')^2 = (c*t)^2 at he₃
  rw [← he₁,mul_pow,mul_pow,mul_pow,hs] at he₃
  apply mul_left_cancel₀ (pow_ne_zero 4 (show f ≠ 0 from hf))
  linear_combination -he₃

theorem lower : ModalityAtLeast H 1 := by
  refine distinguish (fun n ↦ data H (n:ℂ)) (fun n ↦ valid h _) ?_
  intro i j B C u
  have ht := invariant h u
  have hq : i^2 = j^2 := by exact_mod_cast ht
  nlinarith
end HilbertModality.Rows.Stem
