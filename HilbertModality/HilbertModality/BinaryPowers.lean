import HilbertModality.ScalarLayer

/-! The generator x controls the powers from the second one onwards.
As soon as there are at least two final ones, x generates the entire tail. -/
noncomputable section
namespace HilbertModality.Binary
open Module

variable {A : LocalModel} {x y : A.carrier} {e t : ℕ}

def Direction (A : LocalModel) (x : A.carrier) : Prop :=
  maximal A ^ 2 = Ideal.span {x} * maximal A

theorem direction (h : Gen A x y) (hy : ∃ p ∈ maximal A, x*p = y^2) : Direction A x := by
  let J := Ideal.span {x} * maximal A
  have hx (v) (hv : v ∈ maximal A) : x*v ∈ J :=
    Ideal.mem_span_singleton_mul.mpr ⟨v,hv,rfl⟩
  have h2 : y^2 ∈ J := Ideal.mem_span_singleton_mul.mpr hy
  unfold Direction
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) (Ideal.mul_mono
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h.left)) le_rfl)
  intro u hu v hv
  obtain ⟨a,b,rfl⟩ := h.write _ hu
  obtain ⟨c,d,rfl⟩ := h.write _ hv
  rw [show (a*x+b*y)*(c*x+d*y) = a*(x*(c*x+d*y)) + (b*c)*(x*y) + (b*d)*y^2 by ring]
  exact J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ (hx _ hv))
    (Ideal.mul_mem_left _ _ (hx _ h.right))) (Ideal.mul_mem_left _ _ h2)

theorem Direction.step (h : Direction A x) (i : ℕ) :
    maximal A ^ (i+2) = Ideal.span {x} * maximal A ^ (i+1) := by
  rw [pow_add,show maximal A ^ 2 = _ from h,pow_succ,mul_left_comm]

theorem Direction.powers (h : Direction A x) (i : ℕ) :
    maximal A ^ (i+1) = Ideal.span {x^i} * maximal A := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h.step i,ih,← mul_assoc,Ideal.span_singleton_mul_span_singleton,← pow_succ']

theorem Direction.principal (h : Direction A x) (hx : x ∈ maximal A)
    (hn : maximal A ^ (e+1) = ⊥) (he : maximal A ^ e ≠ ⊥) (ht : t+2 ≤ e)
    (hr : layerRank A (t+1) = 1) :
    maximal A ^ (t+1) = Ideal.span {x^(t+1)} := by
  have hne : x^(t+1) ∉ maximal A ^ (t+2) := by
    intro hz
    have hl : maximal A ^ (t+2) ≤ maximal A ^ (t+3) := by
      exact (h.powers (t+1)).le.trans ((Ideal.mul_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)) le_rfl).trans_eq
        (pow_succ (maximal A) (t+2)).symm)
    have hm := Scalar.lift_le hn (t+2) ⊥ (by rw [bot_sup_eq];exact hl)
    exact he (eq_bot_iff.mpr ((Ideal.pow_le_pow_right ht).trans hm))
  exact Scalar.principal hx hn hr hne

theorem Direction.nonzero (h : Direction A x) (ht : t+1 ≤ e)
    (he : maximal A ^ e ≠ ⊥) (hr : maximal A ^ (t+1) = Ideal.span {x^(t+1)}) :
    x^e ≠ 0 := by
  have hi (n) (hn : t+1 ≤ n) : maximal A ^ n = Ideal.span {x^n} := by
    induction n,hn using Nat.le_induction with
    | base => exact hr
    | succ n hn ih =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [h.step i,ih,Ideal.span_singleton_mul_span_singleton,← pow_succ']
  intro hz
  apply he
  rw [hi e ht,hz,Ideal.span_singleton_eq_bot.mpr rfl]

end HilbertModality.Binary
