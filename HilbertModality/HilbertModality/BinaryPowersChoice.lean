import HilbertModality.BinaryColumns

/-! Avoid finitely many prescribed directions while choosing a nonzero last power. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}
local notation (name := phiUDAll) "φ" => algebraMap ℂ A.carrier

theorem powers (h : Gen A x y) (J : Ideal A.carrier) (n : ℕ)
    (hp : ∀ i j : ℕ, i+j = n → x^i*y^j ∈ J) : maximal A^n ≤ J := by
  suffices aux : ∀ (k : ℕ) (t : A.carrier),
      (∀ i j : ℕ, i+j = k → x^i*y^j*t ∈ J) → ∀ u ∈ maximal A^k, u*t ∈ J by
    simpa only [mul_one] using aux n 1 (by simpa only [mul_one] using hp)
  intro k
  induction k with
  | zero =>
    intro t ht u _
    exact Ideal.mul_mem_left _ _ (by simpa using ht 0 0 rfl)
  | succ k ih =>
    intro t ht u hu
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on (C := fun v ↦ v*t ∈ J) hu ?_
      (fun _ _ ha hb ↦ by dsimp only;rw [add_mul];exact J.add_mem ha hb)
    intro a ha b hb
    obtain ⟨p,q,rfl⟩ := h.write b hb
    rw [show a*(p*x+q*y)*t = p*(a*(x*t))+q*(a*(y*t)) by ring]
    refine J.add_mem (Ideal.mul_mem_left _ _ (ih (x*t) ?_ _ ha))
      (Ideal.mul_mem_left _ _ (ih (y*t) ?_ _ ha))
    · intro i j hij
      convert ht (i+1) j (by omega) using 1
      rw [pow_succ];ring
    intro i j hij
    convert ht i (j+1) (by omega) using 1
    rw [pow_succ];ring

open Polynomial in
theorem choosePower (h : Gen A x y) (he : maximal A^e ≠ ⊥) (P : Polynomial ℂ) (hp : P ≠ 0) :
    ∃ t : ℂ, P.eval t ≠ 0 ∧ (y+φ t*x)^e ≠ 0 := by
  by_contra! hn
  apply he
  apply bot_unique
  apply powers h
  intro i j hij
  rw [Ideal.mem_bot]
  by_contra ho
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show x^i*y^j ∉ (⊥ : Submodule ℂ A.carrier) from ho)
  let c (k : ℕ) : ℂ := f (x^k*y^(e-k)) * (e.choose k)
  let Q : Polynomial ℂ := ∑ k ∈ Finset.range (e+1), C (c k) * Polynomial.X^k
  have heval (t : ℂ) : Q.eval t = f ((y+φ t*x)^e) := by
    rw [add_comm,add_pow,map_sum]
    unfold Q
    rw [Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul,eval_C,eval_pow,eval_X,c,mul_pow,← map_pow]
    rw [show (φ (t^k)*x^k*y^(e-k)*↑(e.choose k)) =
        t^k • ((↑(e.choose k):ℂ) • (x^k*y^(e-k))) by
      simp only [Algebra.smul_def, map_natCast,nsmul_eq_mul];ring]
    simp only [map_smul,smul_eq_mul]
    ring
  have hz : P*Q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,heval,eval_zero]
    by_cases ht : P.eval t = 0
    · exact mul_eq_zero_of_left ht _
    rw [hn _ ht,map_zero,mul_zero]
  have hv := (mul_eq_zero.mp hz).resolve_left hp
  have hc : Q.coeff i = c i := by
    simp [Q,Polynomial.finset_sum_coeff,coeff_C_mul,coeff_X_pow,Finset.sum_ite_eq,
      show i < e+1 by omega]
  simp only [hv,Polynomial.coeff_zero,c,show e-i = j by omega] at hc
  exact mul_ne_zero hf (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : i ≤ e)).ne') hc.symm

end HilbertModality.Binary.Lifting
