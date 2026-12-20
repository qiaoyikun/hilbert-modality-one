import HilbertModality.CubeGenerator

/-! With x²y=0 and m³=(x³), the other two mixed products of
degree three lie in the last power. -/
noncomputable section
namespace HilbertModality.Binary.Cubic
open Module
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}

theorem cube_form (h : Gen A x y) (hp : maximal A^3 = Ideal.span {x^3}) :
    ∃ z, Gen A x z ∧ x^2*z = 0 :=
  Scalar.shear (d := 2) h hp

theorem socle (h : Gen A x y) (hp : maximal A^3 = Ideal.span {x^3}) (hm : x^2*y = 0)
    (hd : 3 ≤ e) (he : maximal A^e ≠ ⊥) :
    x^e ≠ 0 ∧ x*y^2 ∈ maximal A^e ∧ y^3 ∈ maximal A^e := by
  have ht := Scalar.powers h hp hm
  have hne : x^e ≠ 0 := by
    intro hz
    exact he (by rw [ht _ hd,hz,Ideal.span_singleton_eq_bot.mpr rfl])
  have hz : x*y^2 ∈ maximal A^3 := by
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul h.left (Ideal.pow_mem_pow h.right 2)
  have hh := Scalar.in_top (d := 2) h.left hd ht hne hz (by linear_combination y*hm)
  refine ⟨hne,hh,Scalar.in_top (d := 2) h.left hd ht hne (Ideal.pow_mem_pow h.right 3) ?_⟩
  rw [hp] at hz
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hz
  rw [pow_succ,← mul_assoc,hv]
  linear_combination (x*v)*hm

end HilbertModality.Binary.Cubic
