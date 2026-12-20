import HilbertModality.TripleReduce

/-! Binary cubics as relations in the generators, with contragredient substitutions. -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module
variable {A : LocalModel} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def Form (A : LocalModel) (a b c d : ℂ) : Prop :=
  ∃ x y z, Gen A x y z ∧
    x^2 = algebraMap ℂ A.carrier a*y^3 + 3*algebraMap ℂ A.carrier b*y^2*z +
      3*algebraMap ℂ A.carrier c*y*z^2 + algebraMap ℂ A.carrier d*z^3

theorem Form.flip (h : Form A a b c d) : Form A d c b a := by
  obtain ⟨x,y,z,hg,h⟩ := h
  exact ⟨_,_,_,hg.flip,by linear_combination h⟩

theorem Form.mix (h : Form A a b c d) (t : ℂ) :
    Form A (a+3*t*b+3*t^2*c+t^3*d) (b+2*t*c+t^2*d) (c+t*d) d := by
  obtain ⟨x,y,z,hg,h⟩ := h
  refine ⟨_,_,_,(hg.flip.mix (-φ t)).flip,?_⟩
  simp only [map_add,map_mul,map_pow,map_ofNat]
  linear_combination h

theorem Form.scale (h : Form A a b c d) {t : ℂ} (ht : t ≠ 0) :
    Form A (t^3*a) (t^2*b) (t*c) d := by
  obtain ⟨x,y,z,hg,h⟩ := h
  have ht' := (isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map φ
  refine ⟨_,_,_,(hg.swap.scale ht').swap,?_⟩
  have hy : φ t * (φ (t⁻¹) * y) = y := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
  rw [← hy] at h
  simp only [map_mul,map_pow]
  linear_combination h

theorem Form.reduce (h : Form A a b c d) :
    ∃ i k, Bit i ∧ Bit k ∧ Form A i 0 k 0 :=
  reduce_binary_cubic (Form A) Form.flip Form.scale Form.mix h

end HilbertModality.Ternary.Defect
