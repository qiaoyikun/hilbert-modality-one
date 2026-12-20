import HilbertModality.TernaryOutputs
import HilbertModality.TernaryRelations
import HilbertModality.QuadraticBounds

/-! The finite list is exact in every case of socle degree two. -/
namespace HilbertModality

theorem ternary_finite : FinitelyManyClasses [1,3,2] ∧ FinitelyManyClasses [1,3,4] :=
  ⟨finite_132,finite_134⟩

theorem quadratic_finite_iff {H : HF} (ha : Admissible H) (he : lastDegree H = 2) :
    FinitelyManyClasses H ↔ FiniteTemplate H := by
  refine ⟨finite_quadratic_necessary ha he,fun hf ↦ ?_⟩
  by_cases h32 : H = [1,3,2]
  · exact h32.symm ▸ finite_132
  by_cases h34 : H = [1,3,4]
  · exact h34.symm ▸ finite_134
  exact (finite_quadratic_iff ha he h32 h34).mpr hf

theorem quadratic_zero_iff {H : HF} (ha : Admissible H) (he : lastDegree H = 2) :
    ModalityExactly H 0 ↔ FiniteTemplate H :=
  (finitenessCriterion _ ha).trans (quadratic_finite_iff ha he)

theorem quadratic_finite_modality {H : HF} (ha : Admissible H) (he : lastDegree H = 2)
    (hf : FiniteTemplate H) : ModalityExactly H 0 :=
  (quadratic_zero_iff ha he).mpr hf

end HilbertModality
