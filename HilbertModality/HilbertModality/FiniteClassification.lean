import HilbertModality.BinaryInfinitude
import HilbertModality.TernaryInfinitude
import HilbertModality.FourResult
import HilbertModality.FiniteReduction

/-! Finite isomorphism type for admissible Hilbert functions over ℂ. -/
namespace HilbertModality

/-- All outstanding lower bounds in the finite classification. -/
theorem remainingInfinitude : RemainingInfinitude :=
  Rows.Defect.reduce Rows.binaryInfinitude Rows.ternaryInfinitude Rows.Four.lower

/-- Finitely many isomorphism classes occur exactly for the field and F1–F12. -/
theorem intrinsicFiniteClassification : IntrinsicFiniteClassification :=
  intrinsicFiniteClassification_iff_remainingInfinitude.mpr remainingInfinitude

/-- Equivalently, the field and F1–F12 exhaust the admissible functions of modality zero. -/
theorem finiteClassification : FiniteClassification :=
  finiteClassification_iff_intrinsic.mpr intrinsicFiniteClassification

end HilbertModality
