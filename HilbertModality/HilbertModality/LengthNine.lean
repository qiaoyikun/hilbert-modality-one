import HilbertModality.FiniteClassification

/-! The small-length finite criteria are specializations of the unbounded one. -/
namespace HilbertModality

theorem length_nine_finite_iff {H : HF} (ha : Admissible H) :
    (hl : H.sum ≤ 9) → (FinitelyManyClasses H ↔ FiniteTemplate H) :=
  fun _ ↦ intrinsicFiniteClassification H ha

theorem length_eight_finite_iff {H : HF} (ha : Admissible H) (hl : H.sum ≤ 8) :
    FinitelyManyClasses H ↔ FiniteTemplate H :=
  length_nine_finite_iff ha (hl.trans (by decide))

end HilbertModality
