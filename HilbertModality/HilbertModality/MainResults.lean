import HilbertModality.CountCorollary
import HilbertModality.IsomorphismClasses
import HilbertModality.OneShape
import HilbertModality.Terminal.Threshold

/-!
# Classification in terms of indexed shapes and parameter thresholds

See Terminal/Threshold.lean for the independent full-prefix calculation.
-/

namespace HilbertModality.MainResults

/-- The threshold of the abstract, with unmarked classes and arbitrary row indices. -/
theorem threshold {H : HF} (ha : Admissible H) :
    (Finite (IsomorphismClasses H) ↔ FiniteShape H) ∧
    (ModalityExactly H 0 ↔ FiniteShape H) ∧
    (ModalityExactly H 1 ↔ OneShape H) ∧
    (ModalityAtLeast H 2 ↔ ¬FiniteShape H ∧ ¬OneShape H) ∧
    (ModalityAtMost H 1 ↔ FiniteShape H ∨ OneShape H) :=
  ⟨(finite_isomorphism_classes ha).trans (finiteTemplate_iff_shape H),
   (finiteClassification H ha).trans (finiteTemplate_iff_shape H),
   modality_one_iff_shape ha, modality_at_least_two_iff_shape ha,
   modality_at_most_one_iff_shape ha⟩

/-- One parameter is attainable and two are impossible, in either formal model. -/
theorem one_parameter {H : HF} (ha : Admissible H) :
    (OneShape H ↔ FamilyAtLeast H 1 ∧ ¬FamilyAtLeast H 2) ∧
    (OneShape H ↔ PresentationAtLeast H 1 ∧ ¬PresentationAtLeast H 2) := by
  rw [← modality_one_iff_shape ha, ← familyThresholds, ← familyThresholds,
    ← presentationThresholds, ← presentationThresholds]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The embedding dimension bound is uniform in all block lengths, including row A. -/
theorem embedding_bound {H : HF} (ha : Admissible H) (h : ModalityExactly H 1) :
    embDim H ≤ 4 := by
  cases (modality_one_iff_shape ha).mp h with
  | a k s hk _ _ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [embDim, coeff, block, List.replicate_succ]
  | _ => simp [embDim, coeff]

/-- Both proportions condition on the same positive denominator. -/
theorem conditional_limits :
    (∀ l, Counts.a l = Counts.f l + Counts.g l) ∧
    (∀ l, 1 ≤ l → 0 < Counts.a l) ∧
    Filter.Tendsto (fun l ↦ (Counts.f l : ℝ) / Counts.a l) Filter.atTop (nhds (5/8)) ∧
    Filter.Tendsto (fun l ↦ (Counts.g l : ℝ) / Counts.a l) Filter.atTop (nhds (3/8)) :=
  ⟨Counts.a_eq, fun _ hl ↦ Counts.a_pos hl, Counts.limit_zero, Counts.limit_one⟩

end HilbertModality.MainResults
