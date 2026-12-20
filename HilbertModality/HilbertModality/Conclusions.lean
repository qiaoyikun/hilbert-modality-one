import HilbertModality.Admissibility
import HilbertModality.Cases
import HilbertModality.TemplateAdmissible
import HilbertModality.Chart
import HilbertModality.Boundary

/-!
# Equivalent reductions of the classification

These equivalences separate the boundary cases from the row estimates.
The final estimates in `HigherClassification` also prove these bounds directly.
-/

namespace HilbertModality

/-- All numerical rows already have a local model and a lex quotient. -/
theorem template_realizations {H : HF} (h : FiniteTemplate H ∨ OneTemplate H) :
    Realizable H ∧ HasLexQuotient H ∧ (X H).Nonempty ∧ (Y H).Nonempty := by
  have ha := admissible_templates h
  exact ⟨ha.realizable, ha.hasLexQuotient, ha.nonempty_X, ha.nonempty_Y⟩

/-- On these boundary cases the two lists give the correct answer. -/
theorem boundary_classification {H : HF} (ha : Admissible H)
    (hb : embDim H ≤ 1 ∨ lastDegree H ≤ 1 ∨ coeff H 2 ≤ 1) :
    ModalityExactly H 0 ∧ FiniteTemplate H ∧ ¬OneTemplate H := by
  have hf : FirstFiniteRows H := by
    by_contra h
    simp only [FirstFiniteRows, not_or, Bool.not_eq_true] at h
    obtain ⟨hn,he,hm⟩ := ha.boundary h.1 h.2.1 h.2.2.1
    omega
  exact ⟨hf.modality, hf.template, fun ho ↦ finite_one_disjoint H ⟨hf.template,ho⟩⟩

/-- For functions off both lists it suffices to treat these numerical ranges. -/
def OffListBound : Prop :=
  ∀ H, Admissible H → ¬FiniteTemplate H → ¬OneTemplate H →
    2 ≤ embDim H → 2 ≤ lastDegree H → 2 ≤ coeff H 2 →
    (lastDegree H = 2 → 3 ≤ embDim H ∧ coeff H 2 + 2 ≤ monomialCount (embDim H) 2) →
    ModalityAtLeast H 2

theorem remainingCases_iff : RemainingCases ↔ OffListBound := by
  refine ⟨fun h H ha hf ho _ _ _ _ ↦ h H ha hf ho, ?_⟩
  intro h H ha hf ho
  obtain ⟨hn,he,hm,hq⟩ := ha.off_finite_boundary hf
  exact h H ha hf ho hn he hm hq

/-- One direction per list, the lower bound outside both lists, and an
upper bound only on the narrow subfamily with the stated index ranges. -/
def ClassificationRemainder : Prop :=
  (∀ H, FiniteTemplate H → ¬FirstFiniteRows H → FinitelyManyClasses H) ∧
  (∀ H, OneTemplate H → ModalityExactly H 1) ∧
  OffListBound ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem classification_reduction : ClassificationStatement ↔ ClassificationRemainder := by
  constructor
  · intro h
    refine ⟨fun H hf _ ↦ (h.2.2.2.2.2 H (admissible_templates (.inl hf))).mpr hf,
      fun H ho ↦ (h.2.1 H (admissible_templates (.inr ho))).mpr ho,
      remainingCases_iff.mp h.2.2.1, ?_⟩
    intro k s hk ht
    exact ((h.exactTwoStatement k s hk).mpr (exactTwoRange_iff.mp ht)).2
  · rintro ⟨h0,h1,hr,hu⟩
    refine classification_of_bounds ?_ (fun H _ ↦ h1 H) (remainingCases_iff.mpr hr) hu
    intro H ha hf
    by_cases h : FirstFiniteRows H
    · exact h.modality
    · exact (finitenessCriterion H ha).mpr (h0 H hf h)

/-- Only positive thresholds on loci with infinitely many classes remain,
in addition to orbit shifts on the indicated nonempty loci. -/
def PresentationRemainder : Prop :=
  ∀ H, Admissible H → 2 ≤ lastDegree H → OrbitShift H ∧
    (¬ FinitelyManyClasses H → UnionShift H ∧
      (∀ r, ModalityAtLeast H (r + 1) ↔ PresentationAtLeast H (r + 1)) ∧
      (∀ r, ModalityAtLeast H (r + 1) ↔ FamilyAtLeast H (r + 1)))

theorem Realizable.admissible {H : HF} (hr : Realizable H) : Admissible H :=
  (admissible_iff_realizable hr.choose_spec.1).mpr hr

theorem presentation_remainder_iff : PresentationStatement ↔ PresentationRemainder := by
  rw [presentation_reduction_ge_two]
  exact ⟨fun h H ha ↦ h H ha.realizable, fun h H hr ↦ h H hr.admissible⟩

/-- The complete conjunction follows exactly when the two remaining groups
of obligations hold. The exact-two clause follows from the classification. -/
theorem fiveStatements_iff : FiveStatements ↔ PresentationRemainder ∧ ClassificationRemainder := by
  constructor
  · rintro ⟨_,_,hp,hc,_⟩
    exact ⟨presentation_remainder_iff.mp hp, classification_reduction.mp hc⟩
  · rintro ⟨hp,hc⟩
    have h := classification_reduction.mpr hc
    exact ⟨admissibilityStatement, finitenessCriterion, presentation_remainder_iff.mpr hp,
      h, h.exactTwoStatement⟩

end HilbertModality
