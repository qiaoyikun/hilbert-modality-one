import HilbertModality

/- Checks for the classification and the disjoint lists, with all parameters free. -/
namespace RevisionReview
open HilbertModality

theorem rows (H : HF) :
    (FiniteShape H ↔ Admissible H ∧ FinitelyManyClasses H) ∧
    (OneShape H ↔ Admissible H ∧ ModalityExactly H 1) ∧
    (FiniteShape H ∨ OneShape H ↔ Admissible H ∧ ModalityAtMost H 1) ∧
    ¬ (FiniteShape H ∧ OneShape H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have ht := finiteTemplate_of_shape h
      exact ⟨admissible_templates (.inl ht), ht.finite⟩
    · rintro ⟨ha, hf⟩
      exact (finiteTemplate_iff_shape H).mp ((intrinsicFiniteClassification H ha).mp hf)
  · constructor
    · intro h
      have ht := oneTemplate_of_shape h
      exact ⟨admissible_templates (.inr ht), ht.modality⟩
    · rintro ⟨ha, ho⟩
      exact (modality_one_iff_shape ha).mp ho
  · constructor
    · intro h
      have ha := admissible_templates (H := H) (h.imp finiteTemplate_of_shape oneTemplate_of_shape)
      exact ⟨ha, (modality_at_most_one_iff_shape ha).mpr h⟩
    · rintro ⟨ha, hu⟩
      exact (modality_at_most_one_iff_shape ha).mp hu
  · rintro ⟨hf, ho⟩
    exact finite_one_disjoint H ⟨finiteTemplate_of_shape hf, oneTemplate_of_shape ho⟩

theorem narrow_range (k s : ℕ) (hk : 3 ≤ k) :
    Admissible (narrow k s) ∧
    (ModalityExactly (narrow k s) 2 ↔
      (k = 3 ∧ s = 1) ∨ (k = 4 ∧ s = 2) ∨ (3 ≤ s ∧ s + 7 ≤ 2*k)) :=
  ⟨narrow_admissible hk s, exactTwoStatement k s hk⟩

#print axioms rows
#print axioms narrow_range
end RevisionReview
