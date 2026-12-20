import HilbertModality.FiniteClassification
import HilbertModality.PlateauBounds

/-! The entire lower bound one follows from the finite classification. -/
namespace HilbertModality
open TopLayer

theorem modalityAtLeast_one_iff {H : HF} (ha : Admissible H) :
    ModalityAtLeast H 1 ↔ ¬ FiniteTemplate H := by
  rw [← intrinsicFiniteClassification H ha,finitelyManyClasses_iff_not_one,not_not]

theorem OneTemplate.lower {H : HF} (h : OneTemplate H) : ModalityAtLeast H 1 :=
  (modalityAtLeast_one_iff (admissible_templates (.inr h))).mpr
    fun hf ↦ finite_one_disjoint H ⟨hf,h⟩

/-- After settling both implications for modality zero, only upper bounds
and off-list lower bounds of two remain in the earlier reduction. -/
def HigherModalityBounds : Prop :=
  (∀ t, 1 ≤ t → ModalityAtMost ([1,4] ++ block 2 t) 1) ∧
  (∀ H, LaterOneRows H → ¬TwoPlateau H → ModalityAtMost H 1) ∧
  (∀ n L q, Admissible (seq n L q) → ¬FiniteTemplate (seq n L q) → ¬OneTemplate (seq n L q) →
    1 ≤ L.length → FirstOutside n L q →
    (n ≤ 5 ∨ monomialCount (n-1) 2 < coeff (seq n L q) 2) →
    ¬KnownLowerRange (seq n L q) → LayerGap n L q 2 → ¬TwoPlateau (seq n L q) →
    ModalityAtLeast (seq n L q) 2) ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem plateauBounds_iff_higher : PlateauBounds ↔ HigherModalityBounds := by
  constructor
  · rintro ⟨hp,hu,_,ho,ht⟩
    exact ⟨hp,hu,ho,ht⟩
  rintro ⟨hp,hu,ho,ht⟩
  exact ⟨hp,hu,fun _ _ _ h _ _ _ _ _ ↦ (one_rows_split.mpr (.inr h)).lower,ho,ht⟩

theorem residualBounds_iff_higher : ResidualBounds ↔ HigherModalityBounds :=
  residualBounds_iff_plateau.trans plateauBounds_iff_higher

theorem classification_iff_higher : ClassificationStatement ↔ HigherModalityBounds :=
  classification_iff_plateau.trans plateauBounds_iff_higher

end HilbertModality
