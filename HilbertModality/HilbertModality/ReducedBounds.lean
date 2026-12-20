import HilbertModality.Remaining
import HilbertModality.DefectFinite

/-! Eliminate F11 and F12 from the finite part of the classification.
The other four groups of obligations are those of RemainingBounds. -/
namespace HilbertModality
open TopLayer LargeEmbedding

theorem modality_1357 : ModalityExactly [1,3,5,7] 0 := f11_modality (by decide)

theorem modality_136_tail (s : ℕ) (hs : 2 ≤ s) :
    ModalityExactly ([1,3,6] ++ block 1 s) 0 := by
  apply f12_modality
  simp [f12,block,hs]

def MiddleFiniteRows (H : HF) : Prop :=
  f7 H = true ∨ f8 H = true ∨ f9 H = true ∨ f10 H = true

theorem later_finite_split (H : HF) :
    LaterFiniteRows H ↔ MiddleFiniteRows H ∨ f11 H = true ∨ f12 H = true := by
  simp only [LaterFiniteRows,MiddleFiniteRows,or_assoc]

theorem finite_except_middle {H : HF} (ht : FiniteTemplate H) (hm : ¬MiddleFiniteRows H) :
    FinitelyManyClasses H := by
  rcases finite_rows_split.mp ht with h|h|h|h|h
  · exact h.finite
  · exact f4_finite h
  · exact f5_finite h
  · exact f6_finite h
  rcases (later_finite_split H).mp h with h|h|h
  · exact (hm h).elim
  · exact f11_finite h
  · exact f12_finite h

def ReducedBounds : Prop :=
  (∀ H, MiddleFiniteRows H → 3 ≤ lastDegree H → FinitelyManyClasses H) ∧
  (∀ H, LaterOneRows H → ModalityAtMost H 1) ∧
  (∀ n L q, LaterOneRows (seq n L q) → 1 ≤ L.length → ¬ FullPenultimate (seq n L q) →
    LayerGap n L q 1 → ¬(2 ≤ n ∧ rowA (seq 2 L q) = true) → ModalityAtLeast (seq n L q) 1) ∧
  ResidualOffList ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem remainingBounds_iff_reduced : RemainingBounds ↔ ReducedBounds := by
  constructor
  · rintro ⟨hf,rest⟩
    exact ⟨fun H h ↦ hf H ((later_finite_split H).mpr (.inl h)),rest⟩
  · rintro ⟨hf,rest⟩
    refine ⟨?_,rest⟩
    intro H h he
    rcases (later_finite_split H).mp h with h|h|h
    · exact hf H h he
    · exact f11_finite h
    · exact f12_finite h

theorem residualBounds_iff_reduced : ResidualBounds ↔ ReducedBounds :=
  residualBounds_iff_remaining.trans remainingBounds_iff_reduced

theorem classification_iff_reduced : ClassificationStatement ↔ ReducedBounds :=
  classification_iff_residual.trans residualBounds_iff_reduced

end HilbertModality
