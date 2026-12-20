import HilbertModality.ReducedBounds
import HilbertModality.SevenFinite
import HilbertModality.EightFinite
import HilbertModality.NineFinite
import HilbertModality.TenFinite

/-! Sufficiency of the entire finite list. The equivalence with the remaining
bounds retains the lower bounds needed to exclude all other functions. -/
namespace HilbertModality
open TopLayer LargeEmbedding

theorem modality_1232_tail (s : ℕ) (hs : s = 2 ∨ 4 ≤ s) :
    ModalityExactly ([1,2,3,2] ++ block 1 s) 0 := by
  apply f7_modality
  simpa [f7,block] using hs

theorem modality_123_plateau (u : ℕ) (hl : 1 ≤ u) (hu : u ≤ 3) :
    ModalityExactly ([1,2,3] ++ block 3 u) 0 := by
  apply f8_modality
  simp [f8,block,hl,hu]

theorem modality_132_tail (s : ℕ) :
    ModalityExactly ([1,3,2] ++ block 1 s) 0 := by
  apply f9_modality
  simp [f9,block]

theorem modality_13_plateau (t : ℕ) (ht : 2 ≤ t) (hm : t % 3 ≠ 1) :
    ModalityExactly ([1,3] ++ block 2 t) 0 := by
  apply f10_modality
  simp [f10,block,ht,hm]

theorem MiddleFiniteRows.finite {H : HF} (h : MiddleFiniteRows H) :
    FinitelyManyClasses H := by
  rcases h with h|h|h|h
  · exact f7_finite h
  · exact f8_finite h
  · exact f9_finite h
  · exact f10_finite h

theorem FiniteTemplate.finite {H : HF} (h : FiniteTemplate H) : FinitelyManyClasses H := by
  by_cases hm : MiddleFiniteRows H
  · exact hm.finite
  exact finite_except_middle h hm

theorem FiniteTemplate.modality {H : HF} (h : FiniteTemplate H) : ModalityExactly H 0 :=
  (finitenessCriterion H (admissible_templates (.inl h))).mpr h.finite

theorem residual_finite :
    FinitelyManyClasses [1,3,2] ∧ FinitelyManyClasses [1,3,4] ∧
      ∀ H, FiniteTemplate H → ¬FirstFiniteRows H → 3 ≤ lastDegree H → FinitelyManyClasses H :=
  ⟨finite_132,finite_134,fun _ h _ _ ↦ h.finite⟩

def PositiveBounds : Prop :=
  (∀ H, LaterOneRows H → ModalityAtMost H 1) ∧
  (∀ n L q, LaterOneRows (seq n L q) → 1 ≤ L.length → ¬ FullPenultimate (seq n L q) →
    LayerGap n L q 1 → ¬(2 ≤ n ∧ rowA (seq 2 L q) = true) → ModalityAtLeast (seq n L q) 1) ∧
  ResidualOffList ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem reducedBounds_iff_positive : ReducedBounds ↔ PositiveBounds :=
  ⟨fun h ↦ h.2,fun h ↦ ⟨fun _ hm _ ↦ hm.finite,h⟩⟩

theorem residualBounds_iff_positive : ResidualBounds ↔ PositiveBounds :=
  residualBounds_iff_reduced.trans reducedBounds_iff_positive

theorem classification_iff_positive : ClassificationStatement ↔ PositiveBounds :=
  classification_iff_reduced.trans reducedBounds_iff_positive

end HilbertModality
