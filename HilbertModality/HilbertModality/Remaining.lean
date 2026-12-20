import HilbertModality.Residual
import HilbertModality.QuadraticFinite
import HilbertModality.BinaryResult
import HilbertModality.CubicFinite
import HilbertModality.QuarticFinite

/-! Remove the two ternary pencils and finite rows F4 through F6
from the obligations in ResidualBounds. Both bounds in row A are proved. -/
namespace HilbertModality
open TopLayer LargeEmbedding

def LaterFiniteRows (H : HF) : Prop :=
  f7 H = true ∨ f8 H = true ∨
  f9 H = true ∨ f10 H = true ∨ f11 H = true ∨ f12 H = true

theorem finite_rows_split {H : HF} :
    FiniteTemplate H ↔ FirstFiniteRows H ∨ f4 H = true ∨ f5 H = true ∨ f6 H = true ∨ LaterFiniteRows H := by
  simp only [FiniteTemplate,finiteTests,List.any_cons,List.any_nil,Bool.or_eq_true,
    FirstFiniteRows,LaterFiniteRows,beq_iff_eq,or_assoc,Bool.false_eq_true,or_false]

def LaterOneRows (H : HF) : Prop :=
  rowB H = true ∨ rowC H = true ∨ rowD H = true ∨
  rowE H = true ∨ rowF H = true ∨ rowG H = true

theorem one_rows_split {H : HF} : OneTemplate H ↔ rowA H = true ∨ LaterOneRows H := by
  simp only [OneTemplate,oneTests,List.any_cons,List.any_nil,Bool.or_eq_true,
    LaterOneRows,Bool.false_eq_true,or_false]

def RemainingBounds : Prop :=
  (∀ H, LaterFiniteRows H → 3 ≤ lastDegree H → FinitelyManyClasses H) ∧
  (∀ H, LaterOneRows H → ModalityAtMost H 1) ∧
  (∀ n L q, LaterOneRows (seq n L q) → 1 ≤ L.length → ¬ FullPenultimate (seq n L q) →
    LayerGap n L q 1 → ¬(2 ≤ n ∧ rowA (seq 2 L q) = true) → ModalityAtLeast (seq n L q) 1) ∧
  ResidualOffList ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem residualBounds_iff_remaining : ResidualBounds ↔ RemainingBounds := by
  constructor
  · rintro ⟨⟨_,_,hf⟩,hu,hl,hrest⟩
    refine ⟨?_,fun H h ↦ hu H (one_rows_split.mpr (.inr h)),
      fun n L q h he hp hg _ ↦ hl n L q (one_rows_split.mpr (.inr h)) he hp hg,hrest⟩
    intro H h he
    by_cases hh : FirstFiniteRows H
    · exact hh.finite
    exact hf H (finite_rows_split.mpr (.inr (.inr (.inr (.inr h))))) hh he
  · rintro ⟨hf,hu,hl,hrest⟩
    refine ⟨⟨finite_132,finite_134,?_⟩,fun H h ↦
      (one_rows_split.mp h).elim rowA_upper (hu H),?_,hrest⟩
    · intro H ht hn he
      rcases finite_rows_split.mp ht with h | h | h | h | h
      · exact (hn h).elim
      · exact f4_finite h
      · exact f5_finite h
      · exact f6_finite h
      · exact hf H h he
    · intro n L q h he hp hg
      rcases one_rows_split.mp h with ha | ht
      · exact rowA_lower ha
      by_cases hb : 2 ≤ n ∧ rowA (seq 2 L q) = true
      · exact rowA_extension (L := L ++ [q]) hb.1 hb.2
      exact hl n L q ht he hp hg hb

theorem classification_iff_remaining : ClassificationStatement ↔ RemainingBounds :=
  classification_iff_residual.trans residualBounds_iff_remaining

end HilbertModality
