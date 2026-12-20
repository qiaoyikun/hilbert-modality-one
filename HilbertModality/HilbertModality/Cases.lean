import HilbertModality.Disjoint
import HilbertModality.Narrow
import HilbertModality.OneRelation
import HilbertModality.StretchedFinite

/-!
# Logical dependencies of the classification

The first four finite cases are unconditional. In the rest of the table,
a one-way result on each row and a lower bound off the lists imply both
directions. The narrow exact-two result then requires just an upper bound.
-/
namespace HilbertModality

def FirstFiniteRows (H : HF) : Prop :=
  H = [1] ∨ f1 H = true ∨ f2 H = true ∨ f3 H = true

theorem FirstFiniteRows.modality {H : HF} (h : FirstFiniteRows H) : ModalityExactly H 0 := by
  rcases h with rfl | h | h | h
  · exact field_modality
  · exact f1_modality h
  · exact f2_modality h
  · exact f3_modality h

theorem FirstFiniteRows.template {H : HF} (h : FirstFiniteRows H) : FiniteTemplate H := by
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, Bool.or_eq_true,
    beq_iff_eq]
  exact h.elim Or.inl fun h ↦ Or.inr (h.elim Or.inl fun h ↦
    Or.inr (h.elim Or.inl (fun hh ↦ Or.inr (Or.inl hh))))

theorem FirstFiniteRows.finite {H : HF} (h : FirstFiniteRows H) : FinitelyManyClasses H :=
  ((modality_zero_iff H).mp h.modality).2

theorem finiteClassification_iff_intrinsic :
    FiniteClassification ↔ IntrinsicFiniteClassification :=
  ⟨fun h H ha ↦ (finitenessCriterion H ha).symm.trans (h H ha),
    fun h H ha ↦ (finitenessCriterion H ha).trans (h H ha)⟩

theorem atMost_one_iff {H : HF} (ha : Admissible H) :
    ModalityAtMost H 1 ↔ ModalityExactly H 0 ∨ ModalityExactly H 1 := by
  constructor
  · intro h
    by_cases h1 : ModalityAtLeast H 1
    · exact Or.inr ⟨h1,h⟩
    · exact Or.inl ⟨ha.modality_ge_zero,h1⟩
  · exact fun h ↦ h.elim (fun h0 h2 ↦ h0.2 (modalityAtLeast_mono (by decide : 1 ≤ 2) h2))
      (fun h1 ↦ h1.2)

theorem classification_of_cases (h0 : FiniteClassification) (h1 : OneClassification)
    (h2 : NarrowComplement) : ClassificationStatement := by
  have ht : ThresholdClassification := fun H ha ↦
    (atMost_one_iff ha).trans (or_congr (h0 H ha) (h1 H ha))
  refine ⟨h0,h1,?_,ht,h2,finiteClassification_iff_intrinsic.mp h0⟩
  intro H ha nf no
  by_contra hu
  exact ((ht H ha).mp hu).elim nf no

theorem classification_iff_cases :
    ClassificationStatement ↔ FiniteClassification ∧ OneClassification ∧ NarrowComplement :=
  ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2.2.2.1⟩, fun h ↦ classification_of_cases h.1 h.2.1 h.2.2⟩

theorem classification_of_bounds
    (h0 : ∀ H, Admissible H → FiniteTemplate H → ModalityExactly H 0)
    (h1 : ∀ H, Admissible H → OneTemplate H → ModalityExactly H 1)
    (hr : RemainingCases)
    (hu : ∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2) :
    ClassificationStatement := by
  apply classification_of_cases
  · intro H ha
    refine ⟨?_,h0 H ha⟩
    intro h
    by_contra hf
    have hn : ¬OneTemplate H := fun ho ↦ absurd (h.unique (h1 H ha ho)) (by decide)
    exact h.2 (modalityAtLeast_mono (by decide : 1 ≤ 2) (hr H ha hf hn))
  · intro H ha
    refine ⟨?_,h1 H ha⟩
    intro h
    by_contra ho
    have hn : ¬FiniteTemplate H := fun hf ↦ absurd (h.unique (h0 H ha hf)) (by decide)
    exact h.2 (hr H ha hn ho)
  · intro k s hk _ he h9 h10
    have h := (narrow_complement_iff hk).mp ⟨he,h9,h10⟩
    obtain ⟨nf,no⟩ := (narrow_off_lists_iff hk).mpr h
    exact ⟨hr _ (narrow_admissible hk s) nf no, hu k s hk h⟩

end HilbertModality
