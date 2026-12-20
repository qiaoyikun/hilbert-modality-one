import HilbertModality

/-!
Further checks outside the five targets. The classification gives all the
sample modalities. Section 6.1 also distinguishes two filtered quotients.
-/
noncomputable section
namespace HilbertModality.Examples

def SampleValues : Prop :=
  ModalityExactly [1] 0 ∧
  (∀ n : ℕ, 1 ≤ n → ModalityExactly [1,n] 0) ∧
  ModalityExactly [1,2,1] 0 ∧
  ModalityExactly [1,3,3] 1 ∧
  ModalityExactly [1,2,2,2,1,1] 1 ∧
  ModalityExactly [1,3,2,2,1] 2 ∧
  ModalityExactly [1,4,9,16] 1

/-- Finite need not mean unique. -/
def TwoClassesPossible : Prop :=
  FinitelyManyClasses [1,2,1] ∧
  ∃ A B : LocalModel, HasHilbert A [1,2,1] ∧ HasHilbert B [1,2,1] ∧
    ¬ Isomorphic A B

theorem sampleValues : SampleValues :=
  ⟨field_modality, fun _ h ↦ squareZero_modality h, oneOutput_modality (by decide),
    OneTemplate.modality (by rfl), OneTemplate.modality (by rfl),
    (exactTwoStatement 3 1 le_rfl).mpr (by decide), OneTemplate.modality (by rfl)⟩

theorem distinctClasses : TwoClassesPossible := twoClassesPossible

example : FilteredExample := filteredExample

#print axioms filteredExample

end HilbertModality.Examples
