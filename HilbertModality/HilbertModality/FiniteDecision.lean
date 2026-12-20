import HilbertModality.IsomorphismClasses
import HilbertModality.FiniteShape

/-! A total, executable form of the classification, including invalid input. -/
namespace HilbertModality

inductive ClassCount where
  | empty
  | finite
  | infinite
  deriving DecidableEq, Repr

/-- The `.finite` answer means that there is at least one class. -/
def classCount (H : HF) : ClassCount :=
  if admissibleTest H then
    if finiteTests.any (fun f ↦ f H) then .finite else .infinite
  else .empty

theorem classes_nonempty_iff (H : HF) :
    Nonempty (IsomorphismClasses H) ↔ Admissible H := by
  constructor
  · rintro ⟨q⟩
    exact (admissible_iff_realizable q.out.property.1).mpr ⟨q.out.val,q.out.property⟩
  intro ha
  obtain ⟨A,hA⟩ := (admissible_iff_realizable ha.wellFormed).mp ha
  exact ⟨Quotient.mk (algebraIsomorphism H) ⟨A,hA⟩⟩

/-- The classification directly in terms of the indexed families, with no numerical test. -/
theorem finite_classes_iff_shape {H : HF} (ha : Admissible H) :
    Finite (IsomorphismClasses H) ↔ FiniteShape H :=
  (finite_isomorphism_classes ha).trans (finiteTemplate_iff_shape H)

/-- With existence included on the left, there is no condition on the input. -/
theorem finite_nonempty_classes_iff_shape (H : HF) :
    Nonempty (IsomorphismClasses H) ∧ Finite (IsomorphismClasses H) ↔ FiniteShape H := by
  constructor
  · rintro ⟨hne,hf⟩
    exact (finite_classes_iff_shape ((classes_nonempty_iff H).mp hne)).mp hf
  intro h
  have ha := admissible_templates (.inl (finiteTemplate_of_shape h))
  exact ⟨(classes_nonempty_iff H).mpr ha, (finite_classes_iff_shape ha).mpr h⟩

/-- All three answers are characterized by the quotient of local models. -/
theorem classCount_correct (H : HF) :
    (classCount H = .empty ↔ IsEmpty (IsomorphismClasses H)) ∧
    (classCount H = .finite ↔ Nonempty (IsomorphismClasses H) ∧
      Finite (IsomorphismClasses H)) ∧
    (classCount H = .infinite ↔ Infinite (IsomorphismClasses H)) := by
  rw [← not_nonempty_iff, classes_nonempty_iff, ← not_finite_iff_infinite]
  by_cases ha : Admissible H
  · rw [finite_isomorphism_classes ha]
    unfold Admissible at ha
    unfold FiniteTemplate
    cases h : finiteTests.any (fun f ↦ f H) <;> simp [classCount, Admissible, ha, h]
  · haveI : IsEmpty (IsomorphismClasses H) :=
      not_nonempty_iff.mp (mt (classes_nonempty_iff H).mp ha)
    have hf : Finite (IsomorphismClasses H) := inferInstance
    have he : admissibleTest H = false := Bool.eq_false_iff.mpr ha
    simp [classCount, Admissible, he, hf]

end HilbertModality
