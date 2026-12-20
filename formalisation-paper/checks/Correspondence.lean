import HilbertModality

/-!
Supplement to the report. The two statements below are checked separately.
Neither is added to the library nor used by its classification or counting proofs.
-/

namespace ModalityPaper
open HilbertModality HilbertModality.Counts

/-- The classification stated using freely indexed shapes and intrinsic finiteness. -/
theorem shape_summary {H : HF} (ha : Admissible H) :
    (FinitelyManyClasses H ↔ FiniteShape H) ∧
    (ModalityExactly H 0 ↔ FiniteShape H) ∧
    (ModalityExactly H 1 ↔ OneShape H) ∧
    (ModalityAtMost H 1 ↔ FiniteShape H ∨ OneShape H) ∧
    (ModalityAtLeast H 2 ↔ ¬FiniteShape H ∧ ¬OneShape H) :=
  ⟨(intrinsicFiniteClassification H ha).trans (finiteTemplate_iff_shape H),
   (finiteClassification H ha).trans (finiteTemplate_iff_shape H),
   modality_one_iff_shape ha, modality_at_most_one_iff_shape ha,
   modality_at_least_two_iff_shape ha⟩

/-- Keep the explicit constants when changing the cutoff from naturals to reals. -/
theorem real_exception_bound {X : ℝ} (hX : 0 ≤ X) :
    (realExceptions X).ncard ≤ 33 + 3 * ⌊Real.sqrt (8 * X + 9)⌋₊ := by
  rw [realExceptions_eq hX]
  refine (exceptional_bound _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  apply Nat.le_floor
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  let n := ⌊X⌋₊
  have hn : (n : ℝ) ≤ X := Nat.floor_le hX
  have hs : ((Nat.sqrt (8*n + 9) : ℕ) : ℝ)^2 ≤ 8*(n : ℝ) + 9 := by
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le (8*n + 9)
  exact hs.trans (by linarith)

#print axioms shape_summary
#print axioms real_exception_bound

end ModalityPaper
