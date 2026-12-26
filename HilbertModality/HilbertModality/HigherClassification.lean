import HilbertModality.BinaryCubicBounds
import HilbertModality.HigherModalityBounds
import HilbertModality.OffListBounds
import HilbertModality.TerminalRows

/-! The four higher bounds and all five statements of the classification. -/
namespace HilbertModality

/-- All six rows after row A have modality at most one, including pure plateaux. -/
theorem LaterOneRows.upper {H : HF} (h : LaterOneRows H) : ModalityAtMost H 1 := by
  rcases h with h|h|h|h|h|h
  · exact Binary.Lifting.Strip.upperRowB h
  · exact Binary.Lifting.Obstruction.upperRowC h
  · exact Rows.upperRowD h
  · exact Narrow.Drop.upperRowE h
  · exact Quartet.Tail.upperRowF h
  exact Ternary.Pencil.upperRowG h

theorem OneTemplate.modality {H : HF} (h : OneTemplate H) : ModalityExactly H 1 :=
  ⟨h.lower, (one_rows_split.mp h).elim rowA_upper LaterOneRows.upper⟩

open TopLayer in
theorem remainingCases : RemainingCases := by
  intro H ha hf ho
  rcases (ha.off_finite_boundary hf).2.1.eq_or_lt with he | he
  · exact quadratic_off_lists ha he.symm hf ho
  obtain ⟨n, L, q, rfl⟩ := shape ha.wellFormed he.le
  rw [degree] at he
  refine lower_at_first (fun K ↦ FiniteTemplate K ∨ OneTemplate K) ha (not_or.mpr ⟨hf, ho⟩) ?_
  intro m hm hx hs
  obtain ⟨nf, no⟩ := not_or.mp hx
  by_cases hp : FullPenultimate (seq m L q)
  · exact (full_penultimate_lower hm (by rw [degree]; omega) hp nf).2 no
  exact Rows.off_list hm nf no (by omega) hs hp

/-- Theorem 14.1, including the intrinsic finite criterion and the narrow complement. -/
theorem classificationStatement : ClassificationStatement :=
  classification_of_bounds (fun _ _ h ↦ h.modality) (fun _ _ h ↦ h.modality)
    remainingCases Narrow.exactRange

theorem oneClassification : OneClassification := classificationStatement.2.1

theorem thresholdClassification : ThresholdClassification := classificationStatement.2.2.2.1

/-- The four higher-modality bounds in the original reduction. -/
theorem higherModalityBounds : HigherModalityBounds :=
  ⟨Quartet.Tail.plateau_bound, fun _ h _ ↦ h.upper,
    fun _ _ _ ha hf ho _ _ _ _ _ _ ↦ remainingCases _ ha hf ho, Narrow.exactRange⟩

theorem residualBounds : ResidualBounds :=
  ⟨residual_finite, fun _ h ↦ h.modality.2, fun _ _ _ h _ _ _ ↦ h.lower,
    fun _ _ _ ha hf ho _ _ _ _ _ ↦ remainingCases _ ha hf ho, Narrow.exactRange⟩

/-- All five original statements, with no additional geometric hypotheses. -/
theorem fiveStatements : FiveStatements :=
  fiveStatements_iff_classification.mpr classificationStatement

end HilbertModality
