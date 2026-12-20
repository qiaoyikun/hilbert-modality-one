import HilbertModality.BinaryLong
import HilbertModality.BinaryOneTail
import HilbertModality.TemplateAdmissible

/-! All three tail ranges of finite template F4. -/
namespace HilbertModality

theorem f4_finite {F : HF} (hf : f4 F = true) : FinitelyManyClasses F := by
  unfold f4 at hf
  generalize (F.drop 2).count 2 = t at hf
  generalize (F.drop 2).count 1 = s at hf
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hf
  obtain ⟨⟨ht,hs⟩,rfl⟩ := hf
  cases t with
  | zero => omega
  | succ t =>
    change FinitelyManyClasses (Binary.H t s)
    rcases hs with (rfl | rfl) | h
    · exact Binary.constant_finite t
    · exact Binary.one_tail_finite t
    · exact Binary.long_finite t s (by omega)

theorem f4_modality {F : HF} (hf : f4 F = true) : ModalityExactly F 0 := by
  have ht : FiniteTemplate F := by simp [FiniteTemplate,finiteTests,hf]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f4_finite hf)

end HilbertModality
