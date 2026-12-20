import HilbertModality.CubicResult
import HilbertModality.FiniteFrontier

/-! Reduction to infinitude beyond the scalar cubic case. -/
namespace HilbertModality
open TopLayer

theorem cubic_scalar_lower {n w : ℕ} (ha : Admissible [1,n,w,1])
    (hf : ¬FiniteTemplate [1,n,w,1]) : ModalityAtLeast [1,n,w,1] 1 := by
  have hn : 2 ≤ n := (ha.off_finite_boundary hf).1
  by_cases hw : w ≤ 2
  · exact low_second_lower ha hw hf
  have hm : w ≤ monomialCount n 2 := by
    rw [monomialCount,← Nat.multichoose_eq]
    exact ha.degree_bound 1
  by_cases ht : n = 2
  · subst n
    change w ≤ 3 at hm
    have : w = 3 := by omega
    subst w
    exact (hf (by unfold FiniteTemplate;decide)).elim
  exact CubicForm.positive (by omega) (by omega) hm

theorem cubic_scalar_finite_iff {n w : ℕ} (ha : Admissible [1,n,w,1]) :
    FinitelyManyClasses [1,n,w,1] ↔ FiniteTemplate [1,n,w,1] := by
  refine ⟨fun h ↦ ?_,FiniteTemplate.finite⟩
  by_contra hf
  exact (finitelyManyClasses_iff_not_one _).mp h (cubic_scalar_lower ha hf)

def RemainingInfinitude : Prop :=
  ∀ n L q, Admissible (seq n L q) → ¬FiniteTemplate (seq n L q) →
    1 ≤ L.length → 3 ≤ coeff (seq n L q) 2 → FirstNonfiniteTemplate n L q →
    PossibleStart n L q →
    ¬KnownLowerRange (seq n L q) → LayerGap n L q 1 →
    (2 ≤ L.length ∨ 2 ≤ q) → ModalityAtLeast (seq n L q) 1

theorem intrinsicFiniteClassification_iff_remainingInfinitude :
    IntrinsicFiniteClassification ↔ RemainingInfinitude := by
  rw [intrinsicFiniteClassification_iff_frontier]
  constructor
  · exact fun h n L q a b c d e f g i _ ↦ h n L q a b c d e f g i
  intro h n L q ha hf he hm ht hb hx hg
  by_cases hr : 2 ≤ L.length ∨ 2 ≤ q
  · exact h n L q ha hf he hm ht hb hx hg hr
  have hq : 0 < q := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha.wellFormed).2 q (by simp [seq]))
  have h1 : q = 1 := by omega
  subst q
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
  exact cubic_scalar_lower ha hf

theorem finiteClassification_iff_remainingInfinitude :
    FiniteClassification ↔ RemainingInfinitude :=
  finiteClassification_iff_intrinsic.trans intrinsicFiniteClassification_iff_remainingInfinitude

end HilbertModality
