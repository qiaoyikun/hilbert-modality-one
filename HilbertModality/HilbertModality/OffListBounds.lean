import HilbertModality.TernaryLowerBounds
import HilbertModality.LowSecondBounds
import HilbertModality.HigherDefectBounds
import HilbertModality.SmallQuadraticStart
import HilbertModality.BinaryThreeLower

/-! The first-dimension reduction suffices for the off-list lower bound of two. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {n : ℕ}

/-- Off-list lower bound in the first embedding dimension outside both lists. -/
theorem off_list {L : HF} {q : ℕ} (ha : Admissible (seq n L q))
    (hf : ¬FiniteTemplate (seq n L q)) (ho : ¬OneTemplate (seq n L q))
    (he : 1 ≤ L.length) (hs : FirstOutside n L q) (hk : ¬FullPenultimate (seq n L q)) :
    ModalityAtLeast (seq n L q) 2 := by
  by_cases hc : coeff (seq n L q) 2 ≤ 2
  · exact low_second_two ha hc hf ho
  have hl : 3 ≤ lastDegree (seq n L q) := by rw [degree];omega
  obtain ⟨d,h⟩ := first_defect ha hf hl hk
  by_cases hd : d = 2
  · subst d
    by_cases hm : 6 ≤ coeff (seq n L q) 2
    · exact h.wide_second hm ho
    by_cases hn : 4 ≤ n
    · exact SmallLayer.first ha hn he (by omega) (by omega) hs
    have hn' : embDim (seq n L q) = 3 := by
      have hu := h.small
      by_contra hh
      have hu' : embDim (seq n L q) ≤ 2 := by
        change n ≠ 3 at hh
        change n ≤ 2;omega
      exact hc (Nat.le_of_lt_succ (hu.trans_le
        (count_mono (by decide : 0 < 2) hu')))
    exact h.ternary_done hn' (by omega) ho
  have := h.depth
  rcases h.dim.eq_or_lt with hn|hn
  · exact h.binary_done hn.symm (by omega) ho
  exact h.higher_done (by omega) hn

end HilbertModality.Rows
