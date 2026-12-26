import HilbertModality.BinaryTwoCubicBounds
import HilbertModality.BinaryQuarticPlateau
import HilbertModality.BinaryQuinticTail
import HilbertModality.Terminal.Threshold

/-!
# Attaching the tails to terminal rows

The eight profiles at the square all use the same theorem. The independent
local upper bounds are still available for comparison.
-/

namespace HilbertModality
open MainResults

namespace Binary.Lifting.Strip

theorem upperRowB {H : HF} (h : rowB H = true) : ModalityAtMost H 1 := by
  simp only [rowB,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨t,s,hg,rfl⟩ : ∃ t s, bRange (t+2) s = true ∧ H =
      [1,2,3] ++ block 2 t ++ block 1 s := ⟨_,_,h⟩
  by_cases ht : 2 ≤ t
  · exact upper ht hg
  have : t = 1 ∧ (s = 0 ∨ s = 1 ∨ s = 3) := by
    simp only [bRange,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
    omega
  obtain ⟨rfl,rfl|rfl|rfl⟩ := this
  · exact terminal_at_square 2 3 2 (by decide)
  · exact ShortPair.longUpper
  exact Sixth.upper

end Binary.Lifting.Strip

namespace Rows

theorem upperRowD {H : HF} (h : rowD H = true) : ModalityAtMost H 1 := by
  simp only [rowD,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with (he|⟨hs,he⟩)|⟨⟨hm,hu⟩,he⟩
  · rw [he];exact terminal_at_square 2 4 1 (by decide)
  · obtain ⟨s,hs'⟩ := Nat.exists_eq_add_of_le' hs
    rw [he,hs']
    exact Binary.Lifting.long s
  rw [he]
  generalize (H.drop 4).length = m at hm hu ⊢
  rcases hm.eq_or_lt with h|h
  · subst m
    exact terminal_at_square 2 4 4 (by decide)
  exact Binary.Four.plateau _ h.le hu

end Rows

namespace Quartet.Tail

theorem plateau_bound (t : ℕ) (ht : 1 ≤ t) :
    ModalityAtMost ([1,4] ++ block 2 t) 1 := by
  rcases ht.eq_or_lt with h|h
  · subst t
    exact terminal_at_square 4 2 2 (by decide)
  exact Quartet.longPlateau _ h

theorem upperRowF {H : HF} (h : rowF H = true) : ModalityAtMost H 1 := by
  unfold rowF at h
  generalize (H.drop 2).count 2 = t at h
  generalize (H.drop 2).count 1 = s at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨ht,hs⟩,rfl⟩ := h
  cases s with
  | zero => simpa [block] using plateau_bound t ht
  | succ s =>
    rw [hs.resolve_right (by omega)]
    exact one s

end Quartet.Tail

namespace Ternary.Pencil

theorem upperRowG {H : HF} (h : rowG H = true) : ModalityAtMost H 1 := by
  simp [rowG] at h
  rcases h with h | h | h | h | h | h | h
  · rw [h]
    cases H.length-3 with
    | zero => exact terminal_at_square 3 2 3 (by decide)
    | succ s => exact Net.positive s
  · exact h.symm ▸ upper
  · exact h.symm ▸ Hypersurface.three_variables
  · exact h.symm ▸ terminal_at_square 3 3 1 (by decide)
  · exact h.symm ▸ terminal_at_square 3 3 9 (by decide)
  · exact h.symm ▸ terminal_at_square 4 2 8 (by decide)
  exact h.symm ▸ Hypersurface.four_variables

end Ternary.Pencil

end HilbertModality
