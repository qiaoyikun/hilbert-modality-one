import HilbertModality.Numerics
import Mathlib.Order.WellFounded

/-! Greedy expansion by the largest variable and compatibility with Macaulay raising. -/
namespace HilbertModality.Lex
open Nat

theorem multi_pos (n d : ℕ) : 0 < multichoose (n + 1) d := by
  rw [multichoose_eq]
  exact choose_pos (by omega)

theorem multi_strict (d : ℕ) : StrictMono (fun n ↦ multichoose n (d + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [multichoose_succ_succ]
  exact Nat.lt_add_of_pos_right (multi_pos n d)

/-- Number of full variables below the last, possibly partial, block of size h. -/
def base (d h : ℕ) : ℕ := Nat.findGreatest (fun n ↦ multichoose n (d + 1) ≤ h) h

def rem (d h : ℕ) : ℕ := h - multichoose (base d h) (d + 1)

theorem lower (d h : ℕ) : multichoose (base d h) (d + 1) ≤ h :=
  Nat.findGreatest_spec (P := fun n ↦ multichoose n (d + 1) ≤ h) (m := 0)
    (Nat.zero_le h) (by simp)

theorem upper (d h : ℕ) : h < multichoose (base d h + 1) (d + 1) := by
  by_contra! hle
  have hb : base d h + 1 ≤ h := (multi_strict d).le_apply.trans hle
  have hc : base d h + 1 ≤ base d h := Nat.le_findGreatest hb hle
  omega

theorem base_eq {d h n : ℕ} (lo : multichoose n (d + 1) ≤ h)
    (hi : h < multichoose (n + 1) (d + 1)) : base d h = n := by
  have h₁ := (multi_strict d).lt_iff_lt.mp ((lower d h).trans_lt hi)
  have h₂ := (multi_strict d).lt_iff_lt.mp (lo.trans_lt (upper d h))
  omega

theorem rem_lt (d h : ℕ) : rem d h < multichoose (base d h + 1) d := by
  have h1 := upper d h
  have := multi_pos (base d h) d
  rw [multichoose_succ_succ] at h1
  unfold rem
  omega

theorem base_mono (d : ℕ) {h k : ℕ} (h' : h ≤ k) : base d h ≤ base d k :=
  Nat.le_findGreatest (Nat.le_trans (Nat.findGreatest_le _) h') ((lower d h).trans h')

theorem raise_step (d h : ℕ) : macaulay (d + 1) h =
    multichoose (base d h) (d + 2) + macaulay d (rem d h) := by
  by_cases small : h ≤ d + 1
  · rw [macaulay, if_pos small]
    by_cases hz : h = 0
    · subst h
      rw [show base d 0 = 0 from base_eq (by simp) (by simp)]
      have hr : rem d 0 = 0 := by simp [rem]
      rw [hr]
      cases d <;> simp [macaulay]
    have hb : base d h = 1 := base_eq (by simp; omega) (by simp; omega)
    have hr : rem d h = h - 1 := by simp [rem, hb]
    rw [hb, hr, multichoose_one]
    cases d with
    | zero => simp [macaulay]; omega
    | succ d => rw [macaulay, if_pos (by omega)]; omega
  · have hg : Nat.findGreatest (fun b ↦ b.choose (d+1) ≤ h) (h+d+1) = base d h + d := by
      rw [Nat.findGreatest_eq_iff]
      refine ⟨by have : base d h ≤ h := Nat.findGreatest_le _; omega, ?_, ?_⟩
      · intro _
        simpa [multichoose_eq] using lower d h
      · intro b hb _
        have hu : h < (base d h + 1 + d).choose (d+1) := by
          simpa [multichoose_eq] using upper d h
        exact not_le.mpr (hu.trans_le (Nat.choose_le_choose _ (by omega)))
    have hs : multichoose (base d h) (d+1) = (base d h + d).choose (d+1) := by
      simp [multichoose_eq]
    rw [macaulay, if_neg small]
    simp only [hg, rem, hs]
    simp [multichoose_eq, Nat.add_assoc]

theorem raise_lt {d h n : ℕ} (hn : 0 < n) (hh : h < multichoose n d) :
    macaulay d h < multichoose n (d + 1) := by
  induction d generalizing h n with
  | zero => simpa [macaulay] using hn
  | succ d ih =>
    have hb := (multi_strict d).lt_iff_lt.mp ((lower d h).trans_lt hh)
    have hu := (multi_strict (d+1)).monotone (show base d h + 1 ≤ n by omega)
    rw [raise_step]
    refine lt_of_lt_of_le ?_ hu
    rw [multichoose_succ_succ]
    exact Nat.add_lt_add_left (ih (Nat.succ_pos _) (rem_lt d h)) _

theorem base_raise (d h : ℕ) : base (d+1) (macaulay (d+1) h) = base d h := by
  apply base_eq
  · rw [raise_step]
    exact Nat.le_add_right _ _
  · exact raise_lt (Nat.succ_pos _) (upper d h)

theorem rem_raise (d h : ℕ) : rem (d+1) (macaulay (d+1) h) = macaulay d (rem d h) := by
  unfold rem
  rw [base_raise, raise_step, Nat.add_sub_cancel_left]
  rfl

end HilbertModality.Lex
