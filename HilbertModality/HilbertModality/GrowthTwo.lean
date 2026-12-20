import HilbertModality.GapPencil

/-! Growth and wide later layers give two parameters. -/
noncomputable section
namespace HilbertModality.Rows.Defect
open Module Fibers TopLayer
variable {H : HF} {r d : ℕ}
variable (h : Defect H d)

include h

theorem large_two (hdr : d < r) (hr : 5 ≤ r) (he : r ≤ lastDegree H) (hm : r+1 ≤ coeff H r) :
    ModalityAtLeast H 2 := by
  let P := fun k ↦ k+1 ≤ coeff H k
  let L := Nat.findGreatest P (lastDegree H)
  have hL : L+1 ≤ coeff H L := Nat.findGreatest_spec (P := P) he hm
  have hl : r ≤ L := Nat.le_findGreatest (P := P) he hm
  have hu : L ≤ lastDegree H := Nat.findGreatest_le _
  have ht : coeff H (L+1) ≤ L+1 := by
    by_cases he' : L+1 ≤ lastDegree H
    · have := Nat.findGreatest_is_greatest (P := P) (k := L+1) (by exact Nat.lt_succ_self L) he'
      exact Nat.le_of_lt_succ (not_le.mp this)
    rw [beyond (by omega)];omega
  by_cases hq : 5 ≤ coeff H (L+1)
  · have hh : L < lastDegree H := by
      by_contra! hn
      rw [beyond (by omega)] at hq;omega
    exact line_rank h.adm (by omega) hh (dim h) hL hq ht
  have hs : Gap.Setup H d L 2 := ⟨h.adm,h.depth,by omega,hu,le_rfl,dim h,h.small,prev h,
    by rw [binary_monomials];exact hL,ht⟩
  by_cases h' : coeff H (L+1) ≤ 2
  · apply Gap.axes_rank hs h'
    rw [binary_monomials]
    omega
  exact Gap.Pencil.two hs (by omega) (by omega)

theorem high_tail (hd : d < r ∨ d = r ∧ coeff H r ≤ r) (hr : 5 ≤ r) (hm : 5 ≤ coeff H r) :
    ModalityAtLeast H 2 := by
  have he : r ≤ lastDegree H := by
    by_contra! hn
    rw [beyond hn] at hm;omega
  have hd' : d ≤ r := by omega
  by_cases h' : coeff H r ≤ r
  · have ht : ∃ k, d ≤ k ∧ 5 ≤ coeff H k ∧ coeff H k ≤ k := ⟨r,hd',hm,h'⟩
    obtain ⟨hl,hk,hu⟩ := Nat.find_spec ht
    have hx : Nat.find ht ≤ r := Nat.find_min' ht ⟨hd',hm,h'⟩
    obtain ⟨k,hkn⟩ := Nat.exists_eq_succ_of_ne_zero
      (show Nat.find ht ≠ 0 by omega)
    rw [hkn] at hl hk hu
    change 5 ≤ coeff H (k+1) at hk
    change coeff H (k+1) ≤ k+1 at hu
    have hw : k+1 ≤ coeff H k := by
      by_contra! ha
      have hp := down h.adm (by omega) (Nat.le_of_lt_succ ha)
      by_cases hn : d ≤ k
      · exact Nat.find_min ht (m := k) (by omega) ⟨hn,by omega,by omega⟩
      have hh := h.full k (by omega) (by omega)
      have hh' : ∀ j, j+1 ≤ monomialCount (embDim H) j := by
        intro j
        induction j with
        | zero => simp [monomialCount]
        | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (monomial_step (dim h) _))
      specialize hh' k
      omega
    exact line_rank h.adm (by omega) (by omega) (dim h) hw hk hu
  exact large_two h (by omega) hr he (by omega)

end HilbertModality.Rows.Defect
