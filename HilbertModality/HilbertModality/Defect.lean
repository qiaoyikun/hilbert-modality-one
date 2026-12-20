import HilbertModality.GapResult
import HilbertModality.WindowLower
import HilbertModality.FiniteReduction

/-! Locating the first deficient layer and the end of possible growth. -/
namespace HilbertModality.Rows
variable {H : HF} {k d r : ℕ}

structure Defect (H : HF) (d : ℕ) : Prop where
  adm : Admissible H
  outside : ¬ FiniteTemplate H
  depth : 2 ≤ d
  len : d < lastDegree H
  small : coeff H d < monomialCount (embDim H) d
  full : ∀ k, 0 < k → k < d → coeff H k = monomialCount (embDim H) k

theorem bound (ha : Admissible H) (hk : 0 < k) :
    coeff H k ≤ monomialCount (embDim H) k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [monomialCount,← Nat.multichoose_eq]
  exact ha.degree_bound i

theorem first_defect (ha : Admissible H) (hf : ¬ FiniteTemplate H)
    (he : 3 ≤ lastDegree H) (hx : ¬ FullPenultimate H) : ∃ d, Defect H d := by
  have h : ∃ k, 2 ≤ k ∧ coeff H k < monomialCount (embDim H) k :=
    ⟨lastDegree H-1,by omega,lt_of_le_of_ne (bound ha (by omega)) hx⟩
  have ht := Nat.find_spec h
  have hl := Nat.find_min' h (m := lastDegree H-1)
    ⟨by omega,lt_of_le_of_ne (bound ha (by omega)) hx⟩
  refine ⟨Nat.find h,ha,hf,ht.1,by omega,ht.2,?_⟩
  intro k hk hkd
  by_cases h' : k = 1
  · simp [h',monomialCount,embDim]
  exact le_antisymm (bound ha hk) (not_lt.mp (fun hh ↦ Nat.find_min h hkd ⟨by omega,hh⟩))

namespace Defect
variable (h : Defect H d)
include h

theorem dim : 2 ≤ embDim H := (h.adm.off_finite_boundary h.outside).1

theorem prev : monomialCount (embDim H) (d-1) ≤ coeff H (d-1) :=
  (h.full _ (by have := h.depth;omega) (by have := h.depth;omega)).ge

theorem large (hdr : d < r) (hr : 4 ≤ r) (he : r ≤ lastDegree H) (hm : r+1 ≤ coeff H r) :
    ModalityAtLeast H 1 := by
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
  by_cases hq : 4 ≤ coeff H (L+1)
  · have hh : L < lastDegree H := by
      by_contra! hn
      rw [beyond (by omega)] at hq;omega
    exact line_lower h.adm (by omega) hh (dim h) hL hq ht
  exact Gap.binary ⟨h.adm,h.depth,by omega,hu,le_rfl,dim h,h.small,prev h,
    by rw [binary_monomials];exact hL,ht⟩ (by omega) (by omega)

theorem next_large (hdr : d ≤ r) (hr : 3 ≤ r) (hm : r+1 ≤ coeff H r)
    (hq : 4 ≤ coeff H (r+1)) : ModalityAtLeast H 1 := by
  have he : r < lastDegree H := by
    by_contra! hn
    rw [beyond (by omega)] at hq;omega
  by_cases ht : coeff H (r+1) ≤ r+1
  · exact line_lower h.adm (by omega) he (dim h) hm hq ht
  exact large h (r := r+1) (by omega) (by omega) he (by omega)

end Defect

theorem coeff_get (hi : k < H.length) : coeff H k = H[k] := by
  simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem take_next (hk : k ≤ lastDegree H) (hp : 0 < lastDegree H) :
    H.take (k+1) = H.take k ++ [coeff H k] := by
  have hi : k < H.length := by unfold lastDegree at *;omega
  rw [coeff_get hi,List.take_succ_eq_append_getElem hi]

theorem take_three (ha : Admissible H) (he : 2 ≤ lastDegree H) :
    H.take 3 = [1,embDim H,coeff H 2] := by
  rw [take_next he (by omega),take_next (by omega : 1 ≤ lastDegree H) (by omega),
    take_next (by omega : 0 ≤ lastDegree H) (by omega),coeff_zero ha.wellFormed]
  rfl

theorem take_four (ha : Admissible H) (he : 3 ≤ lastDegree H) :
    H.take 4 = [1,embDim H,coeff H 2,coeff H 3] := by
  rw [take_next he (by omega),take_three ha (by omega)]
  rfl

theorem one_tail (ha : Admissible H) (hk : 0 < k) (ho : coeff H k = 1) :
    H = H.take k ++ block 1 (H.drop k).length := by
  have ht : H.drop k = block 1 (H.drop k).length := by
    apply List.eq_replicate_of_mem
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    rw [List.getElem_drop,← coeff_get]
    rw [List.length_drop] at hi
    have hu := tail ha hk (by omega) (show k ≤ k+i by omega)
    have hl := pos ha.wellFormed (by omega : 0 < k+i) (by unfold lastDegree;omega)
    omega
  exact (List.take_append_drop k H).symm.trans (congrArg (H.take k ++ ·) ht)

theorem f5_tail (ha : Admissible H) (he : 3 ≤ lastDegree H) (hn : embDim H = 2)
    (h₂ : coeff H 2 = 3) (ho : coeff H 3 = 1) : FiniteTemplate H := by
  have hh := one_tail ha (by decide : 0 < 3) ho
  rw [take_three ha (by omega),hn,h₂] at hh
  apply finite_rows_split.mpr
  right;right;left
  simp [f5,hh.symm,List.length_drop,show 1 ≤ H.length - 3 by unfold lastDegree at he;omega]
  simpa [List.length_drop] using hh

theorem f6_tail (ha : Admissible H) (he : 4 < lastDegree H) (hn : embDim H = 2)
    (h₂ : coeff H 2 = 3) (h₃ : coeff H 3 = 4) (ho : coeff H 4 = 1) : FiniteTemplate H := by
  have hh := one_tail ha (by decide : 0 < 4) ho
  rw [take_four ha (by omega),hn,h₂,h₃] at hh
  apply finite_rows_split.mpr
  right;right;right;left
  simp [f6,show 2 ≤ H.length - 4 by unfold lastDegree at he;omega]
  simpa [List.length_drop] using hh

theorem f12_tail (ha : Admissible H) (he : 3 < lastDegree H) (hn : embDim H = 3)
    (h₂ : coeff H 2 = 6) (ho : coeff H 3 = 1) : FiniteTemplate H := by
  have hh := one_tail ha (by decide : 0 < 3) ho
  rw [take_three ha (by omega),hn,h₂] at hh
  apply finite_rows_split.mpr
  right;right;right;right;right;right;right;right;right
  simp [f12,show 2 ≤ H.length - 3 by unfold lastDegree at he;omega]
  simpa [List.length_drop] using hh
end HilbertModality.Rows
