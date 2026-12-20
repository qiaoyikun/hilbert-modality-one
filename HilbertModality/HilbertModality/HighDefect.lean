import HilbertModality.Defect

namespace HilbertModality.Rows
variable {H : HF} {k d n : ℕ}

theorem count_mono {m : ℕ} (hk : 0 < k) (hn : m ≤ n) :
    monomialCount m k ≤ monomialCount n k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [monomialCount,monomialCount,← Nat.multichoose_eq,← Nat.multichoose_eq]
  exact (Lex.multi_strict j).monotone hn

theorem enough (hk : 0 < k) (hn : 2 ≤ n) : k+1 ≤ monomialCount n k := by
  rw [← binary_monomials]
  exact count_mono hk hn

namespace Defect
section
variable (h : Defect H d)
include h

theorem at_least_four (hm : 4 ≤ coeff H d) (ht : coeff H d ≤ d) :
    ModalityAtLeast H 1 := by
  have hd := h.depth
  have he := h.len
  apply line_lower h.adm (d := d-1) (by omega) (by omega) (dim h)
  · exact (enough (by omega) (dim h)).trans (prev h)
  · rwa [Nat.sub_add_cancel (by omega)]
  rwa [Nat.sub_add_cancel (by omega)]

theorem higher (hn : 3 ≤ embDim H) (hd : 3 ≤ d) : ModalityAtLeast H 1 := by
  have he := h.len
  have hx := pos h.adm.wellFormed (show 0 < d by omega) he.le
  by_cases hc : 4 ≤ coeff H (d+1)
  · by_cases hm : coeff H d ≤ d
    · have := down h.adm (by omega : 0 < d) hm
      exact h.at_least_four (by omega) hm
    exact h.next_large le_rfl hd (by omega) hc
  by_cases hr : coeff H (d+1) < coeff H d
  · exact strict_drop h.adm hd he.le h.dim le_rfl (.inl hn) h.prev (by omega)
      (by omega) hr h.small
  by_cases ht : 4 ≤ d ∨ 2 ≤ coeff H d
  · exact plateau h.adm hd he h.dim le_rfl h.prev (by omega) (by omega) (.inl hn) (by tauto)
  have hd' : d = 3 := by omega
  subst d
  have h₂ := h.full 2 (by decide) (by decide)
  by_cases h₃ : embDim H = 3
  · rw [h₃] at h₂
    exact (h.outside (f12_tail h.adm he h₃ h₂ (by omega))).elim
  have hm := count_mono (by decide : 0 < 2) (by omega : 4 ≤ embDim H)
  exact Window.lower h.adm (by omega) ((show 7 ≤ monomialCount 4 2 by decide).trans
    (hm.trans_eq h₂.symm)) he (by omega)

end

variable (h : Defect H 2)
include h

theorem high_second (hm : 6 ≤ coeff H 2) : ModalityAtLeast H 1 := by
  have he : 3 ≤ lastDegree H := h.len
  have hn : 4 ≤ embDim H := by
    by_contra! hn
    have hh := count_mono (by decide : 0 < 2) (by omega : embDim H ≤ 3)
    have hu : monomialCount (embDim H) 2 ≤ 6 := hh
    have := h.small
    omega
  by_cases hc : 4 ≤ coeff H 4
  · have hb : 4 ≤ coeff H 3 := by
      by_contra! hn
      have hu : coeff H 4 ≤ coeff H 3 := down h.adm (by decide : 0 < 3) (by omega)
      omega
    exact h.next_large (by decide) le_rfl hb hc
  have hc' : coeff H (3+1) ≤ 3 := by change coeff H 4 ≤ 3;omega
  by_cases ht : 10 ≤ coeff H 3
  · exact Gap.ternary ⟨h.adm,le_rfl,by decide,he,by decide,by omega,h.small,h.prev,
      ht,by omega⟩ (by omega)
  by_cases hr : coeff H 4 < coeff H 3
  · exact ternary_drop h.adm he (by omega) hm (by omega) (by omega) hr
  have hp := pos h.adm.wellFormed (by decide : 0 < 3) he
  have hl : 3 < lastDegree H := by
    by_contra! he'
    rw [beyond (by omega)] at hr
    omega
  by_cases hq : 2 ≤ coeff H 3
  · exact plateau h.adm (le_refl 3) hl (by decide : 2 ≤ 3) (by omega) hm (by omega)
      (by omega) (.inl le_rfl) (.inr (.inl hq))
  by_cases hh : 7 ≤ coeff H 2
  · exact Window.lower h.adm hn hh hl (by omega)
  have hu : 10 ≤ monomialCount (embDim H) 2 := count_mono (by decide : 0 < 2) hn
  exact quadratic_drop h.adm he hn hm (by omega) (by omega)

theorem small_second (hm : 3 ≤ coeff H 2) (hu : coeff H 2 ≤ 5) :
    3 ≤ embDim H ∧
    (4 ≤ coeff H 4 → ModalityAtLeast H 1) ∧
    ((coeff H 2 = 3 ∧ coeff H 3 ≤ 4) ∨ (coeff H 2 = 4 ∧ coeff H 3 ≤ 5) ∨
      (coeff H 2 = 5 ∧ coeff H 3 ≤ 7)) := by
  have ht := h.dim
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    have hs := h.small
    rw [show embDim H = 2 by omega] at hs
    change coeff H 2 < 3 at hs
    omega
  · intro hq
    apply h.next_large (by decide : 2 ≤ 3) le_rfl _ hq
    by_contra! h'
    have hh : coeff H 4 ≤ coeff H 3 := down h.adm (by decide : 0 < 3) (by omega)
    omega
  have hh : coeff H 3 ≤ macaulay 2 (coeff H 2) := h.adm.growth 1
  interval_cases ht' : coeff H 2
  · exact .inl ⟨rfl,hh⟩
  · exact .inr (.inl ⟨rfl,hh⟩)
  exact .inr (.inr ⟨rfl,hh⟩)
end Defect
end HilbertModality.Rows
