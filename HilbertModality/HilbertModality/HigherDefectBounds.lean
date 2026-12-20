import HilbertModality.QuarticTerminal
import HilbertModality.LargeCubicBounds

/-! Lower bounds for the higher first defects and the wider quadratic layers. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {d : ℕ}

namespace Defect

theorem large_quartics (h : Defect H d) (hd : d ≤ 3) (hn : 3 ≤ embDim H)
    (hm : 6 ≤ coeff H 2) (hc : 5 ≤ coeff H 4) : ModalityAtLeast H 2 := by
  by_cases hb : 10 ≤ coeff H 3
  · exact h.quartics hd hn hb hc
  by_cases ht : 5 ≤ coeff H 5
  · exact h.high_tail (.inl (by omega)) le_rfl ht
  have hl : 4 ≤ coeff H 3 := by
    by_contra! he
    have hg : coeff H 4 ≤ coeff H 3 := down h.adm (by decide : 0 < 3) (by omega)
    omega
  refine QuarticTail.lower_bound ⟨h.adm,hn,hm,hl,by omega,hc,?_,by omega⟩
  apply (h.adm.growth 2).trans
  change macaulay 3 (coeff H 3) ≤ 15
  have hu : coeff H 3 ≤ 9 := by omega
  interval_cases coeff H 3 <;> decide

theorem wide_second (h : Defect H 2) (hm : 6 ≤ coeff H 2) (ho : ¬ OneTemplate H) :
    ModalityAtLeast H 2 := by
  have hn : 4 ≤ embDim H := by
    by_contra! hn
    have ht := h.small.trans_le (count_mono (by decide : 0 < 2) (show embDim H ≤ 3 by omega))
    exact not_lt.mpr hm ht
  rcases le_or_gt (coeff H 4) 4 with hc|hc
  · exact h.large_cubics hn hm hc ho
  exact h.large_quartics (by decide) (by omega) hm hc

theorem higher_done (h : Defect H d) (hd : 3 ≤ d) (hn : 3 ≤ embDim H) :
    ModalityAtLeast H 2 := by
  apply h.higher_two hn hd
  intro he hc
  apply h.large_quartics he.le hn _ hc
  rw [h.full 2 (by decide) (by omega)]
  exact count_mono (by decide : 0 < 2) hn

end Defect

end HilbertModality.Rows
