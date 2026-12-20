import HilbertModality.WindowTwo
import HilbertModality.HigherShort

/-! Reductions for large cubic and quartic layers and for the single cubic case. -/
noncomputable section
namespace HilbertModality.Rows.Defect
open Module Fibers TopLayer
variable {H : HF} {d : ℕ}

/-- A wide fourth layer preceded by all ternary cubics. -/
theorem quartics (h : Defect H d) (hd : d ≤ 3) (hn : 3 ≤ embDim H)
    (hb : 10 ≤ coeff H 3) (hc : 5 ≤ coeff H 4) : ModalityAtLeast H 2 := by
  have he : 4 ≤ lastDegree H := next_bound (d := 3) (by change 0 < coeff H 4;omega)
  by_cases ht : 5 ≤ coeff H 5
  · exact h.high_tail (.inl (by omega)) le_rfl ht
  by_cases hm : 15 ≤ coeff H 4
  · have hs : Gap.Setup H d 4 3 :=
      ⟨h.adm,h.depth,by omega,he,by decide,hn,h.small,h.prev,hm,by change coeff H 5 ≤ 5;omega⟩
    by_cases hq : 3 ≤ coeff H 5
    · exact Gap.collinear hs hq (by decide)
    apply Gap.axes_rank hs (by change coeff H 5 ≤ 3;omega)
    change coeff H 5 + 3*(3-coeff H 5) + coeff H 5 + 2 ≤ 15
    omega
  by_cases hq : coeff H 5 ≤ 3
  · exact drop_two h.adm (by decide : 3 ≤ 4) he (by decide) hn (.inl le_rfl) hb hq
      (hq.trans (by decide)) (by change coeff H 5 < coeff H 4;omega)
      (by change coeff H 4 < 15;omega) (by omega)
  have he' : 4 < lastDegree H := next_bound (by change 0 < coeff H 5;omega)
  exact cut_two h.adm (by decide : 3 ≤ 4) he' le_rfl hn hb
    (by change 3 ≤ coeff H 5;omega) (by change coeff H 5 ≤ 4;omega)
    (by change coeff H 5 < coeff H 4;omega) (by change coeff H 4 < 15;omega)

theorem wide_cubics (h : Defect H 2) (hn : 4 ≤ embDim H)
    (hb : 10 ≤ coeff H 3) (hc : coeff H 4 ≤ 4)
    (hh : coeff H 3 < 20 → coeff H 2 < 10 → lastDegree H = 3 → ModalityAtLeast H 2) :
    ModalityAtLeast H 2 := by
  have he : 3 ≤ lastDegree H := h.len
  by_cases hx : 20 ≤ coeff H 3
  · have hs : Gap.Setup H 2 3 4 :=
      ⟨h.adm,h.depth,by decide,he,by decide,hn,h.small,h.prev,hx,hc⟩
    apply Gap.axes_rank hs hc
    change coeff H 4 + 4*(4-coeff H 4) + coeff H 4 + 2 ≤ 20
    omega
  by_cases hm : 10 ≤ coeff H 2
  · exact drop_two h.adm le_rfl he (by decide) hn (.inl (by decide)) hm hc hc
      (by change coeff H 4 < coeff H 3;omega) (by change coeff H 3 < 20;omega) (by omega)
  rcases he.eq_or_lt with he|he
  · exact hh (by omega) (by omega) he.symm
  have hp : 0 < coeff H 4 := pos h.adm.wellFormed (by decide) he
  have hs : Gap.Setup H 2 3 3 :=
    ⟨h.adm,h.depth,by decide,he.le,by decide,by omega,h.small,h.prev,hb,hc⟩
  by_cases hq : 3 ≤ coeff H 4
  · exact Gap.collinear hs hq (by decide)
  apply Gap.axes_rank hs (by change coeff H 4 ≤ 3;omega)
  change coeff H 4 + 3*(3-coeff H 4) + coeff H 4 + 2 ≤ 10
  omega

theorem lone_cubic (h : Defect H 2) (hn : 4 ≤ embDim H)
    (hm : 6 ≤ coeff H 2) (hb : coeff H 3 = 1) : ModalityAtLeast H 2 := by
  have he : 3 ≤ lastDegree H := h.len
  rcases he.eq_or_lt with he|he
  · have he' : H.length = 4 := by unfold lastDegree at he;omega
    have hx : H = [1,embDim H,coeff H 2,coeff H 3] := by
      simpa [← he'] using take_four h.adm he.le
    nth_rw 1 [hx,hb]
    exact scalar_two hn (by omega) h.small.le
  by_cases hh : 10 ≤ coeff H 2
  · exact plateau_two h.adm le_rfl he (by decide) hn hh (hb.le.trans (by decide))
      (hb.le.trans (by decide)) (.inl (by decide)) (by omega)
  by_cases hm' : coeff H 2 = 9
  · exact Window.two h.adm hn hm' he hb
  have hu : 10 ≤ monomialCount (embDim H) 2 := count_mono (by decide : 0 < 2) hn
  exact quadratic_drop_two h.adm he.le hn hm (by omega) (by omega)

theorem short_cubics (h : Defect H 2) (hn : 4 ≤ embDim H)
    (hm : 6 ≤ coeff H 2) (hb : coeff H 3 < 10) (hc : coeff H 4 ≤ 4)
    (hh : lastDegree H = 3 → coeff H 2 < 10 → coeff H 3 = 9 → ModalityAtLeast H 2) :
    ModalityAtLeast H 2 := by
  have he : 3 ≤ lastDegree H := h.len
  have hp := pos h.adm.wellFormed (show 0 < 3 by decide) he
  by_cases hq : coeff H 3 = 1
  · exact h.lone_cubic hn hm hq
  rcases he.eq_or_lt with he|he
  · by_cases hx : 10 ≤ coeff H 2
    · exact drop_two h.adm le_rfl he.le (by decide) hn (.inl (by decide)) hx hc hc
        (by rw [beyond (show lastDegree H < 3+1 by omega)];exact hp)
        (by change coeff H 3 < 20;omega) (by omega)
    by_cases hh' : coeff H 3 = 9
    · exact hh he.symm (by omega) hh'
    have h0 : coeff H (3+1) = 0 := beyond (by omega)
    refine vary_rank h.adm (by decide : 2 ≤ 3) he.le (by decide : 0 < 3) (by omega)
      hm (by rw [h0];decide) hc (by rw [h0];omega) hb.le ?_
    rw [h0,Nat.sub_zero]
    change 11 ≤ coeff H 3 * (10 - coeff H 3) + 1
    have : 2 ≤ coeff H 3 := by omega
    have : coeff H 3 ≤ 8 := by omega
    interval_cases coeff H 3 <;> decide
  exact short_two h.adm le_rfl he le_rfl (by omega) hm hb hc (by omega)
end HilbertModality.Rows.Defect
