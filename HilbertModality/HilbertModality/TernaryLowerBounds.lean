import HilbertModality.OneAfterFour
import HilbertModality.OneAfterFive
import HilbertModality.MixedGrowth
import HilbertModality.RibbonBounds
import HilbertModality.TernaryTwoLower
import HilbertModality.GrowthTwo
import HilbertModality.ConicBound

/-! All ternary quadratic defects of size at least three outside the two tables. -/
noncomputable section
namespace HilbertModality.Rows.Defect
open Module Fibers TopLayer Tangent Tangent.Strand
variable {H : HF} {k : ℕ}

theorem early_end (ha : Admissible H) (hl : 3 ≤ lastDegree H) (hc : coeff H 4 = 0) :
    H = [1,embDim H,coeff H 2,coeff H 3] := by
  have he : H.length ≤ 4 := by
    by_contra! h
    have := pos ha.wellFormed (by decide : 0 < 4) (by unfold lastDegree;omega)
    omega
  rw [← take_four ha hl,List.take_of_length_le he]

theorem ternaryThree (ha : Admissible H) (hn : embDim H = 3) (hl : 3 ≤ lastDegree H)
    (hm : coeff H 2 = 3) (ho : ¬OneTemplate H) (hu : coeff H 5 ≤ 4) :
    ModalityAtLeast H 2 := by
  have hb : coeff H 3 ≤ 4 := (ha.growth 1).trans (by
    change macaulay 2 (coeff H 2) ≤ 4;rw [hm];decide)
  have hp := pos ha.wellFormed (by decide : 0 < 3) hl
  interval_cases h3 : coeff H 3
  · have hh := one_tail ha (by decide : 0 < 3) h3
    rw [take_three ha (by omega),hn,hm] at hh
    refine (ho (one_rows_split.mpr (.inr ?_))).elim
    exact .inr (.inr (.inr (.inr (.inr (by
      simp only [rowG,Bool.or_eq_true,beq_iff_eq];exact .inl hh)))))
  · exact ternary_twos ha hn hm (by assumption)
  · exact Strand.Fork.lower ha hn hm (by assumption)
  have hc : coeff H 4 ≤ 5 := (ha.growth 2).trans (by
    change macaulay 3 (coeff H 3) ≤ 5;rw [h3];decide)
  have h : Profile H 3 2 := by
    refine ⟨by decide,le_rfl,?_⟩
    intro k hk he;interval_cases k
    · exact hn
    · exact hm
    exact h3
  by_cases hg : coeff H 4 = 5
  · apply Panel.growing ha (q := 2) _ (by decide) hu
    refine ⟨by decide,le_rfl,?_⟩
    intro k hk he
    by_cases ht : k = 4
    · subst k;exact hg
    exact h.dims k hk (by omega)
  by_cases hz : coeff H 4 = 0
  · exact Panel.Cubic.last ha h (by decide) hz
  by_cases hs : coeff H 4 = 1
  · exact Panel.Solo.four ha h hs
  exact Panel.cubic ha h (by decide) (by omega) (by omega)

theorem ternaryFour (ha : Admissible H) (hn : embDim H = 3) (hl : 3 ≤ lastDegree H)
    (hm : coeff H 2 = 4) (ho : ¬OneTemplate H) (hu : coeff H 5 ≤ 4) :
    ModalityAtLeast H 2 := by
  have hb : coeff H 3 ≤ 5 := (ha.growth 1).trans (by
    change macaulay 2 (coeff H 2) ≤ 5;rw [hm];decide)
  by_cases ht : coeff H 3 < 4
  · exact FourPoints.drop ha hn le_rfl
      (fun k hk he ↦ by rw [show k = 2 by omega];exact hm)
      (pos ha.wellFormed (by decide) hl) (show coeff H 3 ≤ 3 by omega)
  by_cases h3 : coeff H 3 = 4
  · have hc : coeff H 4 ≤ 5 := (ha.growth 2).trans (by
      change macaulay 3 (coeff H 3) ≤ 5;rw [h3];decide)
    have h : Profile H 3 3 := by
      refine ⟨by decide,by decide,?_⟩
      intro k hk he;interval_cases k
      · exact hn
      · exact hm
      exact h3
    by_cases hg : coeff H 4 = 5
    · apply Panel.growing ha (q := 3) _ (by decide) hu
      refine ⟨by decide,by decide,?_⟩
      intro k hk he
      by_cases ht : k = 4
      · subst k;exact hg
      exact h.dims k hk (by omega)
    by_cases hz : coeff H 4 = 0
    · exact Panel.Cubic.last ha h le_rfl hz
    by_cases hs : coeff H 4 = 1
    · exact FourPoints.drop ha hn (by decide : 2 ≤ 3)
        (fun k hk he ↦ by interval_cases k <;> assumption)
        (show 0 < coeff H 4 by omega) (show coeff H 4 ≤ 3 by omega)
    exact Panel.cubic ha h (by decide) (by omega) (by omega)
  have hb' : coeff H 3 = 5 := by omega
  have hc : coeff H 4 ≤ 6 := (ha.growth 2).trans (by
    change macaulay 3 (coeff H 3) ≤ 6;rw [hb'];decide)
  have h : Profile H 3 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro k hk he;interval_cases k
    · exact hn
    · exact hm
    exact hb'
  by_cases hg : 5 ≤ coeff H 4
  · apply Panel.growing ha (q := coeff H 4 - 1) _ (by omega) hu
    refine ⟨by decide,by omega,?_⟩
    intro k hk he
    by_cases ht : k = 4
    · subst k;split <;> omega
    rw [h.dims _ hk (by omega),if_pos (by omega),if_pos (by omega)]
  by_cases hz : coeff H 4 = 0
  · apply (ho _).elim
    rw [early_end ha hl hz,hn,hm,hb']
    unfold OneTemplate;decide
  by_cases hs : coeff H 4 = 1
  · exact Panel.Solo.five ha h hs
  exact Panel.cubic ha h le_rfl (by omega) (by omega)

theorem below_five (ha : Admissible H) (hu : coeff H 5 ≤ 4) (hk : 5 ≤ k) :
    coeff H (k+1) ≤ coeff H k :=
  down ha (by omega) ((tail ha (by decide : 0 < 5) (by omega) hk).trans (by omega))

theorem ternaryFive (h : Defect H 2) (hn : embDim H = 3)
    (hm : coeff H 2 = 5) (ho : ¬OneTemplate H) (hu : coeff H 5 ≤ 4) :
    ModalityAtLeast H 2 := by
  have ha := h.adm
  have hl : 3 ≤ lastDegree H := h.len
  have hb : coeff H 3 ≤ 7 := (ha.growth 1).trans (by
    change macaulay 2 (coeff H 2) ≤ 7;rw [hm];decide)
  have hd4 (hv : 4 ≤ coeff H 4) : coeff H 5 ≤ coeff H 4 := hu.trans hv
  have ht (k) (hk : 4 ≤ k) : coeff H (k+1) ≤ coeff H k := by
    by_cases hk' : k = 4
    · subst k
      by_cases hv : 4 ≤ coeff H 4
      · exact hd4 hv
      exact down ha (by decide) (by omega)
    exact below_five ha hu (by omega)
  by_cases h3 : coeff H 3 = 7
  · have he : 4 ≤ lastDegree H := by
      by_contra! hh
      have h0 := beyond hh
      apply h.outside
      rw [early_end ha hl h0,hn,hm,h3]
      unfold FiniteTemplate;decide
    have hc : coeff H 4 ≤ 9 := (ha.growth 2).trans (by
      change macaulay 3 (coeff H 3) ≤ 9;rw [h3];decide)
    by_cases hv : coeff H 4 = 9
    · have he' : 5 ≤ lastDegree H := by
        by_contra! hh
        have ht := take_next he (by omega)
        rw [take_four ha hl,hn,hm,h3,hv,List.take_of_length_le
          (by unfold lastDegree at hh;omega)] at ht
        apply ho
        rw [ht]
        unfold OneTemplate;decide
      refine Curve.lower_bound ha (by decide) he' ?_ (show coeff H 5 ≤ 10 by omega)
        (fun k hk _ ↦ ht _ (by omega))
      intro k hk he;interval_cases k
      · exact hn
      · exact hm
      · exact h3
      exact hv
    refine Curve.lower_bound ha (by decide) he ?_ (show coeff H 4 ≤ 8 by omega)
      (fun k hk _ ↦ ht _ hk)
    intro k hk he;interval_cases k
    · exact hn
    · exact hm
    exact h3
  by_cases hc : coeff H 4 ≤ coeff H 3
  · refine Curve.lower_bound ha le_rfl hl ?_ (show coeff H 3 ≤ 6 by omega) ?_
    · intro k hk he;interval_cases k
      · exact hn
      exact hm
    intro k hk _
    rcases hk.eq_or_lt with rfl|hk
    · exact hc
    exact ht _ hk
  have hb' : 4 ≤ coeff H 3 := by
    by_contra! hh
    exact hc (down ha (by decide : 0 < 3) (by omega))
  have hw : coeff H 4 ≤ coeff H 3+1 := (ha.growth 2).trans (by
    change macaulay 3 (coeff H 3) ≤ coeff H 3+1
    have : coeff H 3 ≤ 6 := by omega
    interval_cases coeff H 3 <;> decide)
  exact Ribbon.lower (m := coeff H 3 - 4) ⟨ha,by omega,hn,hm,by omega,by omega,hu⟩

theorem ternary_done (h : Defect H 2) (hn : embDim H = 3)
    (hm : 3 ≤ coeff H 2) (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  by_cases ht : 5 ≤ coeff H 5
  · exact h.high_tail (.inl (by decide)) le_rfl ht
  have hu := h.small
  rw [hn] at hu
  change coeff H 2 < 6 at hu
  interval_cases h2 : coeff H 2
  · exact ternaryThree h.adm hn h.len h2 ho (by omega)
  · exact ternaryFour h.adm hn h.len h2 ho (by omega)
  exact ternaryFive h hn h2 ho (by omega)
end HilbertModality.Rows.Defect
