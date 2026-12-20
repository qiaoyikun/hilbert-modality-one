import HilbertModality.LineDrop
import HilbertModality.GrowthTwo
import HilbertModality.VerticalBounds

/-! Higher first defects with small next layer. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {r n d : ℕ}

theorem cut_rank (ha : Admissible H) (hd : 2 ≤ d) (he : d < lastDegree H)
    (hn : 2 ≤ n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1)) (hq : 3 ≤ coeff H (d+1))
    (ht : coeff H (d+1) ≤ d+1) (hr : coeff H (d+1) ≤ coeff H d)
    (hb : coeff H d ≤ monomialCount n d)
    (hg : n*(n-2) + r ≤ (coeff H d - coeff H (d+1)) * (monomialCount n d - coeff H d)) :
    ModalityAtLeast H r := by
  have h : Cut.Shape H n d (coeff H (d+1)) (coeff H d - coeff H (d+1)) :=
    ⟨ha,hd,he,hn,hu,hm,hq,ht,by omega,rfl,by omega⟩
  apply Cut.lower h
  rwa [Nat.add_sub_of_le hr]

theorem cut_two (ha : Admissible H) (hd : 3 ≤ d) (he : d < lastDegree H)
    (hn : 3 ≤ n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : 3 ≤ coeff H (d+1)) (ht : coeff H (d+1) ≤ 4)
    (hr : coeff H (d+1) < coeff H d) (hb : coeff H d < monomialCount n d) :
    ModalityAtLeast H 2 := by
  refine cut_rank ha (by omega) he (by omega) hu hm hq (by omega) hr.le hb.le ?_
  have h₁ : 1 ≤ coeff H d - coeff H (d+1) := by omega
  have h₂ : 1 ≤ monomialCount n d - coeff H d := by omega
  have hh := higher_count hn hd
  have h₃ : n*(n-2) + 3 ≤ coeff H d - coeff H (d+1) + (monomialCount n d - coeff H d) := by
    have := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    rw [Nat.mul_sub]
    omega
  nlinarith only [h₁,h₂,h₃]

theorem next_bound (h : 0 < coeff H (d+1)) :
    d < lastDegree H := by
  by_contra! hu
  rw [beyond (by omega)] at h
  omega

/-- This bound only uses an n-variable block in the preceding layer. -/
theorem short_two (ha : Admissible H) (hd : 3 ≤ d) (he : d < lastDegree H)
    (hn : 3 ≤ n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hb : coeff H d < monomialCount n d)
    (ht : coeff H (d+1) ≤ 4)
    (hx : n = 3 → d = 3 → 2 ≤ coeff H d) : ModalityAtLeast H 2 := by
  by_cases h : coeff H (d+1) < coeff H d
  · by_cases hq : coeff H (d+1) ≤ n
    · exact drop_two ha hd he.le (by omega) hu (.inl hn) hm hq (by omega) h hb (fun _ _ ↦ he)
    exact cut_two ha hd he hn hu hm (by omega) ht h hb
  have hm' := (count_mono (by omega : 0 < d-1) hn).trans hm
  by_cases hq : coeff H d ≤ d
  · by_cases hh : 2 ≤ coeff H d
    · exact Vertical.narrow ha hd (hn.trans hu) hm' hh hq (by omega)
    exact plateau_two ha hd he (by omega) hu hm (by omega) hq (.inl hn)
      (by intro h₁ h₂;have := hx h₁ h₂;omega)
  exact Vertical.wide ha hd (hn.trans hu) hm' (by omega) (by omega) (by omega)

theorem Defect.higher_two (h : Defect H d) (hn : 3 ≤ embDim H) (hd : 3 ≤ d)
    (ht : d = 3 → 5 ≤ coeff H 4 → ModalityAtLeast H 2) : ModalityAtLeast H 2 := by
  by_cases hq : 5 ≤ coeff H (d+1)
  · by_cases hx : d = 3
    · exact ht hx (by subst d;exact hq)
    exact h.high_tail (.inl (by omega)) (by omega) hq
  apply short_two h.adm hd h.len hn le_rfl h.prev h.small (by omega)
  intro hh he
  subst d
  have h₂ := h.full 2 (by decide) (by decide)
  rw [hh] at h₂
  have hp := pos h.adm.wellFormed (by decide : 0 < 3) h.len.le
  by_contra! hq'
  exact h.outside (f12_tail h.adm h.len hh h₂ (by omega))
end HilbertModality.Rows
