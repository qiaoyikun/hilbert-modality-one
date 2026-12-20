import HilbertModality.HighDefect
import HilbertModality.StemMatrix

namespace HilbertModality.Rows
variable {H : HF} {d n : ℕ}

namespace Defect

def BinaryCases : Prop := ∀ H d, Defect H d → embDim H = 2 → 3 ≤ d →
  ((d = 3 ∧ coeff H 3 = 2) ∨ (d = 3 ∧ coeff H 3 = 3) ∨
    (d = 4 ∧ coeff H 4 = 2 ∧ coeff H 5 = 2) ∨
    (4 ≤ d ∧ coeff H d = 3 ∧ coeff H (d+1) = 3)) →
  ModalityAtLeast H 1

theorem binary (h : Defect H d) (hn : embDim H = 2) (hd : 3 ≤ d)
    (hb : BinaryCases) : ModalityAtLeast H 1 := by
  have he := h.len
  have ht := h.small
  rw [hn,binary_monomials] at ht
  have hu := down h.adm (by omega : 0 < d) (by omega)
  have hp := pos h.adm.wellFormed (by omega : 0 < d) he.le
  have h₂ := h.full 2 (by decide) (by omega)
  rw [hn,binary_monomials] at h₂
  by_cases hm : 4 ≤ coeff H d
  · exact h.at_least_four hm (by omega)
  by_cases h3 : d = 3
  · subst d
    by_cases ho : coeff H 3 = 1
    · exact (h.outside (f5_tail h.adm (by omega) hn h₂ ho)).elim
    apply hb H 3 h hn le_rfl
    omega
  by_cases hs : coeff H (d+1) < coeff H d
  · exact strict_drop h.adm hd he.le (by decide : 2 ≤ 2) hn.ge (.inr (by omega))
      (by simpa only [hn] using h.prev) (by omega) (by omega) hs (by rw [binary_monomials];omega)
  by_cases hq : coeff H d = 3
  · exact hb H d h hn hd (by omega)
  by_cases hh : 5 ≤ d
  · exact plateau h.adm hd he (by decide : 2 ≤ 2) hn.ge
      (by simpa only [hn] using h.prev) (by omega) (by omega) (.inr hh) (.inl (by omega))
  have h₄ : d = 4 := by omega
  subst d
  by_cases ho : coeff H 4 = 1
  · have h₃ := h.full 3 (by decide) (by decide)
    rw [hn,binary_monomials] at h₃
    exact (h.outside (f6_tail h.adm he hn h₂ h₃ ho)).elim
  apply hb H 4 h hn hd
  change coeff H 5 ≤ coeff H 4 at hu
  change ¬ coeff H 5 < coeff H 4 at hs
  omega

end Defect

end HilbertModality.Rows

/-! The remaining alternatives after the uniform infinitude proofs. -/
namespace HilbertModality.Rows
variable {H : HF} {d n : ℕ}

open TopLayer
namespace Defect

def TernaryCases : Prop := ∀ H, Admissible H → ¬ FiniteTemplate H →
  embDim H = 3 → 3 ≤ lastDegree H → coeff H 4 ≤ 3 →
  ((coeff H 2 = 3 ∧ 3 ≤ coeff H 3 ∧ coeff H 3 ≤ 4) ∨
    (coeff H 2 = 4 ∧ coeff H 3 ≤ 5) ∨ (coeff H 2 = 5 ∧ coeff H 3 ≤ 7)) →
  ModalityAtLeast H 1

theorem small_start {q} {L : HF} (h : PossibleStart n L q)
    (he : 1 ≤ L.length) (hn : 4 ≤ n) (hm : coeff (seq n L q) 2 ≤ 5) :
    seq n L q = [1,4,5,7] := by
  rcases h with hh|hh|⟨rfl,hh|hh⟩
  · omega
  · have : 6 ≤ monomialCount (n-1) 2 := count_mono (by decide : 0 < 2) (by omega : 3 ≤ n-1)
    omega
  · simp only [f11,Bool.or_eq_true,beq_iff_eq] at hh
    have hlen : (seq 3 L q).length = L.length + 3 := by simp [seq]
    rcases hh with hh|hh
    · rw [hh] at hlen
      change 3 = L.length + 3 at hlen
      omega
    change 1 :: 3 :: (L ++ [q]) = [1,3,5,7] at hh
    simp at hh
    change 1 :: 4 :: (L ++ [q]) = _
    rw [hh]
  have hx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).2
  have hs := congrArg (fun H ↦ coeff H 2) hx
  change coeff (seq 4 L q) 2 = 6 at hs
  omega

theorem reduce (hb : BinaryCases) (ht : TernaryCases) (hu : ModalityAtLeast [1,4,5,7] 1) :
    RemainingInfinitude := by
  intro n L q ha hf he hm _ hs hk _ _
  have hl : 3 ≤ lastDegree (seq n L q) := by rw [degree];omega
  obtain ⟨d,h⟩ := first_defect ha hf hl (fun h ↦ hk (.inl h))
  by_cases hd : d = 2
  · subst d
    by_cases hh : 6 ≤ coeff (seq n L q) 2
    · exact h.high_second hh
    obtain ⟨hn,hc,hr⟩ := h.small_second hm (by omega)
    by_cases hx : 4 ≤ coeff (seq n L q) 4
    · exact hc hx
    change 3 ≤ n at hn
    by_cases h4 : 4 ≤ n
    · rw [small_start hs he h4 (by omega)]
      exact hu
    have h3 : embDim (seq n L q) = 3 := by change n = 3;omega
    by_cases ht' : coeff (seq n L q) 2 = 3 ∧ coeff (seq n L q) 3 ≤ 2
    · exact Stem.lower ⟨ha,h3,ht'.1,ht'.2,hl⟩
    exact ht _ ha hf h3 hl (by omega) (by omega)
  have := h.depth
  rcases h.dim.eq_or_lt with hn|hn
  · exact h.binary hn.symm (by omega) hb
  exact h.higher hn (by omega)

end Defect

end HilbertModality.Rows
