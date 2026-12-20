import HilbertModality.BinaryQuarticCutoff
import HilbertModality.BinaryQuarticTwo
import HilbertModality.BinaryQuarticThree
import HilbertModality.BinaryQuarticPlateau
import HilbertModality.BinaryQuinticTail
import HilbertModality.BinaryQuarticTop

/-! All binary first defects in degree four with a further layer, and the row D upper bound. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {k : ℕ}

theorem tail_after_two (ha : Admissible H) (hk : 2 ≤ k) (hm : coeff H k = 2) :
    ∃ t s, H = H.take k ++ block 2 (t+1) ++ block 1 s := by
  obtain ⟨d,hd,he,hp,hi⟩ := terminal_segment ha (by omega) hm hk (by decide)
  have ht := take_segment (by omega) he (by omega) hp
  rw [show d+1-k = d-k+1 by omega] at ht
  refine ⟨d-k,?_⟩
  rw [← ht]
  rcases he.eq_or_lt with h|h
  · exact ⟨0,by rw [h,take_end (by omega)];simp [block]⟩
  have hu := pos ha.wellFormed (by omega : 0 < d+1) h
  exact ⟨_,one_tail ha (by omega) (by omega)⟩

theorem Defect.binary_four (h : Defect H 4) (hn : embDim H = 2) (ho : ¬OneTemplate H) :
    ModalityAtLeast H 2 := by
  have he := h.len
  have hp := h.small
  rw [hn,binary_monomials] at hp
  have ht := h.full 2 (by decide) (by decide)
  have hu := h.full 3 (by decide) (by decide)
  rw [hn,binary_monomials] at ht hu
  have hh : H.take 5 = [1,2,3,4,coeff H 4] := by
    rw [take_next (by omega : 4 ≤ lastDegree H) (by omega),take_four h.adm (by omega),
      hn,ht,hu]
    rfl
  have hq := down h.adm (by decide : 0 < 4) (by omega)
  have hm := pos h.adm.wellFormed (by decide : 0 < 5) he
  change coeff H 5 ≤ coeff H 4 at hq
  have hl : coeff H 4 ≠ 1 := fun h4 ↦ h.outside (f6_tail h.adm he hn ht hu h4)
  have h2 : 2 ≤ coeff H 4 := by omega
  interval_cases h4 : coeff H 4
  · by_cases h5 : coeff H 5 = 2
    · exact Flat.two h hn h4 h5 le_rfl
    have hh' := one_tail h.adm (by decide : 0 < 5) (by omega)
    rw [hh] at hh'
    obtain ⟨t,hs⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ (H.drop 5).length by
      rw [List.length_drop];unfold lastDegree at he;omega)
    rw [hs] at hh'
    exact hh'.symm ▸ Tower.TwoOne.lower t
  · interval_cases h5 : coeff H 5
    · have hf := h.prev
      rw [hn] at hf
      exact vary_rank h.adm (by decide : 2 ≤ 4) he.le (by decide) hn.ge hf
        (by norm_num [h5]) (by norm_num [h5]) (by norm_num [h4,h5])
        (by rw [binary_monomials];omega)
        (by norm_num [binary_monomials,h4,h5])
    · obtain ⟨t,s,hc⟩ := tail_after_two h.adm (by decide) h5
      rw [hh] at hc
      exact hc.symm ▸ Tower.ThreeTwo.lower t s
    exact Flat.three h hn h4 h5.ge (by decide) le_rfl (by decide)
  exact h.four_at_four hn h4 ho

theorem upperRowD (h : rowD H = true) : ModalityAtMost H 1 := by
  simp only [rowD,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with (he|⟨hs,he⟩)|⟨⟨hm,hu⟩,he⟩
  · rw [he];exact Binary.Lifting.short
  · obtain ⟨s,hs'⟩ := Nat.exists_eq_add_of_le' hs
    rw [he,hs']
    exact Binary.Lifting.long s
  rw [he]
  exact Binary.Four.plateau _ hm hu
end HilbertModality.Rows
