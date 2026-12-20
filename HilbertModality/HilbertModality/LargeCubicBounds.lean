import HilbertModality.TwoExtraLetters

/-! The off-list cubic lower bound for large quadratic layers and at most four quartics. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF}

namespace CubicPatch
open LargeEmbedding

theorem four (h : TopShape H) (hb : 9 ≤ coeff H 3) (ho : ¬OneTemplate H) :
    ModalityAtLeast H 2 := by
  have he : H.length = 4 := by have := h.len;unfold lastDegree at *;omega
  have ht : H = [1,4,coeff H 2,coeff H 3] := by
    simpa [← he,h.first] using take_four h.adm h.len.ge
  rcases hb.eq_or_lt with hh|hh
  · exact nine h hh.symm
  have hu := h.adm.growth 1
  change coeff H 3 ≤ macaulay 2 (coeff H 2) at hu
  have hl := h.lo
  have hr := h.hi
  by_cases h₆ : coeff H 2 = 6
  · rw [h₆] at hu
    change coeff H 3 ≤ 10 at hu
    exact six h h₆ (by omega)
  by_cases hx : coeff H 2 = 7 ∨ coeff H 2 = 8 ∨ coeff H 3 = 15
  · exact middle h hh hx
  have h₉ : coeff H 2 = 9 := by omega
  rw [h₉] at hu ht
  change coeff H 3 ≤ 16 at hu
  by_cases h₁₆ : coeff H 3 = 16
  · exact (ho (by rw [ht,h₁₆];unfold OneTemplate;decide)).elim
  apply lastLayer_lower h.adm
  have h₁₄ : coeff H 3 ≤ 14 := by omega
  have h₁₀ : 10 ≤ coeff H 3 := hh
  rw [ht]
  interval_cases coeff H 3 <;> decide

theorem all (ha : Admissible H) (hn : 4 ≤ embDim H) (he : lastDegree H = 3)
    (hm : 6 ≤ coeff H 2) (hu : coeff H 2 < 10) (hb : 9 ≤ coeff H 3)
    (ho : ¬ OneTemplate H) : ModalityAtLeast H 2 := by
  rcases hn.eq_or_lt with hn|hn
  · exact four ⟨ha,hn.symm,he,hm,by omega⟩ hb ho
  have he' : H.length = 4 := by unfold lastDegree at he;omega
  have ht : H = [1,embDim H,coeff H 2,coeff H 3] := by
    simpa [← he'] using take_four ha he.ge
  have ha' : Admissible [1,embDim H,coeff H 2,coeff H 3] := ht ▸ ha
  rw [ht]
  rcases hb.eq_or_lt with hb|hb
  · have hg := change_first ha' (by decide : 0 < 4) (show coeff H 2 ≤ 10 by omega)
    exact modality_mono_embedding
      (nine (H := [1,4,coeff H 2,coeff H 3]) ⟨hg,rfl,rfl,hm,by exact Nat.le_of_lt_succ hu⟩
        hb.symm) hn.le
  have hg := change_first ha' (by decide : 0 < 5) (show coeff H 2 ≤ 15 by omega)
  exact modality_mono_embedding (Band.five hg rfl rfl hm hu hb) hn
end CubicPatch

namespace Defect

theorem large_cubics (h : Defect H 2) (hn : 4 ≤ embDim H) (hm : 6 ≤ coeff H 2)
    (hc : coeff H 4 ≤ 4) (ho : ¬ OneTemplate H) : ModalityAtLeast H 2 := by
  rcases lt_or_ge (coeff H 3) 10 with hb|hb
  · exact h.short_cubics hn hm hb hc
      (fun he hu hb ↦ CubicPatch.all h.adm hn he hm hu hb.ge ho)
  exact h.wide_cubics hn hb hc
    (fun _ hu he ↦ CubicPatch.all h.adm hn he hm hu (by omega) ho)

end Defect
end HilbertModality.Rows
