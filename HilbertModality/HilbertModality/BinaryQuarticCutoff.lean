import HilbertModality.BinaryQuarticRays
import HilbertModality.BinaryQuarticLong

/-! Split off a constant segment and finish every binary case with four in degree four. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {k d : ℕ}

theorem terminal_segment {m : ℕ} (ha : Admissible H)
    (hk : 0 < k) (hm : coeff H k = m) (hb : m ≤ k) (hp : 0 < m) :
    ∃ d, k ≤ d ∧ d ≤ lastDegree H ∧ (∀ j, k ≤ j → j ≤ d → coeff H j = m) ∧
      coeff H (d+1) < m := by
  let d := height H (m-1)
  have hi : m-1 < coeff H k := by omega
  have he : k ≤ lastDegree H := by
    by_contra! h
    rw [beyond h] at hi;omega
  have hd : k ≤ d := le_height hi
  have hl : d ≤ lastDegree H := Nat.findGreatest_le _
  have hh : m-1 < coeff H d :=
    Nat.findGreatest_spec (P := fun j ↦ m-1 < coeff H j) he hi
  refine ⟨d,hd,hl,?_,?_⟩
  · intro j hj hu
    have hv := tail ha hk (by omega) hj
    have hw := tail ha (k := j) (by omega) (by omega) hu
    omega
  by_contra! ht
  have : d+1 ≤ d := le_height (show m-1 < coeff H (d+1) by omega)
  omega

theorem take_segment {m : ℕ} (hk : k ≤ d+1) (he : d ≤ lastDegree H)
    (hh : 0 < lastDegree H) (h : ∀ j, k ≤ j → j ≤ d → coeff H j = m) :
    H.take (d+1) = H.take k ++ block m (d+1-k) := by
  have hl : d+1 ≤ H.length := by unfold lastDegree at hh he;omega
  have hl' : ((H.take (d+1)).drop k).length = d+1-k := by
    rw [List.length_drop,List.length_take,min_eq_left hl]
  have ht : (H.take (d+1)).drop k = block m (d+1-k) := by
    rw [← hl']
    apply List.eq_replicate_of_mem
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    rw [hl'] at hi
    rw [List.getElem_drop,List.getElem_take,← coeff_get]
    exact h _ (by omega) (by omega)
  have ht' := List.take_append_drop k (H.take (d+1))
  rw [ht,List.take_take,min_eq_left hk] at ht'
  exact ht'.symm

theorem take_end (he : 0 < lastDegree H) : H.take (lastDegree H + 1) = H := by
  apply List.take_of_length_le
  unfold lastDegree at *
  omega

theorem Defect.four_at_four (h : Defect H 4) (hn : embDim H = 2)
    (hp : coeff H 4 = 4) (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  have he := h.len
  have h₂ := h.full 2 (by decide) (by decide)
  have h₃ := h.full 3 (by decide) (by decide)
  rw [hn,binary_monomials] at h₂ h₃
  obtain ⟨d,hd,hl,ht,hu⟩ := terminal_segment h.adm (by decide : 0 < 4) hp le_rfl (by decide)
  rcases hl.eq_or_lt with rfl|hl
  · have hh := take_segment (by omega : 4 ≤ _+1) le_rfl (by omega) ht
    rw [take_end (by omega),take_four h.adm (by omega),hn,h₂,h₃,
      show lastDegree H+1-4 = lastDegree H-3 by omega] at hh
    by_cases hx : 8 ≤ lastDegree H
    · exact hh.symm ▸ Tower.Quadruple.lower hx
    exfalso
    apply ho
    apply one_rows_split.mpr
    refine .inr (.inr (.inr (.inl ?_)))
    simp only [rowD,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    have hj : (H.drop 4).length = lastDegree H-3 := by rw [List.length_drop];unfold lastDegree;omega
    exact .inr ⟨⟨by omega,by omega⟩,by rwa [hj]⟩
  have hq := pos h.adm.wellFormed (by omega : 0 < d+1) hl
  exact QuarticDrop.lower (q := coeff H (d+1))
    ⟨h.adm,hn,hl,hd,h₃.ge,ht,hq,by omega,rfl⟩
end HilbertModality.Rows
