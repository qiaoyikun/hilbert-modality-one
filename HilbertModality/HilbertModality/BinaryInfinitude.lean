import HilbertModality.RepeatLower
import HilbertModality.CubeResult
import HilbertModality.NearResult
import HilbertModality.FarResult
import HilbertModality.BinQuartic

/-! Exhaust the binary first defects in degree three. -/
namespace HilbertModality.Rows
variable {H : HF}

theorem last_band (ha : Admissible H) (he : 3 ≤ lastDegree H) {i : ℕ}
    (hi : i < 3) (hh : coeff H 3 = i+1) :
    ∃ t, 3 ≤ t ∧ t ≤ lastDegree H ∧
      (∀ k, 3 ≤ k → k ≤ t → coeff H k = i+1) ∧ ∀ k, t < k → coeff H k ≤ i := by
  have hs : i < coeff H 3 := by omega
  let t := height H i
  have hl : 3 ≤ t := le_height hs
  have ht : i < coeff H t :=
    Nat.findGreatest_spec (P := fun k ↦ i < coeff H k) he hs
  refine ⟨t,hl,Nat.findGreatest_le _,?_,?_⟩
  · intro k hk hkt
    have hu := tail ha (by decide : 0 < 3) (by omega) hk
    have hd := tail ha (by omega : 0 < k) (by omega) hkt
    omega
  intro k hk
  by_contra! hm
  exact hk.not_ge (le_height hm)

theorem band3 (h : Defect H 3) (hn : embDim H = 2)
    (h₂ : coeff H 2 = 3) (h₃ : coeff H 3 = 3) : ModalityAtLeast H 1 := by
  have he := h.len
  obtain ⟨t,hl,ht,hb,hd⟩ := last_band h.adm he.le (by decide : 2 < 3) h₃
  rcases ht.eq_or_lt with rfl|ht
  · by_cases h6 : 6 ≤ lastDegree H
    · refine Cube.lower ⟨h.adm,hn,h6,fun k hk hh ↦ ?_⟩
      rcases hk.eq_or_lt with rfl|hk
      · exact h₂
      exact hb _ hk hh
    have hs : H.drop 3 = block 3 (H.drop 3).length := by
      apply List.eq_replicate_of_mem
      intro b hm
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
      rw [List.getElem_drop,← coeff_get]
      rw [List.length_drop] at hi
      exact hb _ (by omega) (by unfold lastDegree;omega)
    have hh : H = [1,2,3] ++ block 3 (H.drop 3).length := by
      have hh := List.take_append_drop 3 H
      rw [take_three h.adm (by omega),hn,h₂] at hh
      exact hh.symm.trans (congrArg ([1,2,3] ++ ·) hs)
    apply (h.outside _).elim
    apply finite_rows_split.mpr
    right;right;right;right;right;left
    simp only [f8,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨by rw [List.length_drop];unfold lastDegree at he;omega,
      by rw [List.length_drop];unfold lastDegree at h6;omega⟩,hh⟩
  exact Frame.binary h.adm hn h₂ h₃ hl (hb t hl le_rfl)
    (pos h.adm.wellFormed (by omega) ht) (hd _ (by omega))

theorem singleTwo (h : Defect H 3) (hn : embDim H = 2)
    (hs : Twins.Shape H 3) : ModalityAtLeast H 1 := by
  have he := h.len
  have hm : coeff H 4 = 1 := by rw [hs.tail _ (by decide) he,if_neg (by decide)]
  have hh := one_tail h.adm (by decide : 0 < 4) hm
  rw [take_four h.adm he.le,hn,hs.second,Twins.third hs] at hh
  by_cases h4 : lastDegree H = 4
  · have ht : (H.drop 4).length = 1 := by rw [List.length_drop];unfold lastDegree at h4;omega
    rw [ht] at hh
    rw [hh]
    exact Quartic.lower
  by_cases h6 : lastDegree H = 6
  · exact Twins.Far.lower ⟨hs,by omega,fun _ ↦ h6⟩
  apply (h.outside _).elim
  apply finite_rows_split.mpr
  right;right;right;right;left
  simp only [f7,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨?_,hh⟩
  rw [List.length_drop]
  unfold lastDegree at he h4 h6
  omega

theorem band2 (h : Defect H 3) (hn : embDim H = 2)
    (h₂ : coeff H 2 = 3) (h₃ : coeff H 3 = 2) : ModalityAtLeast H 1 := by
  obtain ⟨t,hl,ht,hb,hd⟩ := last_band h.adm h.len.le (by decide : 1 < 3) h₃
  have hs : Twins.Shape H t := by
    refine ⟨h.adm,hn,h₂,hl,ht,?_⟩
    intro k hk he
    split
    · exact hb k hk (by assumption)
    have := hd k (by omega)
    have := pos h.adm.wellFormed (by omega : 0 < k) he
    omega
  rcases hl.eq_or_lt with rfl|hl
  · exact singleTwo h hn hs
  by_cases he : lastDegree H ≤ 2*t-2
  · exact Twins.Near.lower ⟨hs,hl,he⟩
  exact Twins.Far.lower ⟨hs,by omega,by omega⟩

theorem binaryInfinitude : Defect.BinaryCases := by
  intro H d h hn hd hh
  have h₂ := h.full 2 (by decide) (by omega)
  rw [hn,binary_monomials] at h₂
  rcases hh with ⟨rfl,h₃⟩|⟨rfl,h₃⟩|⟨rfl,h₄,h₅⟩|⟨hd,h₁,h₂'⟩
  · exact band2 h hn h₂ h₃
  · exact band3 h hn h₂ h₃
  · exact Repeat.pair h hn h₄ h₅
  exact Repeat.triple h hn hd h₁ h₂'
end HilbertModality.Rows
