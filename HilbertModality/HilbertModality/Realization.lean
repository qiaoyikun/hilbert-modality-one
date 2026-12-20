import HilbertModality.Powers

/-! A radical law in coordinates and its intrinsic Hilbert function. -/
noncomputable section

namespace HilbertModality

open Module

theorem coeff_zero {H : HF} (hw : wellFormed H = true) : coeff H 0 = 1 := by
  cases H with
  | nil => simp [wellFormed] at hw
  | cons a l => simpa [wellFormed] using (Bool.and_eq_true_iff.mp hw).1

theorem coeff_last_pos {H : HF} (hw : wellFormed H = true) :
    0 < coeff H (lastDegree H) := by
  cases H with
  | nil => simp [wellFormed] at hw
  | cons a l =>
    cases l with
    | nil => rw [show lastDegree [a] = 0 by rfl, coeff_zero hw]; decide
    | cons b l =>
      have ha : ∀ n ∈ b :: l, 0 < n := by
        simpa using (Bool.and_eq_true_iff.mp hw).2
      have h : l.length < (b :: l).length := by simp
      simpa [lastDegree, coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
        using ha _ (List.getElem_mem h)

theorem ModelsLaw.hasHilbert {H : HF} {A : LocalModel} {β : Law (radicalDim H)}
    (hm : ModelsLaw A β) (hx : β ∈ X H) : HasHilbert A H := by
  obtain ⟨hw, _, _, hz, hr⟩ := hx
  have hend : maximal A ^ (lastDegree H + 1) = ⊥ := by
    rw [← powerSpace_bot_iff, ← Submodule.finrank_eq_zero, ← hm.power_rank, hz]
    simp
  have hd (t : ℕ) : finrank ℂ (powerSpace A (t + 1)) = (H.drop (t + 1)).sum := by
    by_cases ht : t ≤ lastDegree H
    · exact (hm.power_rank t).symm.trans (hr t ht)
    · have hle : lastDegree H + 1 ≤ t + 1 := by omega
      have hn := eq_bot_iff.mpr ((Ideal.pow_le_pow_right hle).trans hend.le)
      have hl : H.length ≤ t + 1 := by unfold lastDegree at ht; omega
      rw [(powerSpace_bot_iff A _).mpr hn, List.drop_eq_nil_of_le hl]
      simp
  have layers (i : ℕ) : layerRank A i = coeff H i := by
    cases i with
    | zero => exact (layerRank_zero A).trans (coeff_zero hw).symm
    | succ t =>
      have h := layerRank_add A (t + 1)
      rw [hd (t + 1), hd t, drop_sum_eq H (t + 1)] at h
      exact Nat.add_right_cancel h
  refine ⟨hw, ?_, hend, layers⟩
  intro he
  have hrk := layerRank_add A (lastDegree H)
  rw [(powerSpace_bot_iff A _).mpr he, layers, finrank_bot] at hrk
  have := coeff_last_pos hw
  omega

theorem ModelsLaw.mem_X {H : HF} {A : LocalModel} {β : Law (radicalDim H)}
    (hm : ModelsLaw A β) (ha : HasHilbert A H) : β ∈ X H := by
  have h (t : ℕ) := (hm.power_rank t).trans (ha.power_rank (t + 1))
  obtain ⟨f, hi, _, hp⟩ := hm
  refine ⟨ha.1, ?_, ?_, ?_, fun t _ ↦ h t⟩
  · intro u v
    apply hi
    rw [hp, hp, mul_comm]
  · intro u v w
    apply hi
    rw [hp, hp, hp, hp, mul_assoc]
  · have hl : H.length ≤ lastDegree H + 1 := by unfold lastDegree; omega
    rw [← Submodule.finrank_eq_zero, h, List.drop_eq_nil_of_le hl]
    rfl

/-- Choose a vector space isomorphism with the radical and transport multiplication. -/
theorem exists_law_of_rank (A : LocalModel) (d : ℕ) (hd : finrank ℂ (powerSpace A 1) = d) :
    ∃ β : Law d, ModelsLaw A β := by
  have he : finrank ℂ (Vec d) = finrank ℂ (powerSpace A 1) := by simp [Vec, hd]
  let e := LinearEquiv.ofFinrankEq (Vec d) (powerSpace A 1) he
  let f := (powerSpace A 1).subtype.comp e.toLinearMap
  have hi : Function.Injective f := (powerSpace A 1).subtype_injective.comp e.injective
  have hr : LinearMap.range f = powerSpace A 1 := by
    unfold f
    have hs : LinearMap.range e.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr e.surjective
    rw [LinearMap.range_comp, hs,
      Submodule.map_top, Submodule.range_subtype]
  have mem (u v) : f u * f v ∈ powerSpace A 1 :=
    Ideal.mul_mem_left (maximal A ^ 1) _ (e v).property
  let μ := fun u v ↦ e.symm ⟨f u * f v, mem u v⟩
  have hμ (u v) : f (μ u v) = f u * f v :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let β : Law d := LinearMap.mk₂ ℂ μ
    (by intros; apply hi; simp only [hμ, map_add, add_mul])
    (by intros; apply hi; simp only [hμ, map_smul, smul_mul_assoc])
    (by intros; apply hi; simp only [hμ, map_add, mul_add])
    (by intros; apply hi; simp only [hμ, map_smul, mul_smul_comm])
  have hm : ModelsLaw A β := ⟨f, hi, hr, hμ⟩
  exact ⟨β, hm⟩

theorem HasHilbert.exists_law {H : HF} {A : LocalModel} (ha : HasHilbert A H) :
    ∃ β ∈ X H, ModelsLaw A β := by
  obtain ⟨β, hm⟩ := exists_law_of_rank A (radicalDim H) (by simp [ha.power_rank, radicalDim])
  exact ⟨β, hm.mem_X ha, hm⟩

end HilbertModality
