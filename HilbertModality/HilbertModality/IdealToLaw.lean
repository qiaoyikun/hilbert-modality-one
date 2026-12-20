import HilbertModality.Truncation
import HilbertModality.Realization

/-! A point of the ideal locus presents a law with the prescribed powers. -/
noncomputable section
namespace HilbertModality

open Module

/-- Each filtered presentation has a local algebra with the prescribed Hilbert function. -/
theorem exists_model_of_mem_Y {H : HF} {J : Ideal (Trunc H)} (h : J ∈ Y H) :
    ∃ A : LocalModel, HasHilbert A H ∧
      ∃ e : (Trunc H ⧸ J) ≃ₐ[ℂ] A.carrier,
        (quotientPower H J 1).map e.toLinearMap = powerSpace A 1 := by
  obtain ⟨A, e, he⟩ := quotient_local_data h
  have hr (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ lastDegree H + 1) :
      finrank ℂ (powerSpace A i) = (H.drop i).sum := by
    rw [← he, ← h.2.2 i hi hi']
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
  have hd : finrank ℂ (powerSpace A 1) = radicalDim H := by
    simpa [radicalDim] using hr 1 le_rfl (Nat.succ_pos _)
  obtain ⟨β, hm⟩ := exists_law_of_rank A (radicalDim H) hd
  have hpow (t : ℕ) (ht : t ≤ lastDegree H) :
      finrank ℂ (powerFromOne β t) = (H.drop (t + 1)).sum :=
    (hm.power_rank t).trans (hr _ (Nat.succ_pos t) (Nat.succ_le_succ ht))
  have hzero : powerFromOne β (lastDegree H) = ⊥ := by
    have hl : H.length ≤ lastDegree H + 1 := by unfold lastDegree; omega
    rw [← Submodule.finrank_eq_zero, hpow _ le_rfl, List.drop_eq_nil_of_le hl]
    rfl
  refine ⟨A, hm.hasHilbert ⟨h.1, ?_, ?_, hzero, hpow⟩, e, he 1⟩
  all_goals obtain ⟨f, hi, _, hp⟩ := hm
  · intro u v
    apply hi
    rw [hp, hp, mul_comm]
  · intro u v w
    apply hi
    rw [hp, hp, hp, hp, mul_assoc]

private theorem map_inverse_algEquiv {S T : Type} [CommRing S] [Algebra ℂ S]
    [CommRing T] [Algebra ℂ T]
    (e : S ≃ₐ[ℂ] T) (U : Submodule ℂ S) :
    (U.map e.toLinearMap).map e.symm.toLinearMap = U := by
  have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ e.symm_apply_apply x
  rw [← Submodule.map_comp, hid, Submodule.map_id]

/-- Transport law coordinates through a quotient identification. -/
theorem presents_of_algEquiv {H : HF} {J : Ideal (Trunc H)} (h : J ∈ Y H)
    {β : Law (radicalDim H)} (hx : β ∈ X H) {A : LocalModel} (hm : ModelsLaw A β)
    (e : (Trunc H ⧸ J) ≃ₐ[ℂ] A.carrier)
    (he : (quotientPower H J 1).map e.toLinearMap = powerSpace A 1) :
    Presents H β J := by
  obtain ⟨f, hi, hr, hp⟩ := hm
  refine ⟨hx, h, e.symm.toLinearMap.comp f, e.symm.injective.comp hi, ?_, ?_⟩
  · rw [LinearMap.range_comp, hr, ← he]
    exact map_inverse_algEquiv e _
  · intro u v
    exact (congrArg e.symm (hp u v)).trans (map_mul e.symm _ _)
/-- The totality of the incidence correspondence on the ideal side. -/
theorem exists_presents_of_mem_Y {H : HF} {J : Ideal (Trunc H)} (h : J ∈ Y H) :
    ∃ β, Presents H β J := by
  obtain ⟨A, ha, e, he⟩ := exists_model_of_mem_Y h
  obtain ⟨β, hx, hm⟩ := ha.exists_law
  exact ⟨β, presents_of_algEquiv h hx hm e he⟩

end HilbertModality

