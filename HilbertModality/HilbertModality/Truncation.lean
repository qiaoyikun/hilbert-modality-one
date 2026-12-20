import HilbertModality.Statements
import HilbertModality.Augmentation

/-! The augmentation ideal of a truncated polynomial algebra and its quotients. -/
noncomputable section
namespace HilbertModality

open IsLocalRing

theorem variableIdeal_le_ker (n : ℕ) :
    variableIdeal n ≤ RingHom.ker (MvPolynomial.constantCoeff : Poly n →+* ℂ) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact MvPolynomial.constantCoeff_X ℂ i

theorem sub_scalar_mem_variableIdeal {n : ℕ} (p : Poly n) :
    ∃ c : ℂ, p - algebraMap ℂ (Poly n) c ∈ variableIdeal n := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, ?_⟩
    change MvPolynomial.C a - MvPolynomial.C a ∈ variableIdeal n
    rw [sub_self]
    exact (variableIdeal n).zero_mem
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (variableIdeal n).add_mem ha hb
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem nontrivial_trunc (H : HF) : Nontrivial (Trunc H) := by
  apply Ideal.Quotient.nontrivial
  rw [Ideal.ne_top_iff_one]
  intro hu
  have h₁ : cutoff H ≤ variableIdeal (embDim H) := by
    simpa only [pow_one] using
      (Ideal.pow_le_pow_right (I := variableIdeal (embDim H)) (Nat.succ_pos (lastDegree H)))
  have h₂ := variableIdeal_le_ker _ (h₁ hu)
  rw [RingHom.mem_ker, map_one] at h₂
  exact one_ne_zero h₂

theorem plusIdeal_nilpotent (H : HF) : plusIdeal H ^ (lastDegree H + 1) = ⊥ := by
  rw [plusIdeal, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _

theorem sub_scalar_mem_plusIdeal (H : HF) (a : Trunc H) :
    ∃ c : ℂ, a - algebraMap ℂ (Trunc H) c ∈ plusIdeal H :=
  Augmentation.map (Ideal.Quotient.mkₐ ℂ (cutoff H)) (Ideal.Quotient.mkₐ_surjective _ _)
    sub_scalar_mem_variableIdeal a

theorem finiteDimensional_trunc (H : HF) : FiniteDimensional ℂ (Trunc H) :=
  Augmentation.finite (plusIdeal_nilpotent H) (sub_scalar_mem_plusIdeal H)

/-- The augmentation ideal in the quotient of the truncated algebra. -/
def quotientIdeal (H : HF) (J : Ideal (Trunc H)) : Ideal (Trunc H ⧸ J) :=
  Ideal.map (Ideal.Quotient.mk J) (plusIdeal H)

theorem quotientIdeal_nilpotent (H : HF) (J : Ideal (Trunc H)) :
    quotientIdeal H J ^ (lastDegree H + 1) = ⊥ := by
  rw [quotientIdeal, ← Ideal.map_pow, plusIdeal_nilpotent, Ideal.map_bot]

theorem sub_scalar_mem_quotientIdeal {H : HF} (J : Ideal (Trunc H)) (a : Trunc H ⧸ J) :
    ∃ c : ℂ, a - algebraMap ℂ (Trunc H ⧸ J) c ∈ quotientIdeal H J :=
  Augmentation.map (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ_surjective _ _)
    (sub_scalar_mem_plusIdeal H) a

theorem nontrivial_of_mem_Y {H : HF} {J : Ideal (Trunc H)} (h : J ∈ Y H) :
    Nontrivial (Trunc H ⧸ J) := by
  have ht := nontrivial_trunc H
  apply Ideal.Quotient.nontrivial
  rw [Ideal.ne_top_iff_one]
  intro hu
  have h₁ : J ≤ plusIdeal H := h.2.1.trans (by
    simpa only [pow_one] using (Ideal.pow_le_pow_right (I := plusIdeal H) (show 1 ≤ 2 by decide)))
  have h₂ := Ideal.pow_mem_pow (h₁ hu) (lastDegree H + 1)
  rw [plusIdeal_nilpotent, Ideal.mem_bot, one_pow] at h₂
  exact one_ne_zero h₂

/-- Quotients by ideals on the presentation locus are split local algebras. -/
theorem quotient_local_data {H : HF} {J : Ideal (Trunc H)} (h : J ∈ Y H) :
    ∃ A : LocalModel, ∃ f : (Trunc H ⧸ J) ≃ₐ[ℂ] A.carrier,
      ∀ i, (quotientPower H J i).map f.toLinearMap = powerSpace A i := by
  let T := Trunc H ⧸ J
  have nt := nontrivial_of_mem_Y h
  have ht := finiteDimensional_trunc H
  have hf : FiniteDimensional ℂ T := inferInstanceAs (FiniteDimensional ℂ (Trunc H ⧸ J))
  obtain ⟨loc, hm, hr⟩ := Augmentation.local_of_pow
    (quotientIdeal_nilpotent H J) (sub_scalar_mem_quotientIdeal J)
  let A : LocalModel :=
    { carrier := T
      artinian := IsArtinianRing.of_finite ℂ T
      residue := hr }
  refine ⟨A, (AlgEquiv.refl : T ≃ₐ[ℂ] T), fun i ↦ ?_⟩
  change Submodule.map (LinearMap.id : T →ₗ[ℂ] T) (quotientPower H J i) =
    Submodule.restrictScalars ℂ (maximalIdeal T ^ i)
  rw [Submodule.map_id, hm, quotientPower, Ideal.map_pow]
  rfl

end HilbertModality
