import HilbertModality.FiniteTransport

/-! Polynomial families on the affine line detect infinitely many classes. -/
noncomputable section
namespace HilbertModality

open MvPolynomial

theorem affineLine :
    IrreducibleAffine (Set.univ : Set (Vec 1)) ∧ natDim 1 ≤ affineDim (Set.univ : Set (Vec 1)) := by
  letI : (⊥ : Ideal (Poly 1)).IsPrime := Ideal.bot_prime
  have hz : vanishingIdeal (Set.univ : Set (Vec 1)) = ⊥ := by
    simpa only [zeroLocus_bot] using
      IsPrime.vanishingIdeal_zeroLocus (⊥ : Ideal (Poly 1))
  constructor
  · refine ⟨Set.univ_nonempty, ?_, ?_⟩
    · rw [AlgebraicSet, hz, zeroLocus_bot]
      rfl
    · rw [hz]
      infer_instance
  · rw [affineDim_eq_krullDim, hz, show natDim 1 = 1 by simp [natDim],
      Order.one_le_krullDim_iff]
    let I := vanishingIdeal ({0} : Set (Vec 1))
    refine ⟨⟨⟨⊥, Ideal.bot_prime⟩, show (⊥ : Ideal (Poly 1)) ≤ ⊥ from le_rfl⟩,
      ⟨⟨I, inferInstance⟩, show (⊥ : Ideal (Poly 1)) ≤ I from bot_le⟩, ?_⟩
    change (⊥ : Ideal (Poly 1)) < I
    refine lt_of_le_not_ge bot_le fun h ↦ ?_
    have hx : (MvPolynomial.X 0 : Poly 1) ∈ I := by
      simp [I, mem_vanishingIdeal_iff]
    exact MvPolynomial.X_ne_zero (R := ℂ) 0 (h hx)

/-- The family-to-modality implication at the first positive threshold. -/
theorem modalityAtLeast_one_of_family {H : HF} (hf : FamilyAtLeast H 1) :
    ModalityAtLeast H 1 := by
  by_contra hn
  have hc := (finitelyManyClasses_iff_not_one H).mpr hn
  exact hn ((((finitelyManyClasses_iff_finiteLawOrbits H).mp hc).family_thresholds 1).mpr hf)

end HilbertModality
