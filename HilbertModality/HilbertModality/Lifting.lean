import HilbertModality.Generators
import HilbertModality.Isomorphism

/-!
# Lifting quotient equivalences to substitutions

An algebra equivalence between quotients lifts variable by variable.
Since the target kernel is in the square of the augmentation ideal, any
lift is surjective on the cotangent space and hence on the truncation.
-/

noncomputable section
namespace HilbertModality

variable {H : HF} {J K : Ideal (Trunc H)}

theorem isNilpotent_of_mem_plusIdeal {x : Trunc H} (hx : x ∈ plusIdeal H) :
    IsNilpotent x := by
  have hp := Ideal.pow_mem_pow hx (lastDegree H + 1)
  rw [plusIdeal_nilpotent, Ideal.mem_bot] at hp
  exact ⟨_, hp⟩

theorem mem_plusIdeal_of_not_isUnit {x : Trunc H} (hx : ¬ IsUnit x) :
    x ∈ plusIdeal H := by
  obtain ⟨c, hc⟩ := sub_scalar_mem_plusIdeal H x
  by_cases h : c = 0
  · simpa only [h, map_zero, sub_zero] using hc
  · have hu := (isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ (Trunc H))
    apply (hx ?_).elim
    simpa only [sub_add_cancel] using
      (isNilpotent_of_mem_plusIdeal hc).isUnit_add_right_of_commute hu (Commute.all _ _)

/-- A surjection onto a quotient in the ideal locus lifts to an
automorphism of the truncated polynomial algebra. -/
theorem lift_quotient_surjection (hK : K ∈ Y H) (f : Trunc H →ₐ[ℂ] (Trunc H ⧸ K))
    (hf : Function.Surjective f) :
    ∃ σ : Trunc H ≃ₐ[ℂ] Trunc H, ∀ x, Ideal.Quotient.mk K (σ x) = f x := by
  classical
  have ht := finiteDimensional_trunc H
  have hk := nontrivial_of_mem_Y hK
  let π := Ideal.Quotient.mkₐ ℂ K
  choose g hg using fun i ↦ Ideal.Quotient.mkₐ_surjective ℂ K (f (truncVar H i))
  have hg' (i) : g i ∈ plusIdeal H := by
    apply mem_plusIdeal_of_not_isUnit
    intro hi
    have hu := hi.map (Ideal.Quotient.mkₐ ℂ K)
    rw [hg] at hu
    exact ((isNilpotent_of_mem_plusIdeal (truncVar_mem H i)).map f).not_isUnit hu
  obtain ⟨F, _, hF⟩ := exists_trunc_hom (plusIdeal H) (plusIdeal_nilpotent H) g hg'
  have hcomm (x : Trunc H) : π (F x) = f x := by
    let q := Ideal.Quotient.mkₐ ℂ (cutoff H)
    have e : (π.comp F).comp q = f.comp q := by
      apply MvPolynomial.algHom_ext
      intro i
      change π (F (truncVar H i)) = f (truncVar H i)
      rw [hF]
      exact hg i
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) x
    exact DFunLike.congr_fun e p
  have hsurj : Function.Surjective F := by
    apply surjective_of_range_mod_sq F (plusIdeal H) (plusIdeal_nilpotent H)
      (sub_scalar_mem_plusIdeal H)
    intro a ha
    obtain ⟨x, hx⟩ := hf (π a)
    have hd : a - F x ∈ plusIdeal H ^ 2 :=
      hK.2.1 (Ideal.Quotient.eq.mp ((hcomm x).trans hx).symm)
    have hle : plusIdeal H ^ 2 ≤ plusIdeal H := by
      simpa only [pow_one] using Ideal.pow_le_pow_right (I := plusIdeal H) (show 1 ≤ 2 by decide)
    refine ⟨F x, ⟨x, rfl⟩, ?_, hd⟩
    simpa only [sub_sub_cancel] using (plusIdeal H).sub_mem ha (hle hd)
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective (f := F.toLinearMap)).mpr hsurj
  exact ⟨AlgEquiv.ofBijective F ⟨hinj, hsurj⟩, hcomm⟩

/-- On the presentation locus, algebraic isomorphism is precisely
equivalence under substitutions, including those with nonlinear terms. -/
theorem idealOrbit_iff_quotientEquiv (_hJ : J ∈ Y H) (hK : K ∈ Y H) :
    K ∈ idealOrbit H J ↔ Nonempty ((Trunc H ⧸ J) ≃ₐ[ℂ] (Trunc H ⧸ K)) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨Ideal.quotientEquivAlg J K σ hσ⟩
  · rintro ⟨e⟩
    obtain ⟨σ, hσ⟩ := lift_quotient_surjection hK
      (e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ J))
      (e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ J))
    refine ⟨σ, ?_⟩
    have hmem (x : Trunc H) : σ x ∈ K ↔ x ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hσ]
      change e (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
      rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    ext y
    rw [Ideal.mem_map_iff_of_surjective σ.toRingEquiv.toRingHom σ.surjective]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := σ.surjective y
      exact ⟨x, (hmem x).mp hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx

/-- The quotient and the law of an incident pair describe the same algebra. -/
theorem Presents.exists_model {β : Law (radicalDim H)} (h : Presents H β J) :
    ∃ A : LocalModel, ModelsLaw A β ∧ Nonempty ((Trunc H ⧸ J) ≃ₐ[ℂ] A.carrier) := by
  obtain ⟨A, e, he⟩ := quotient_local_data h.2.1
  obtain ⟨f, hi, hr, hm⟩ := h.2.2
  refine ⟨A, ⟨e.toLinearMap.comp f, e.injective.comp hi, ?_, ?_⟩, ⟨e⟩⟩
  · rw [LinearMap.range_comp, hr, he]
  · intro u v
    exact (congrArg e (hm u v)).trans (map_mul e _ _)

/-- The incidence relation detects exactly the same equivalence classes
on the law space and on the ideal locus. -/
theorem presents_orbit_iff {β γ : Law (radicalDim H)}
    (hβ : Presents H β J) (hγ : Presents H γ K) :
    γ ∈ lawOrbit β ↔ K ∈ idealOrbit H J := by
  obtain ⟨A, ha, ⟨e⟩⟩ := hβ.exists_model
  obtain ⟨B, hb, ⟨f⟩⟩ := hγ.exists_model
  rw [← isomorphic_iff_lawOrbit ha hb, idealOrbit_iff_quotientEquiv hβ.2.1 hγ.2.1]
  constructor
  · rintro ⟨g⟩
    exact ⟨(e.trans g).trans f.symm⟩
  · rintro ⟨g⟩
    exact ⟨(e.symm.trans g).trans f⟩

end HilbertModality
