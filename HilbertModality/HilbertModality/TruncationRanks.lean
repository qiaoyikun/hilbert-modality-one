import HilbertModality.HigherModalityBounds

/-! Ranks of filtered kernels and representatives in truncated polynomial rings. -/
noncomputable section
namespace HilbertModality.PlaneCubic
open Module

section
variable {H : HF} {A : LocalModel}
abbrev power (H : HF) (i : ℕ) := (plusIdeal H ^ i).restrictScalars ℂ

set_option synthInstance.maxHeartbeats 80000 in
theorem pow_image {f : Trunc H →ₐ[ℂ] A.carrier} (hs : Function.Surjective f)
    (hf : Ideal.map f (plusIdeal H) = maximal A) (i : ℕ) :
    (power H i).map f.toLinearMap = powerSpace A i := by
  have hw : Ideal.map f (plusIdeal H ^ i) = maximal A ^ i := by rw [Ideal.map_pow, hf]
  apply Submodule.ext
  intro x
  change (∃ y ∈ plusIdeal H ^ i, f y = x) ↔ x ∈ maximal A ^ i
  rw [← hw,Ideal.mem_map_iff_of_surjective f hs]

theorem rank_full (hf : f1 H = true) (i : ℕ) : finrank ℂ (power H i) = (H.drop i).sum := by
  obtain ⟨A,hA⟩ := (f1_admissible hf).realizable
  obtain ⟨f,hs,_,hm⟩ := hA.exists_trunc_projection
  have hd : finrank ℂ (Trunc H) = finrank ℂ A.carrier :=
    (f1_trunc_rank hf).trans hA.finrank_sum.symm
  have ht := finiteDimensional_trunc H
  have hi : Function.Injective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  rw [(Submodule.equivMapOfInjective _ hi (power H i)).finrank_eq,pow_image hs hm,hA.power_rank]

theorem ranks {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    [FiniteDimensional ℂ V] (l : V →ₗ[ℂ] W) (P : Submodule ℂ V) :
    finrank ℂ (P.map l) + finrank ℂ (P ⊓ LinearMap.ker l : Submodule ℂ V) = finrank ℂ P := by
  have h := (l.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.domRestrict,LinearMap.ker_comp,
    (Submodule.equivMapOfInjective _ P.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at h
  exact h

end

section
variable {H : HF} {A : LocalModel} {f : Trunc H →ₐ[ℂ] A.carrier}

theorem kernel_rank (h : HasHilbert A H) (hs : Function.Surjective f) :
    H.sum + finrank ℂ (LinearMap.ker f.toLinearMap) = finrank ℂ (Trunc H) := by
  have ht := finiteDimensional_trunc H
  have h' := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
  rwa [LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from hs),
    finrank_top,h.finrank_sum] at h'

theorem layers (h : HasHilbert A H) (hs : Function.Surjective f)
    (hm : Ideal.map f (plusIdeal H) = maximal A) (i : ℕ) :
    (H.drop i).sum +
      finrank ℂ (power H i ⊓ LinearMap.ker f.toLinearMap : Submodule ℂ (Trunc H)) =
        finrank ℂ (power H i) := by
  have ht := finiteDimensional_trunc H
  rw [← h.power_rank,← pow_image hs hm]
  exact ranks f.toLinearMap (power H i)

set_option synthInstance.maxHeartbeats 80000 in
/-- No relations can start before the first deficient layer. -/
theorem late (h : HasHilbert A H) (hs : Function.Surjective f)
    (hm : Ideal.map f (plusIdeal H) = maximal A) (i : ℕ)
    (hd : finrank ℂ (power H i) + H.sum = finrank ℂ (Trunc H) + (H.drop i).sum) :
    RingHom.ker f ≤ plusIdeal H ^ i := by
  have ht := finiteDimensional_trunc H
  have hl := layers h hs hm i
  have hk := kernel_rank h hs
  suffices hle : LinearMap.ker f.toLinearMap ≤ power H i from hle
  apply inf_eq_right.mp
  apply Submodule.eq_of_le_of_finrank_eq inf_le_right
  omega

end

open MvPolynomial
variable {H : HF} {i : ℕ}

abbrev proj (H : HF) := Ideal.Quotient.mkₐ ℂ (cutoff H)

set_option synthInstance.maxHeartbeats 80000 in
/-- In the last layer, every class has a homogeneous representative. -/
theorem top (hd : lastDegree H = i) {z : Trunc H} (hz : z ∈ plusIdeal H ^ i) :
    ∃ p : Poly (embDim H), p ∈ homogeneousSubmodule (Fin (embDim H)) ℂ i ∧
      proj H p = z := by
  rw [plusIdeal, ← Ideal.map_pow] at hz
  obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (Ideal.Quotient.mk_surjective (I := cutoff H))).mp hz
  refine ⟨homogeneousComponent i p, homogeneousComponent_mem _ _, ?_⟩
  symm
  apply Ideal.Quotient.eq.mpr
  rw [cutoff,hd]
  exact remainder_mem_variable_power hp

theorem principal {A : LocalModel} (f : Trunc H →ₐ[ℂ] A.carrier)
    (hw : finrank ℂ (LinearMap.ker f.toLinearMap) = 1) :
    ∃ z ∈ RingHom.ker f, RingHom.ker f = Ideal.span {z} := by
  have ht := finiteDimensional_trunc H
  let W := LinearMap.ker f.toLinearMap
  let e : ℂ ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq ℂ W ((Module.finrank_self ℂ).trans hw.symm)
  let z := (e 1).val
  have hz : z ∈ RingHom.ker f := (e 1).property
  refine ⟨z,hz,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))⟩
  intro x hx
  let u : W := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := e.surjective u
  have he : c • z = x := by
    change (c • e 1).val = u.val
    rw [← map_smul,smul_eq_mul,mul_one,hc]
  rw [← he,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
end HilbertModality.PlaneCubic
