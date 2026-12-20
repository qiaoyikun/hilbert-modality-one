import HilbertModality.Bound
import HilbertModality.LawToIdeal
import HilbertModality.Lifting

/-! Invariance of the presentation space, quotient charts and the zero thresholds. -/
noncomputable section
namespace HilbertModality
open Module

variable {H : HF} {J K : Ideal (Trunc H)}

theorem idealOrbit_refl (H : HF) (J : Ideal (Trunc H)) : J ∈ idealOrbit H J :=
  ⟨AlgEquiv.refl, (Ideal.map_id _).symm⟩

theorem map_plusIdeal (σ : Trunc H ≃ₐ[ℂ] Trunc H) :
    Ideal.map σ.toRingEquiv.toRingHom (plusIdeal H) = plusIdeal H := by
  have ht := nontrivial_trunc H
  have h (e : Trunc H ≃ₐ[ℂ] Trunc H) {x : Trunc H} (hx : x ∈ plusIdeal H) :
      e x ∈ plusIdeal H :=
    mem_plusIdeal_of_not_isUnit ((isNilpotent_of_mem_plusIdeal hx).map e).not_isUnit
  ext y
  rw [Ideal.mem_map_iff_of_surjective σ.toRingEquiv.toRingHom σ.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h σ hx
  · exact fun hy ↦ ⟨_, h σ.symm hy, σ.apply_symm_apply _⟩

theorem map_quotientPower_substitution (σ : Trunc H ≃ₐ[ℂ] Trunc H)
    (hσ : K = Ideal.map σ.toRingEquiv.toRingHom J) (i : ℕ) :
    (quotientPower H J i).map (Ideal.quotientEquivAlg J K σ hσ).toLinearMap =
      quotientPower H K i := by
  let e := Ideal.quotientEquivAlg J K σ hσ
  have hmk (x : Trunc H) : e (Ideal.Quotient.mk J x) = Ideal.Quotient.mk K (σ x) := rfl
  have he : Ideal.map σ.toRingEquiv.toRingHom (plusIdeal H ^ i) = plusIdeal H ^ i := by
    rw [Ideal.map_pow, map_plusIdeal]
  ext y
  change (∃ z ∈ Ideal.map (Ideal.Quotient.mk J) (plusIdeal H ^ i), e z = y) ↔
    y ∈ Ideal.map (Ideal.Quotient.mk K) (plusIdeal H ^ i)
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [hmk]
    apply Ideal.mem_map_of_mem
    exact he.le (Ideal.mem_map_of_mem _ hx)
  · intro hy
    obtain ⟨x, hx, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ σ.surjective).mp (he.ge hx)
    exact ⟨_, Ideal.mem_map_of_mem _ ha, hmk a⟩

theorem idealOrbit_subset_Y (hJ : J ∈ Y H) : idealOrbit H J ⊆ Y H := by
  rintro K ⟨σ, hσ⟩
  refine ⟨hJ.1, ?_, fun i hi hi' ↦ ?_⟩
  · rw [hσ]
    exact (Ideal.map_mono hJ.2.1).trans (by rw [Ideal.map_pow, map_plusIdeal])
  · rw [← map_quotientPower_substitution σ hσ, ← hJ.2.2 i hi hi']
    let e := Ideal.quotientEquivAlg J K σ hσ
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm

theorem idealOrbit_eq (hJ : J ∈ Y H) (hK : K ∈ idealOrbit H J) :
    idealOrbit H K = idealOrbit H J := by
  have hy := idealOrbit_subset_Y hJ hK
  obtain ⟨e⟩ := (idealOrbit_iff_quotientEquiv hJ hy).mp hK
  ext L
  constructor
  · intro hl
    have hy' := idealOrbit_subset_Y hy hl
    obtain ⟨f⟩ := (idealOrbit_iff_quotientEquiv hy hy').mp hl
    exact (idealOrbit_iff_quotientEquiv hJ hy').mpr ⟨e.trans f⟩
  · intro hl
    have hy' := idealOrbit_subset_Y hJ hl
    obtain ⟨f⟩ := (idealOrbit_iff_quotientEquiv hJ hy').mp hl
    exact (idealOrbit_iff_quotientEquiv hy hy').mpr ⟨e.symm.trans f⟩

theorem idealOrbit_subset_stratum {j : ℕ} (hJ : J ∈ Ystratum H j) :
    idealOrbit H J ⊆ Ystratum H j := fun _ hK ↦
  ⟨idealOrbit_subset_Y hJ.1 hK, by rw [idealOrbit_eq hJ.1 hK, hJ.2]⟩

theorem HasHilbert.finrank {A : LocalModel} (ha : HasHilbert A H) :
    finrank ℂ A.carrier = radicalDim H + 1 := by
  have ht : powerSpace A 0 = ⊤ := by simp [powerSpace, Ideal.one_eq_top]
  have he := ha.power_rank 0
  rw [ht, finrank_top, drop_sum_eq, coeff_zero ha.1, add_comm] at he
  simpa [radicalDim] using he

theorem exists_chart {S : Set (Ideal (Trunc H))} (h : J ∈ S) (hy : J ∈ Y H) :
    ∃ u, (chart H S u).Nonempty := by
  obtain ⟨A, ha, e, _⟩ := exists_model_of_mem_Y hy
  have hd : finrank ℂ A.carrier = finrank ℂ (Vec (radicalDim H + 1)) := by
    simp [ha.finrank, Vec]
  let g := e.toLinearEquiv.trans (LinearEquiv.ofFinrankEq A.carrier _ hd)
  let q := g.toLinearMap.comp (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  have hs : Function.Surjective q := g.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ J)
  choose u hu using fun i ↦ hs (basisVector i)
  refine ⟨u, fun p ↦ q (wordValue H p.1) p.2, J, h, q, hu, fun a ↦ ?_, fun _ _ ↦ rfl⟩
  change g (Ideal.Quotient.mk J a) = 0 ↔ a ∈ J
  rw [← map_zero g, g.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem idealDim_mono {S T : Set (Ideal (Trunc H))} (h : S ⊆ T) :
    idealDim H S ≤ idealDim H T := by
  apply iSup_mono
  intro u
  apply affineDim_mono
  rintro z ⟨J, hj, hz⟩
  exact ⟨J, h hj, hz⟩

theorem idealDim_eq_nat {S : Set (Ideal (Trunc H))} (hs : S.Nonempty) (hy : S ⊆ Y H) :
    ∃ n, idealDim H S = natDim n := by
  obtain ⟨n, hn⟩ := exists_affine_bound (ChartIndex H)
  obtain ⟨J, hj⟩ := hs
  obtain ⟨u, z, hz⟩ := exists_chart hj (hy hj)
  refine dim_eq_nat_of_bounds ?_ (iSup_le (fun u ↦ hn (chart H S u)))
  rw [← affineDim_singleton z]
  exact (affineDim_mono (Set.singleton_subset_iff.mpr hz)).trans
    (le_iSup (fun v ↦ affineDim (chart H S v)) u)

theorem presentationAtLeast_zero_iff (H : HF) : PresentationAtLeast H 0 ↔ Realizable H := by
  rw [realizable_iff_nonempty_X, nonempty_X_iff_nonempty_Y]
  constructor
  · rintro ⟨j, ⟨J, hj⟩, _⟩
    exact ⟨J, hj.1⟩
  · rintro ⟨J, hj⟩
    obtain ⟨j, hd⟩ := idealDim_eq_nat ⟨J, idealOrbit_refl H J⟩ (idealOrbit_subset_Y hj)
    have h : J ∈ Ystratum H j := ⟨hj, hd⟩
    exact ⟨j, ⟨J, h⟩, hd.ge.trans (idealDim_mono (idealOrbit_subset_stratum h))⟩

theorem irreducibleAffine_singleton {ι : Type} (x : ι → ℂ) : IrreducibleAffine {x} := by
  refine ⟨Set.singleton_nonempty _, ?_, inferInstance⟩
  ext y
  rw [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · exact fun hy _ hp ↦ MvPolynomial.mem_vanishingIdeal_iff.mp hp y hy
  · intro hy
    apply Set.mem_singleton_iff.mpr
    funext i
    have he := hy (MvPolynomial.X i - MvPolynomial.C (x i))
      (by simp [MvPolynomial.mem_vanishingIdeal_iff])
    simpa [sub_eq_zero] using he

theorem familyAtLeast_zero_iff (H : HF) : FamilyAtLeast H 0 ↔ Realizable H := by
  rw [realizable_iff_nonempty_X]
  constructor
  · rintro ⟨_, _, f, ⟨⟨⟨x, hx⟩, _⟩, h, _⟩, _⟩
    exact ⟨f x, h _ hx⟩
  · rintro ⟨β, hβ⟩
    refine ⟨0, {0}, fun _ ↦ β, ⟨irreducibleAffine_singleton _, fun _ _ ↦ hβ,
      fun c ↦ ⟨MvPolynomial.C (lawCoordinates β c), ?_⟩, ?_⟩, (affineDim_singleton _).ge⟩
    · intro x _
      exact (MvPolynomial.eval_C _).symm
    · exact fun _ _ ↦ (Set.finite_singleton _).subset fun _ hx ↦ hx.1

end HilbertModality
