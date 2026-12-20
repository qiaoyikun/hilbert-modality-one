import HilbertModality.Truncation
import HilbertModality.Realization

/-!
# Standard graded quotients as local algebras

For a homogeneous ideal the image of the degree-`i` forms is a complement
to the next power inside the `i`-th power of the augmentation ideal. The
degree counts therefore compute the ordinary local Hilbert function.
-/

noncomputable section
namespace HilbertModality

open MvPolynomial Module

variable {n : ℕ}

/-- Degree pieces are finite even before the quotient is known to be finite. -/
theorem finiteDimensional_forms (n i : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule (Fin n) ℂ i) := by
  let s := {d : Fin n →₀ ℕ | d.degree ≤ i}
  let f : (Fin n →₀ ℕ) → Poly n := fun d ↦ monomial d 1
  have hs : s.Finite := Finsupp.finite_of_degree_le i
  have hf := FiniteDimensional.span_of_finite ℂ (hs.image f)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (f '' s))
  intro p hp
  have he : homogeneousComponent i p = p := (homogeneousComponent_of_mem hp).trans (if_pos rfl)
  rw [← he, homogeneousComponent_apply]
  apply Submodule.sum_mem
  intro d hd
  have hx : d ∈ s := (Finset.mem_filter.mp hd).2.le
  have hm : f d ∈ Submodule.span ℂ (f '' s) :=
    Submodule.subset_span ⟨d, hx, rfl⟩
  simpa only [f, smul_monomial, smul_eq_mul, mul_one] using
    (Submodule.span ℂ (f '' s)).smul_mem (MvPolynomial.coeff d p) hm

private theorem monomial_mem_variable_power (d : Fin n →₀ ℕ) (c : ℂ) :
    monomial d c ∈ variableIdeal n ^ d.degree := by
  induction d using Finsupp.induction₂ with
  | zero => simp [Ideal.one_eq_top]
  | add_single i r d _ _ ih =>
    rw [Finsupp.degree_add, Finsupp.degree_single, pow_add, monomial_add_single]
    have hx : MvPolynomial.X i ∈ variableIdeal n := Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mul_mem_mul ih (Ideal.pow_mem_pow hx _)

theorem homogeneous_mem_variable_power {p : Poly n} {i : ℕ}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℂ i) : p ∈ variableIdeal n ^ i := by
  have he : homogeneousComponent i p = p := (homogeneousComponent_of_mem hp).trans (if_pos rfl)
  rw [← he, homogeneousComponent_apply]
  apply Ideal.sum_mem
  intro d hd
  rw [← (Finset.mem_filter.mp hd).2]
  exact monomial_mem_variable_power d _

private theorem coeff_zero_of_mem_variable_power {i : ℕ} {p : Poly n}
    (hp : p ∈ variableIdeal n ^ i) (d : Fin n →₀ ℕ) (hd : d.degree < i) :
    MvPolynomial.coeff d p = 0 := by
  induction i generalizing p d with
  | zero => omega
  | succ i ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro a ha
      have hs := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
      rw [Finsupp.degree_add] at hs
      by_cases h : a.1.degree < i
      · rw [ih hx _ h, zero_mul]
      · have hzero : a.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
        have hy' := variableIdeal_le_ker n hy
        rw [RingHom.mem_ker, constantCoeff_eq] at hy'
        rw [hzero, hy', mul_zero]
    · intro x y hx hy
      rw [coeff_add, hx, hy, add_zero]

theorem component_zero_of_mem_variable_power {p : Poly n} {i j : ℕ}
    (hp : p ∈ variableIdeal n ^ i) (hj : j < i) : homogeneousComponent j p = 0 := by
  apply homogeneousComponent_eq_zero'
  intro d hd he
  exact mem_support_iff.mp hd (coeff_zero_of_mem_variable_power hp d (he ▸ hj))

theorem remainder_mem_variable_power {p : Poly n} {i : ℕ}
    (hp : p ∈ variableIdeal n ^ i) :
    p - homogeneousComponent i p ∈ variableIdeal n ^ (i + 1) := by
  let q := p - homogeneousComponent i p
  change q ∈ variableIdeal n ^ (i + 1)
  rw [← sum_homogeneousComponent q]
  apply Ideal.sum_mem
  intro j _
  by_cases h : i + 1 ≤ j
  · exact Ideal.pow_le_pow_right h (homogeneous_mem_variable_power (homogeneousComponent_mem j q))
  · unfold q
    rw [map_sub, homogeneousComponent_of_mem (homogeneousComponent_mem i p)]
    by_cases he : j = i
    · rw [if_pos he, he, sub_self]
      exact Ideal.zero_mem _
    · rw [if_neg he, component_zero_of_mem_variable_power hp (by omega), sub_zero]
      exact Ideal.zero_mem _

private def degreeImage (I : Ideal (Poly n)) (i : ℕ) : Submodule ℂ (Poly n ⧸ I) :=
  (homogeneousSubmodule (Fin n) ℂ i).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

private def augmentation (I : Ideal (Poly n)) : Ideal (Poly n ⧸ I) :=
  Ideal.map (Ideal.Quotient.mk I) (variableIdeal n)

private def augPower (I : Ideal (Poly n)) (i : ℕ) : Submodule ℂ (Poly n ⧸ I) :=
  Submodule.restrictScalars ℂ (augmentation I ^ i)

private theorem mem_augPower (I : Ideal (Poly n)) (i : ℕ) (x : Poly n ⧸ I) :
    x ∈ augPower I i ↔ ∃ p ∈ variableIdeal n ^ i, Ideal.Quotient.mk I p = x := by
  change x ∈ augmentation I ^ i ↔ _
  rw [augmentation, ← Ideal.map_pow]
  exact Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective

private theorem degreeImage_sup_next (I : Ideal (Poly n)) (i : ℕ) :
    degreeImage I i ⊔ augPower I (i + 1) = augPower I i := by
  apply le_antisymm
  · apply sup_le
    · rintro x ⟨p, hp, rfl⟩
      exact (mem_augPower I i _).mpr ⟨p, homogeneous_mem_variable_power hp, rfl⟩
    · exact fun _ hx ↦ Ideal.pow_le_pow_right (I := augmentation I) (Nat.le_succ i) hx
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := (mem_augPower I i x).mp hx
    let q := homogeneousComponent i p
    refine Submodule.mem_sup.mpr ⟨Ideal.Quotient.mk I q,
      ⟨q, homogeneousComponent_mem i p, rfl⟩, Ideal.Quotient.mk I (p - q),
      (mem_augPower I _ _).mpr ⟨_, remainder_mem_variable_power hp, rfl⟩, ?_⟩
    rw [map_sub, add_sub_cancel]

variable {H : HF} {I : Ideal (Poly (embDim H))}

private theorem degreeImage_disjoint (h : GradedRealization H I) (i : ℕ) :
    Disjoint (degreeImage I i) (augPower I (i + 1)) := by
  refine Submodule.disjoint_def.mpr ?_
  rintro _ ⟨p, hp, rfl⟩ hx
  obtain ⟨q, hq, he⟩ := (mem_augPower I _ _).mp hx
  have hd : p - q ∈ I := Ideal.Quotient.eq.mp he.symm
  have hi := h.1 _ hd i
  rw [map_sub, homogeneousComponent_of_mem hp, if_pos rfl,
    component_zero_of_mem_variable_power hq (Nat.lt_succ_self i), sub_zero] at hi
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hi

theorem GradedRealization.cutoff_le (h : GradedRealization H I) : cutoff H ≤ I := by
  intro p hp
  rw [← sum_homogeneousComponent p]
  apply Ideal.sum_mem
  intro i _
  by_cases hi : i < lastDegree H + 1
  · rw [component_zero_of_mem_variable_power hp hi]
    exact I.zero_mem
  · have hl : H.length ≤ i := by unfold lastDegree at hi; omega
    have hc : HilbertModality.coeff H i = 0 := by
      simp [HilbertModality.coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
    have hf := finiteDimensional_forms (embDim H) i
    have hd : FiniteDimensional ℂ (degreeImage I i) := Module.Finite.map _ _
    have hz : degreeImage I i = ⊥ := Submodule.finrank_eq_zero.mp ((h.2 i).trans hc)
    have hm : Ideal.Quotient.mk I (homogeneousComponent i p) ∈ degreeImage I i :=
      ⟨_, homogeneousComponent_mem i p, rfl⟩
    rw [hz, Submodule.mem_bot] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hm

private theorem augmentation_nilpotent (h : GradedRealization H I) :
    augmentation I ^ (lastDegree H + 1) = ⊥ := by
  rw [augmentation, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.cutoff_le hp)

private theorem graded_nontrivial (h : GradedRealization H I) (hw : wellFormed H = true) :
    Nontrivial (Poly (embDim H) ⧸ I) := by
  by_contra hs
  have := not_nontrivial_iff_subsingleton.mp hs
  have hc : finrank ℂ (degreeImage I 0) = 1 := (h.2 0).trans (coeff_zero hw)
  rw [finrank_zero_of_subsingleton] at hc
  exact Nat.zero_ne_one hc

private theorem graded_sub_scalar (I : Ideal (Poly n)) (x : Poly n ⧸ I) :
    ∃ c : ℂ, x - algebraMap ℂ _ c ∈ augmentation I :=
  Augmentation.map (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective _ _)
    sub_scalar_mem_variableIdeal x

private theorem graded_finite (h : GradedRealization H I) :
    FiniteDimensional ℂ (Poly (embDim H) ⧸ I) :=
  Augmentation.finite (augmentation_nilpotent h) (graded_sub_scalar I)

open IsLocalRing

/-- The standard graded quotient itself, with its augmentation ideal as
maximal ideal, realizes the prescribed local Hilbert function. -/
theorem GradedRealization.local_model (h : GradedRealization H I) (hw : wellFormed H = true) :
    ∃ A : LocalModel, HasHilbert A H ∧ Nonempty ((Poly (embDim H) ⧸ I) ≃ₐ[ℂ] A.carrier) := by
  let T := Poly (embDim H) ⧸ I
  have ht := graded_nontrivial h hw
  have hf := graded_finite h
  obtain ⟨loc, hm, hr⟩ := Augmentation.local_of_pow
    (augmentation_nilpotent h) (graded_sub_scalar I)
  let A : LocalModel :=
    { carrier := T
      artinian := IsArtinianRing.of_finite ℂ T
      residue := hr }
  have hpow (i : ℕ) : powerSpace A i = augPower I i := by
    change Submodule.restrictScalars ℂ (maximalIdeal T ^ i) = _
    rw [hm]
    rfl
  have hlayer (i : ℕ) : layerRank A i = HilbertModality.coeff H i := by
    have he := layerRank_add A i
    rw [hpow, hpow] at he
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (degreeImage I i) (augPower I (i + 1))
    rw [degreeImage_sup_next, (degreeImage_disjoint h i).eq_bot, finrank_bot, add_zero] at hd
    exact (Nat.add_right_cancel (he.trans hd)).trans (h.2 i)
  refine ⟨A, ⟨hw, ?_, ?_, hlayer⟩, ⟨AlgEquiv.refl⟩⟩
  · intro he
    have hrk := layerRank_add A (lastDegree H)
    rw [(powerSpace_bot_iff A _).mpr he, hlayer, finrank_bot] at hrk
    have := coeff_last_pos hw
    omega
  · change maximalIdeal T ^ (lastDegree H + 1) = ⊥
    rw [hm]
    exact augmentation_nilpotent h

theorem HasGradedQuotient.realizable (h : HasGradedQuotient H) (hw : wellFormed H = true) :
    Realizable H := by
  obtain ⟨I, hi⟩ := h
  obtain ⟨A, ha, _⟩ := hi.local_model hw
  exact ⟨A, ha⟩

theorem HasLexQuotient.graded (h : HasLexQuotient H) : HasGradedQuotient H := by
  obtain ⟨I, hi, _⟩ := h
  exact ⟨I, hi⟩

end HilbertModality
