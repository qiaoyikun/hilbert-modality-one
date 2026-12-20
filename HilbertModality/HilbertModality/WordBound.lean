import HilbertModality.BinaryPair

/-! Dimension and isomorphism tests for quotients given by generators and relations. -/
noncomputable section
namespace HilbertModality
open Module

/-- It suffices to check closure under all variables on the proposed spanning words. -/
theorem word_bound {n : ℕ} {I : Ideal (Poly n)} {d m : ℕ}
    (v : Fin d ⊕ Fin m → Poly n ⧸ I)
    (h1 : 1 ∈ Submodule.span ℂ (Set.range v))
    (hm : ∀ j i, v j * Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i) ∈
      Submodule.span ℂ (Set.range v)) :
    FiniteDimensional ℂ (Poly n ⧸ I) ∧ finrank ℂ (Poly n ⧸ I) ≤ d + m := by
  let S := Submodule.span ℂ (Set.range v)
  let Q := Ideal.Quotient.mkₐ ℂ I
  have span : S = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I z
    change Q p ∈ S
    induction p using MvPolynomial.induction_on with
    | C c =>
      change Q (algebraMap ℂ (Poly n) c) ∈ S
      rw [Q.commutes]
      simpa only [Algebra.smul_def, mul_one] using S.smul_mem c h1
    | add _ _ h h' => rw [map_add]; exact S.add_mem h h'
    | mul_X p i h =>
      rw [map_mul]
      have hs : S ≤ S.comap (LinearMap.mulRight ℂ (Q (MvPolynomial.X i))) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact hm j i
      exact hs h
  exact ⟨⟨Submodule.fg_def.mpr ⟨_, Set.finite_range v, span⟩⟩,
    by simpa using finrank_le_of_span_eq_top (v := v) (R := ℂ) span⟩

/-- A surjection is bijective if the source has dimension at most the target dimension. -/
theorem equiv_of_bound {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    [FiniteDimensional ℂ S] {n : ℕ}
    (f : R →ₐ[ℂ] S) (hs : Function.Surjective f.toLinearMap)
    (hd : FiniteDimensional ℂ R ∧ finrank ℂ R ≤ n)
    (hr : finrank ℂ S = n) : Nonempty (R ≃ₐ[ℂ] S) := by
  obtain ⟨hfin,hb⟩ := hd
  have heq : finrank ℂ R = finrank ℂ S := by
    apply le_antisymm (hb.trans_eq hr.symm)
    have hle := f.toLinearMap.finrank_range_le
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hle
    exact hle
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hs, hs⟩⟩

end HilbertModality
