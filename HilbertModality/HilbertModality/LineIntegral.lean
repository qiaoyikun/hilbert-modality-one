import HilbertModality.OpenCoordinates

/-! Over a fixed degree stratum the last coordinate is integral after adjoining
the inverse of the leading coefficient. The base need not be constructible. -/

noncomputable section
namespace HilbertModality.Line
variable {Ω ι κ : Type}

private theorem krull_adjoin {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (hi : Function.Injective (algebraMap R A)) {a : A} (ha : IsIntegral R a) :
    ringKrullDim (Algebra.adjoin R {a}) = ringKrullDim R := by
  have h : Algebra.IsIntegral R (Algebra.adjoin R {a}) := by
    apply Algebra.IsIntegral.adjoin
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact ha
  exact krull_eq_of_integral_injective (R := R) (S := Algebra.adjoin R {a})
    (fun _ _ he ↦ hi (congrArg Subtype.val he))

private theorem dim_integral [Finite ι] [Finite κ]
    {x : Ω → ι → ℂ} {z : Ω → κ → ℂ} {y : Ω → ℂ}
    (h : IsIntegral (funcs x) y)
    (hz : ∀ i, (fun t ↦ z t i) ∈ (Algebra.adjoin (funcs x) {y}).restrictScalars ℂ) :
    affineDim (Set.range z) ≤ affineDim (Set.range x) := by
  let A := funcs x
  let B := Algebra.adjoin A {y}
  let e := fun t ↦ Sum.elim (x t) (fun _ : Unit ↦ y t)
  have hle : A ≤ funcs e := funcs_le fun i ↦ mem_funcs_coord e (Sum.inl i)
  have he : funcs e = B.restrictScalars ℂ := by
    apply le_antisymm
    · apply funcs_le
      rintro (i | _)
      · exact B.algebraMap_mem ⟨_, mem_funcs_coord x i⟩
      · exact Algebra.subset_adjoin (R := A) (s := {y}) (Set.mem_singleton y)
    · intro a ha
      change a ∈ Algebra.adjoin A {y} at ha
      induction ha using Algebra.adjoin_induction with
      | mem t ht =>
        obtain rfl := Set.mem_singleton_iff.mp ht
        exact mem_funcs_coord e (Sum.inr ())
      | algebraMap c => exact hle c.property
      | add _ _ _ _ h₁ h₂ => exact (funcs e).add_mem h₁ h₂
      | mul _ _ _ _ h₁ h₂ => exact (funcs e).mul_mem h₁ h₂
  have hz' : funcs z ≤ funcs e := by rw [he]; exact funcs_le hz
  refine (dim_mono_funcs hz').trans_eq ?_
  rw [affineDim_funcs, affineDim_funcs, he]
  have hA : Function.Injective (algebraMap A (Ω → ℂ)) := by
    rw [Subalgebra.algebraMap_eq, Algebra.id.map_eq_id, RingHom.id_comp]
    exact fun _ _ he ↦ Subtype.ext he
  exact krull_adjoin hA h

open Polynomial

private theorem isIntegral_of_coeffs {A : Subalgebra ℂ (Ω → ℂ)}
    {y : Ω → ℂ} (n : ℕ) (a : ℕ → A)
    (he : ∀ t, (y t) ^ n + ∑ i ∈ Finset.range n, (a i).val t * (y t)^i = 0) :
    IsIntegral A y := by
  let P : Polynomial A := ∑ i ∈ Finset.range n, C (a i) * Polynomial.X ^ i
  have hd : P.degree < n := by
    apply lt_of_le_of_lt (degree_sum_le _ _)
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    intro i hi
    exact (degree_C_mul_X_pow_le i _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  refine ⟨Polynomial.X ^ n + P, monic_X_pow_add hd, ?_⟩
  change Polynomial.aeval y (Polynomial.X ^ n + P) = 0
  simp only [P, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  funext t
  simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply]
  exact he t

theorem dim_root [Finite ι] {x : Ω → ι → ℂ} {y : Ω → ℂ}
    (p : Polynomial (MvPolynomial ι ℂ)) (n : ℕ)
    (h0 : ∀ t, p.map (MvPolynomial.eval (x t)) ≠ 0)
    (hn : ∀ t, (p.map (MvPolynomial.eval (x t))).natDegree = n)
    (hr : ∀ t, Polynomial.eval (y t) (p.map (MvPolynomial.eval (x t))) = 0) :
    affineDim (Set.range (fun t ↦ Sum.elim (x t) (fun _ : Unit ↦ y t))) ≤
      affineDim (Set.range x) := by
  let c (i : ℕ) (t : Ω) := MvPolynomial.eval (x t) (p.coeff i)
  have hc (i : ℕ) : c i ∈ funcs x := mem_funcs.mpr ⟨p.coeff i, fun _ ↦ rfl⟩
  have hne (t) : c n t ≠ 0 := by
    have h := Polynomial.leadingCoeff_ne_zero.mpr (h0 t)
    rwa [Polynomial.leadingCoeff, hn t, Polynomial.coeff_map] at h
  let A := funcs (invertCoord x (c n))
  have hcinv : (fun t ↦ (c n t)⁻¹) ∈ A := mem_funcs_coord (invertCoord x (c n)) (Sum.inr ())
  let a : ℕ → A := fun i ↦ ⟨_, A.mul_mem hcinv (funcs_subset_inv x (c n) (hc i))⟩
  have hy : IsIntegral A y := by
    apply isIntegral_of_coeffs n a
    intro t
    have he := hr t
    rw [Polynomial.eval_eq_sum_range, hn t, Finset.sum_range_succ, add_comm] at he
    simp only [Polynomial.coeff_map] at he
    change c n t * y t ^ n + ∑ i ∈ Finset.range n, c i t * y t ^ i = 0 at he
    have hmul := congrArg (fun z ↦ (c n t)⁻¹ * z) he
    simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ (hne t), one_mul, Finset.mul_sum,
      mul_zero] at hmul
    exact hmul
  refine le_trans (dim_integral hy ?_) (affineDim_invertCoord (hc n) hne).le
  rintro (i | _)
  · exact (Algebra.adjoin A {y}).algebraMap_mem ⟨_,
      funcs_subset_inv x (c n) (mem_funcs_coord x i)⟩
  · exact Algebra.subset_adjoin (R := A) (s := {y}) (Set.mem_singleton y)

end HilbertModality.Line
