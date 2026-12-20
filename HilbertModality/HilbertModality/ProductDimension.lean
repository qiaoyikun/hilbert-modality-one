import HilbertModality.KrullAffine
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Dimension after adjoining free coordinates

The coordinate ring of a cylinder is a polynomial ring in the extra
coordinates over the original coordinate ring. We compute its dimension
by extending a Noether normalization coefficientwise.
-/

noncomputable section
namespace HilbertModality

open MvPolynomial

variable {ι κ R S : Type} [CommRing R] [CommRing S]

private theorem integral_map (f : R →+* S) (hf : f.IsIntegral) :
    (MvPolynomial.map (σ := κ) f).IsIntegral := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    letI := f.toAlgebra
    letI := (MvPolynomial.map (σ := κ) f).toAlgebra
    exact IsIntegral.map_of_comp_eq (R := R) (S := S) (T := MvPolynomial κ R)
      (U := MvPolynomial κ S) C C (MvPolynomial.map_comp_C f)
      (show IsIntegral R a from hf a)
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    apply RingHom.IsIntegralElem.mul _ hp
    exact (MvPolynomial.map_X f i) ▸ (MvPolynomial.map f).isIntegralElem_map

private theorem krull_integral (f : R →+* S) (hi : Function.Injective f) (hf : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  letI := f.toAlgebra
  have hint : Algebra.IsIntegral R S := ⟨hf⟩
  exact krull_eq_of_integral_injective (R := R) (S := S) hi

theorem krull_polynomial_extension (κ R : Type) [Fintype κ] [CommRing R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] :
    ringKrullDim (MvPolynomial κ R) = ringKrullDim R + natDim (Fintype.card κ) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have hs : Subsingleton (MvPolynomial κ R) :=
      ⟨fun p q ↦ MvPolynomial.ext p q (fun _ ↦ Subsingleton.elim _ _)⟩
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add]
  | inr h =>
    obtain ⟨n, g, hi, hg⟩ := exists_integral_inj_algHom_of_fg ℂ R
    let f := g.toRingHom
    have hf : Function.Injective f := hi
    rw [krull_integral f hf hg,
      krull_integral (MvPolynomial.map (σ := κ) f) (MvPolynomial.map_injective f hf)
        (integral_map f hg), krull_polynomial]
    rw [← ringKrullDim_eq_of_ringEquiv (MvPolynomial.sumRingEquiv ℂ κ (Fin n)),
      ringKrullDim_eq_of_ringEquiv
        (MvPolynomial.renameEquiv ℂ (Fintype.equivFin (κ ⊕ Fin n))).toRingEquiv,
      krull_polynomial, Fintype.card_sum, Fintype.card_fin, Nat.add_comm]
    simp only [natDim, ENat.coe_add, WithBot.coe_add]

private def splitVariables (ι κ : Type) :
    MvPolynomial (ι ⊕ κ) ℂ ≃ₐ[ℂ] MvPolynomial κ (MvPolynomial ι ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.sumComm ι κ)).trans (MvPolynomial.sumAlgEquiv ℂ κ ι)

private theorem split_eval (x : ι → ℂ) (y : κ → ℂ) (p : MvPolynomial (ι ⊕ κ) ℂ) :
    eval y (MvPolynomial.map (eval x) (splitVariables ι κ p)) = eval (Sum.elim x y) p := by
  have he : (eval y).comp ((MvPolynomial.map (eval x)).comp
      (splitVariables ι κ).toRingEquiv.toRingHom) = eval (Sum.elim x y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [splitVariables]
    · rintro (i | j) <;> simp [splitVariables]
  exact DFunLike.congr_fun he p

private theorem split_vanishing (A : Set (ι → ℂ)) (p : MvPolynomial (ι ⊕ κ) ℂ) :
    p ∈ vanishingIdeal {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ A} ↔
      MvPolynomial.map (Ideal.Quotient.mk (vanishingIdeal A)) (splitVariables ι κ p) = 0 := by
  rw [mem_vanishingIdeal_iff, MvPolynomial.ext_iff]
  simp only [Set.mem_setOf_eq, MvPolynomial.coeff_map, MvPolynomial.coeff_zero,
    Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]
  constructor
  · intro h d x hx
    have hz : MvPolynomial.map (eval x) (splitVariables ι κ p) = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [split_eval, map_zero]
      exact h _ hx
    rw [← MvPolynomial.coeff_map, hz, MvPolynomial.coeff_zero]
  · intro h z hz
    have he : MvPolynomial.map (eval (z ∘ Sum.inl)) (splitVariables ι κ p) = 0 := by
      apply MvPolynomial.ext
      intro d
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
      exact h d _ hz
    have hη : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
    rw [← hη, ← split_eval, he, map_zero]

/-- The dimension formula applies to every subset, with the empty set
assigned dimension minus infinity. -/
theorem affineDim_product {ι κ : Type} [Fintype ι] [Fintype κ] (S : Set (ι → ℂ)) :
    affineDim {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S} = affineDim S + natDim (Fintype.card κ) := by
  let q := Ideal.Quotient.mk (vanishingIdeal S)
  let f := (MvPolynomial.map q).comp (splitVariables ι κ).toRingEquiv.toRingHom
  have hs : Function.Surjective f :=
    (MvPolynomial.map_surjective q Ideal.Quotient.mk_surjective).comp
      (splitVariables ι κ).surjective
  have hk : vanishingIdeal {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S} = RingHom.ker f :=
    Ideal.ext (split_vanishing S)
  unfold affineDim
  rw [hk, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs)]
  exact krull_polynomial_extension _ _

end HilbertModality
