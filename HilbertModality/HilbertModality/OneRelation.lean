import HilbertModality.OneOutput
import HilbertModality.Full
import HilbertModality.ShadowBound
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Multiset

/-!
A single quadratic relation in a cubic truncation is determined, up to
linear coordinate change, by a finite diagonal pattern.
-/

noncomputable section
namespace HilbertModality
open MvPolynomial
variable {n : ℕ} {H : HF}

-- Shared with the splitting lemma for higher jets.
namespace Hypersurface

/-- A polynomial homogeneous of degree two evaluates as a quadratic form. -/
theorem quadratic {p : Poly n} (hp : p ∈ homogeneousSubmodule (Fin n) ℂ 2) :
    ∃ Q : QuadraticForm ℂ (Vec n), ∀ x, MvPolynomial.eval x p = Q x := by
  have hh := (mem_homogeneousSubmodule 2 p).mp hp
  rw [p.as_sum]
  apply Finset.sum_induction _ (fun q : Poly n ↦
    ∃ Q : QuadraticForm ℂ (Vec n), ∀ x, MvPolynomial.eval x q = Q x)
  · rintro p q ⟨P, hp⟩ ⟨Q, hq⟩
    refine ⟨P + Q, fun x ↦ ?_⟩
    rw [map_add, hp, hq]
    rfl
  · exact ⟨0, fun _ ↦ map_zero _⟩
  · intro d hd
    have hc : d.toMultiset.card = 2 := by
      rw [Finsupp.card_toMultiset]
      change d.degree = 2
      rw [Finsupp.degree_eq_weight_one]
      exact hh (mem_support_iff.mp hd)
    obtain ⟨i, j, h⟩ := Multiset.card_eq_two.mp hc
    have he : d = Finsupp.single i 1 + Finsupp.single j 1 := by
      ext k
      rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset
        (Finsupp.single i 1 + Finsupp.single j 1), h, Finsupp.toMultiset_add]
      simp [Multiset.singleton_add]
    let Q : QuadraticForm ℂ (Vec n) := QuadraticMap.linMulLin (LinearMap.proj i) (LinearMap.proj j)
    refine ⟨MvPolynomial.coeff d p • Q, fun x ↦ ?_⟩
    have hm : monomial d (MvPolynomial.coeff d p) =
        C (MvPolynomial.coeff d p) * (MvPolynomial.X i * MvPolynomial.X j) := by
      rw [← monomial_zero', ← pow_one (MvPolynomial.X i), ← pow_one (MvPolynomial.X j),
        X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
        zero_add, one_mul, mul_one, ← he]
    rw [hm]
    simp [Q]

def changeVars (g : Vec n ≃ₗ[ℂ] Vec n) : Poly n →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (fun i ↦ ∑ j, C (g (basisVector j) i) * MvPolynomial.X j)

theorem eval_change (g : Vec n ≃ₗ[ℂ] Vec n) (p : Poly n) (x : Vec n) :
    MvPolynomial.eval x (changeVars g p) = MvPolynomial.eval (g x) p := by
  have he : (MvPolynomial.aeval x).comp (changeVars g) = MvPolynomial.aeval (g x) := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.eval x (changeVars g (MvPolynomial.X i)) =
      MvPolynomial.eval (g x) (MvPolynomial.X i)
    have hx : ∑ j, x j • basisVector j = x := by
      ext k
      simp [Finset.sum_apply, basisVector, Pi.single_apply]
    have h : ∑ j, g (basisVector j) i * x j = g x i := by
      conv_rhs => rw [← hx, map_sum]
      simp [Finset.sum_apply, mul_comm]
    simpa [changeVars] using h
  exact DFunLike.congr_fun he p

theorem change_inv (g : Vec n ≃ₗ[ℂ] Vec n) (p : Poly n) :
    changeVars g (changeVars g.symm p) = p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_change, eval_change, LinearEquiv.symm_apply_apply]

end Hypersurface

namespace OneRelation
open Hypersurface

private def q (H : HF) := Ideal.Quotient.mkₐ ℂ (cutoff H)

private theorem change_trunc (g : Vec (embDim H) ≃ₗ[ℂ] Vec (embDim H)) :
    ∃ e : Trunc H ≃ₐ[ℂ] Trunc H, ∀ p, e (q H p) = q H (changeVars g p) := by
  let s := (q H).comp (changeVars g)
  have hv (i : Fin (embDim H)) : s (MvPolynomial.X i) ∈ plusIdeal H := by
    simp only [s, AlgHom.comp_apply, changeVars, aeval_X, map_sum, map_mul]
    apply Ideal.sum_mem
    intro j _
    exact Ideal.mul_mem_left _ _ (truncVar_mem H j)
  obtain ⟨f, _, hf⟩ := exists_trunc_hom (plusIdeal H) (plusIdeal_nilpotent H)
    (fun i ↦ s (MvPolynomial.X i)) hv
  have h : f.comp (q H) = s := MvPolynomial.algHom_ext hf
  have hp (p) : f (q H p) = q H (changeVars g p) := DFunLike.congr_fun h p
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) y
    exact ⟨q H (changeVars g.symm p), by rw [hp, change_inv]; rfl⟩
  have ht := finiteDimensional_trunc H
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mpr hs
  exact ⟨AlgEquiv.ofBijective f ⟨hi, hs⟩, hp⟩

private theorem representative (hd : lastDegree H = 2) {z : Trunc H} (hz : z ∈ plusIdeal H ^ 2) :
    ∃ p : Poly (embDim H), p ∈ homogeneousSubmodule (Fin (embDim H)) ℂ 2 ∧ q H p = z := by
  rw [plusIdeal, ← Ideal.map_pow] at hz
  obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (Ideal.Quotient.mk_surjective (I := cutoff H))).mp hz
  refine ⟨homogeneousComponent 2 p, homogeneousComponent_mem _ _, ?_⟩
  symm
  apply Ideal.Quotient.eq.mpr
  rw [cutoff, hd]
  exact remainder_mem_variable_power hp

private def diagonal (w : Fin n → Bool) : Poly n :=
  ∑ i, C (if w i then 1 else 0) * (MvPolynomial.X i * MvPolynomial.X i)

private theorem normal (hd : lastDegree H = 2) {z : Trunc H} (hz : z ∈ plusIdeal H ^ 2) :
    ∃ (w : Fin (embDim H) → Bool) (e : Trunc H ≃ₐ[ℂ] Trunc H), e z = q H (diagonal w) := by
  obtain ⟨p, hp, rfl⟩ := representative hd hz
  obtain ⟨Q, hQ⟩ := quadratic hp
  obtain ⟨w, g, hg⟩ := OneOutput.diagonalize Q
    (show Module.finrank ℂ (Vec (embDim H)) = embDim H by simp [Vec])
  obtain ⟨e, he⟩ := change_trunc (H := H) g
  refine ⟨w, e, (he p).trans (congrArg (q H) ?_)⟩
  apply MvPolynomial.funext
  intro v
  rw [eval_change, hQ, hg]
  simp only [OneOutput.form, QuadraticMap.weightedSumSquares_apply, diagonal, map_sum,
    map_mul, eval_C, eval_X, smul_eq_mul]

private theorem kernel {A : LocalModel} (h : HasHilbert A H)
    (hr : Module.finrank ℂ (Trunc H) = H.sum + 1)
    (f : Trunc H →ₐ[ℂ] A.carrier) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ plusIdeal H ^ 2) :
    ∃ z ∈ plusIdeal H ^ 2, RingHom.ker f = Ideal.span {z} := by
  have ht := finiteDimensional_trunc H
  let W := LinearMap.ker f.toLinearMap
  have hw : Module.finrank ℂ W = 1 := by
    have h' := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from hf),
      finrank_top, h.finrank_sum, hr] at h'
    exact Nat.add_left_cancel h'
  let e : ℂ ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq ℂ W ((Module.finrank_self ℂ).trans hw.symm)
  let z := (e 1).val
  have hz : z ∈ RingHom.ker f := (e 1).property
  refine ⟨z, hk hz, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))⟩
  intro x hx
  let u : W := ⟨x, hx⟩
  obtain ⟨c, hc⟩ := e.surjective u
  have he : c • z = x := by
    change (c • e 1).val = u.val
    rw [← map_smul, smul_eq_mul, mul_one, hc]
  rw [← he, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private abbrev model (H : HF) (w : Fin (embDim H) → Bool) :=
  Trunc H ⧸ Ideal.span {q H (diagonal w)}

private theorem classify {A : LocalModel} (h : HasHilbert A H) (hd : lastDegree H = 2)
    (hr : Module.finrank ℂ (Trunc H) = H.sum + 1) :
    ∃ w : Fin (embDim H) → Bool, Nonempty (A.carrier ≃ₐ[ℂ] model H w) := by
  obtain ⟨f, hf, hk, _⟩ := h.exists_trunc_projection
  obtain ⟨z, hz, he⟩ := kernel h hr f hf hk
  obtain ⟨w, e, hw⟩ := normal hd hz
  refine ⟨w, ⟨(Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    (Ideal.quotientEquivAlg (RingHom.ker f) (Ideal.span {q H (diagonal w)}) e ?_)⟩⟩
  rw [he, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun a ↦ Ideal.span {a}) hw.symm

theorem finite (hd : lastDegree H = 2) (hr : Module.finrank ℂ (Trunc H) = H.sum + 1) :
    FinitelyManyClasses H := by
  exact FinitelyManyClasses.of_models (model H) fun _ ha ↦ classify ha hd hr

/-- Lift a quadratic relation through the cubic truncation, with its evaluation form. -/
theorem quadratic_lift (hd : lastDegree H = 2) {z : Trunc H}
    (hz : z ∈ plusIdeal H ^ 2) :
    ∃ (p : Poly (embDim H)) (Q : QuadraticForm ℂ (Vec (embDim H))),
      Ideal.Quotient.mkₐ ℂ (cutoff H) p = z ∧ ∀ x, MvPolynomial.eval x p = Q x := by
  obtain ⟨p,hp,he⟩ := representative hd hz
  obtain ⟨Q,hQ⟩ := quadratic hp
  exact ⟨p,Q,he,hQ⟩

/-- Coordinate substitution acts on every relation by the same truncation automorphism. -/
theorem substitute (g : Vec (embDim H) ≃ₗ[ℂ] Vec (embDim H)) :
    ∃ e : Trunc H ≃ₐ[ℂ] Trunc H, ∀ p : Poly (embDim H), ∃ t : Poly (embDim H),
      e (Ideal.Quotient.mkₐ ℂ (cutoff H) p) = Ideal.Quotient.mkₐ ℂ (cutoff H) t ∧
      ∀ x, MvPolynomial.eval x t = MvPolynomial.eval (g x) p := by
  obtain ⟨e,he⟩ := change_trunc (H := H) g
  exact ⟨e,fun p ↦ ⟨changeVars g p,he p,eval_change g p⟩⟩

end OneRelation

theorem oneRelation_finite (n : ℕ) (hn : 1 ≤ n) :
    FinitelyManyClasses [1,n,monomialCount n 2 - 1] := by
  apply OneRelation.finite rfl
  rw [trunc_rank_three _ _ hn, List.sum_cons, List.sum_cons, List.sum_singleton]
  have h : 1 ≤ monomialCount n 2 := by
    rw [monomialCount, ← Nat.multichoose_eq]
    exact hn.trans (Lex.multi_strict 1).le_apply
  omega

theorem oneRelation_modality {n : ℕ} (hn : 2 ≤ n) :
    ModalityExactly [1,n,monomialCount n 2 - 1] 0 := by
  apply (modality_zero_iff _).mpr
  refine ⟨Admissible.realizable ?_, oneRelation_finite n (by omega)⟩
  have hp : 2 ≤ monomialCount n 2 := by
    rw [monomialCount, ← Nat.multichoose_eq]
    exact hn.trans (Lex.multi_strict 1).le_apply
  simp [monomialCount] at hp
  simp [Admissible, admissibleTest, wellFormed, lastDegree, coeff, List.range_succ,
    ShadowBound.one, monomialCount, Nat.multichoose_eq]
  omega

theorem f3_modality {H : HF} (hf : f3 H = true) : ModalityExactly H 0 := by
  obtain ⟨hn, he⟩ := Bool.and_eq_true_iff.mp hf
  let n := embDim H
  have hn' : 3 ≤ n := of_decide_eq_true hn
  rw [show H = [1,n,monomialCount n 2 - 1] from beq_iff_eq.mp he]
  exact oneRelation_modality (by omega)

end HilbertModality
