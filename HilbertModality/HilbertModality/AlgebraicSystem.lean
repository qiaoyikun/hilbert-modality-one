import HilbertModality.Constructible
import HilbertModality.LawCoordinates

/-! Algebraic systems of equations, including rank conditions on polynomially
parametrized families of vectors. The indexing set of vectors may be infinite. -/

noncomputable section
namespace HilbertModality
open MvPolynomial Module

variable {α ι : Type} {d n : ℕ}

theorem algebraic_forall {P : (ι → ℂ) → α → Prop}
    (h : ∀ i, AlgebraicSet {z | P z i}) : AlgebraicSet {z | ∀ i, P z i} := by
  refine le_antisymm (zeroLocus_vanishingIdeal_le _) ?_
  intro z hz i
  apply (show zeroLocus (vanishingIdeal {z | P z i}) ≤ {z | P z i} from (h i).ge)
  have hs : {z | ∀ j, P z j} ⊆ {z | P z i} := fun _ hp ↦ hp i
  exact zeroLocus_anti_mono (vanishingIdeal_anti_mono hs) hz

theorem algebraic_equation {f g : (ι → ℂ) → ℂ} (hf : PolyOn id f) (hg : PolyOn id g) :
    AlgebraicSet {z | f z = g z} := by
  obtain ⟨p,hp⟩ := hf.sub hg
  change ∀ z, f z - g z = eval z p at hp
  refine le_antisymm (zeroLocus_vanishingIdeal_le _) ?_
  intro z hz
  apply sub_eq_zero.mp
  rw [hp]
  exact mem_zeroLocus_iff.mp hz _ (mem_vanishingIdeal_iff.mpr
    (fun y hy ↦ by rw [← hp]; exact sub_eq_zero.mpr hy))

theorem algebraic_vec_eq {f g : (ι → ℂ) → Vec d}
    (hf : ∀ i, PolyOn id (fun z ↦ f z i)) (hg : ∀ i, PolyOn id (fun z ↦ g z i)) :
    AlgebraicSet {z | f z = g z} := by
  simp_rw [funext_iff]
  exact algebraic_forall (fun i ↦ algebraic_equation (hf i) (hg i))

namespace LawSpace

private theorem linear_dual {u : Fin n → Vec d} (hu : LinearIndependent ℂ u) :
    ∃ f : Vec d →ₗ[ℂ] Vec n, ∀ i, f (u i) = basisVector i := by
  let g := Fintype.linearCombination ℂ u
  have hi : Function.Injective g :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hu
  obtain ⟨f,hf⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨f, fun i ↦ ?_⟩
  have hg : g (basisVector i) = u i := by
    rw [show g = Fintype.linearCombination ℂ u by rfl, basisVector,
      Fintype.linearCombination_apply_single, one_smul]
  exact (congrArg f hg.symm).trans (DFunLike.congr_fun hf _)

private theorem rank_lt_iff (u : α → Vec d) (n : ℕ) :
    finrank ℂ (Submodule.span ℂ (Set.range u)) < n ↔
    ∀ (a : Fin n → α) (f : Vec d →ₗ[ℂ] Vec n),
      (Matrix.of fun i j ↦ f (u (a j)) i).det = 0 := by
  classical
  constructor
  · intro h a f
    by_contra hd
    have hi : LinearIndependent ℂ (u ∘ a) :=
      LinearIndependent.of_comp f (Matrix.linearIndependent_cols_of_det_ne_zero hd)
    have he := Submodule.finrank_mono
      (Submodule.span_mono (R := ℂ) (show Set.range (u ∘ a) ⊆ Set.range u from
        Set.range_comp_subset_range _ _))
    rw [finrank_span_eq_card hi, Fintype.card_fin] at he
    exact (not_le.mpr h) he
  · intro h
    by_contra! hle
    obtain ⟨κ,v,_,hs,hi⟩ := exists_linearIndependent' ℂ u
    haveI : Finite κ := hi.finite
    letI := Fintype.ofFinite κ
    have hv : n ≤ Fintype.card κ := by
      rw [← finrank_span_eq_card hi, hs]
      exact hle
    let e : Fin n → κ := fun i ↦ (Fintype.equivFin κ).symm (i.castLE hv)
    have he : Function.Injective e := by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun k : Fin (Fintype.card κ) ↦ k.val)
        ((Fintype.equivFin κ).symm.injective hij)
    obtain ⟨f,hf⟩ := linear_dual (hi.comp e he)
    have hm : (Matrix.of fun i j ↦ f (u ((v ∘ e) j)) i) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      change f (((u ∘ v) ∘ e) j) i = _
      rw [hf]
      simp [basisVector, Pi.single_apply, Matrix.one_apply]
    have hz := h (v ∘ e) f
    rw [hm, Matrix.det_one] at hz
    exact one_ne_zero hz

theorem algebraic_rank_lt {u : (ι → ℂ) → α → Vec d}
    (hu : ∀ i j, PolyOn id (fun z ↦ u z i j)) (n : ℕ) :
    AlgebraicSet {z | finrank ℂ (Submodule.span ℂ (Set.range (u z))) < n} := by
  simp_rw [rank_lt_iff]
  refine algebraic_forall fun a ↦ algebraic_forall fun f ↦ ?_
  let M (z : ι → ℂ) := Matrix.of fun i j ↦ f (u z (a j)) i
  exact algebraic_equation (PolyOn.det (M := M) (fun i j ↦
    PolyOn.linear_apply (u := fun z ↦ u z (a j)) (hu _) f i)) (PolyOn.const id 0)

theorem constructible_rank_eq {u : (ι → ℂ) → α → Vec d}
    (hu : ∀ i j, PolyOn id (fun z ↦ u z i j)) (n : ℕ) :
    ConstructibleSet {z | finrank ℂ (Submodule.span ℂ (Set.range (u z))) = n} := by
  convert (algebraic_rank_lt (u := u) hu (n+1)).constructible.diff
    (algebraic_rank_lt (u := u) hu n).constructible using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_diff]
  omega

end LawSpace
end HilbertModality
