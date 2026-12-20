import HilbertModality.Statements
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Common components of polynomial images

A minimal prime of the vanishing ideal of a polynomial image is a point of the
corresponding constructible image of spectra. A common such prime gives a common
closed point, which lifts back to a complex point in each parameter variety.
-/

noncomputable section
namespace HilbertModality
open Topology MvPolynomial

private theorem local_piece {T : Type} [TopologicalSpace T] {S : Set T}
    (h : IsConstructible S) (x : T) :
    ∃ U : Set T, x ∈ U ∧ IsLocallyClosed U ∧ ∀ y ∈ U, (y ∈ S ↔ x ∈ S) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact V hV _ =>
    by_cases hx : x ∈ V
    · exact ⟨V, hx, hV.isLocallyClosed, fun _ hy ↦ iff_of_true hy hx⟩
    · exact ⟨Vᶜ, hx, hV.isClosed_compl.isLocallyClosed, fun _ hy ↦ iff_of_false hy hx⟩
  | union s hs t ht ih ik =>
    obtain ⟨U, hx, hu, hU⟩ := ih
    obtain ⟨V, hy, hv, hV⟩ := ik
    exact ⟨U ∩ V, ⟨hx, hy⟩, hu.inter hv, fun y h ↦ or_congr (hU y h.1) (hV y h.2)⟩
  | compl s hs ih =>
    obtain ⟨U, hx, hu, hU⟩ := ih
    exact ⟨U, hx, hu, fun y h ↦ not_congr (hU y h)⟩

private theorem closed_point {T : Type} [TopologicalSpace T] [JacobsonSpace T]
    {S : Set T} (h : IsConstructible S) (hne : S.Nonempty) : ∃ x ∈ S, IsClosed {x} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hxU, hU, hp⟩ := local_piece h x
  obtain ⟨y, hy, hcy⟩ := jacobsonSpace_iff_locallyClosed.mp
    (inferInstance : JacobsonSpace T) U ⟨x, hxU⟩ hU
  exact ⟨y, (hp y hy).mpr hx, hcy⟩

variable {ι κ τ : Type}

private def evalTuple (f : κ → MvPolynomial ι ℂ) (x : ι → ℂ) (i : κ) := eval x (f i)

private theorem eval_pullback (f : κ → MvPolynomial ι ℂ) (x : ι → ℂ)
    (p : MvPolynomial κ ℂ) : eval x (aeval f p) = eval (evalTuple f x) p := by
  have he : (aeval x).comp (aeval f) = aeval (evalTuple f x) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  exact DFunLike.congr_fun he p

private def specImage (D : Set (ι → ℂ)) (f : κ → MvPolynomial ι ℂ) :
    Set (PrimeSpectrum (MvPolynomial κ ℂ)) :=
  PrimeSpectrum.comap (aeval (R := ℂ) f).toRingHom '' PrimeSpectrum.zeroLocus (vanishingIdeal D)

private theorem specImage_constructible [Fintype ι] [Fintype κ] (D : Set (ι → ℂ))
    (f : κ → MvPolynomial ι ℂ) : IsConstructible (specImage D f) := by
  have hf : (aeval (R := ℂ) f).toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial κ ℂ))
    have he : (aeval (R := ℂ) f).toRingHom.comp (algebraMap ℂ (MvPolynomial κ ℂ)) =
        algebraMap ℂ (MvPolynomial ι ℂ) := RingHom.ext (aeval (R := ℂ) f).commutes
    rw [he, RingHom.finiteType_algebraMap]
    infer_instance
  apply PrimeSpectrum.isConstructible_comap_image
    (RingHom.FinitePresentation.of_finiteType.mp hf)
  apply IsConstructible.of_compl
  exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg
    (IsNoetherian.noetherian (vanishingIdeal D))).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

private theorem specImage_minimal {D : Set (ι → ℂ)} {f : κ → MvPolynomial ι ℂ}
    {p : Ideal (MvPolynomial κ ℂ)}
    (hp : p ∈ (vanishingIdeal (evalTuple f '' D)).minimalPrimes) :
    (⟨p, hp.1.1⟩ : PrimeSpectrum _) ∈ specImage D f := by
  have he : vanishingIdeal (evalTuple f '' D) =
      (vanishingIdeal D).comap (aeval (R := ℂ) f).toRingHom := by
    ext q
    simp only [Ideal.mem_comap, mem_vanishingIdeal_iff, Set.forall_mem_image,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_pullback]
  obtain ⟨P, hP, hle, hEq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes
    (I := vanishingIdeal D) (aeval (R := ℂ) f).toRingHom p (by rwa [← he])
  exact ⟨⟨P, hP⟩, hle, PrimeSpectrum.ext hEq⟩

private theorem point_of_specImage [Fintype ι] {D : Set (ι → ℂ)} (hD : AlgebraicSet D)
    {f : κ → MvPolynomial ι ℂ} {p : PrimeSpectrum (MvPolynomial κ ℂ)}
    (hp : p ∈ specImage D f) (hc : IsClosed {p}) :
    ∃ y ∈ evalTuple f '' D, p.asIdeal = vanishingIdeal {y} := by
  obtain ⟨P, hP, rfl⟩ := hp
  obtain ⟨M, hm, hle⟩ := P.asIdeal.exists_le_maximal P.isPrime.ne_top
  obtain ⟨x, rfl⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton M).mp hm
  have hx : x ∈ D := by
    rw [show D = zeroLocus (vanishingIdeal D) from hD]
    exact mem_zeroLocus_iff.mpr fun q hq ↦
      (mem_vanishingIdeal_singleton_iff x q).mp (hle (hP hq))
  refine ⟨evalTuple f x, ⟨x, hx, rfl⟩, ?_⟩
  apply ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hc).eq_of_le
    (Ideal.IsMaximal.ne_top inferInstance)
  intro q hq
  rw [mem_vanishingIdeal_singleton_iff, ← eval_pullback]
  exact (mem_vanishingIdeal_singleton_iff x _).mp (hle hq)

theorem polynomial_images_intersect [Fintype ι] [Fintype κ] [Fintype τ]
    {D : Set (ι → ℂ)} {E : Set (τ → ℂ)} (hD : AlgebraicSet D) (hE : AlgebraicSet E)
    (f : κ → MvPolynomial ι ℂ) (g : κ → MvPolynomial τ ℂ) (p : Ideal (MvPolynomial κ ℂ))
    (hf : p ∈ (vanishingIdeal ((fun x i ↦ eval x (f i)) '' D)).minimalPrimes)
    (hg : p ∈ (vanishingIdeal ((fun x i ↦ eval x (g i)) '' E)).minimalPrimes) :
    (((fun x i ↦ eval x (f i)) '' D) ∩ ((fun x i ↦ eval x (g i)) '' E)).Nonempty := by
  obtain ⟨q, ⟨hq, hq'⟩, hc⟩ := closed_point
    ((specImage_constructible D f).inter (specImage_constructible E g))
    ⟨⟨p, hf.1.1⟩, specImage_minimal hf, specImage_minimal hg⟩
  obtain ⟨u, hu, he⟩ := point_of_specImage hD hq hc
  obtain ⟨v, hv, he'⟩ := point_of_specImage hE hq' hc
  have huv : u = v := by
    funext i
    have hvn : MvPolynomial.X i - C (u i) ∈ vanishingIdeal {v} := by
      rw [← he', he, mem_vanishingIdeal_singleton_iff]
      simp
    rw [mem_vanishingIdeal_singleton_iff] at hvn
    simp at hvn
    exact (sub_eq_zero.mp hvn).symm
  exact ⟨u, hu, huv.symm ▸ hv⟩

end HilbertModality
