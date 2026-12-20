import HilbertModality.Constructible
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Chevalley's theorem on complex points

We apply spectral Chevalley to each locally closed piece. The fiber over
a closed point, intersected with that piece, is locally closed and thus has
a closed point whenever it is nonempty. This identifies the set of complex
points of the spectral image with the desired set-theoretic image.
-/

noncomputable section
namespace HilbertModality
open MvPolynomial Topology

variable {ι κ : Type}

namespace Chevalley

private abbrev Spec (ι : Type) := PrimeSpectrum (MvPolynomial ι ℂ)

private def point (x : ι → ℂ) : Spec ι := ⟨vanishingIdeal {x}, inferInstance⟩

private theorem point_injective : Function.Injective (point (ι := ι)) := by
  intro x y he
  have h : vanishingIdeal {x} = vanishingIdeal {y} := congrArg PrimeSpectrum.asIdeal he
  funext i
  have hv : MvPolynomial.X i - C (x i) ∈ vanishingIdeal {y} := by
    rw [← h, mem_vanishingIdeal_singleton_iff]
    simp
  rw [mem_vanishingIdeal_singleton_iff] at hv
  simp at hv
  exact (sub_eq_zero.mp hv).symm

private theorem point_zero (I : Ideal (MvPolynomial ι ℂ)) :
    point ⁻¹' PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι ℂ)) = zeroLocus I := by
  ext x
  change (I ≤ vanishingIdeal {x}) ↔ _
  exact ⟨fun h p hp ↦ (mem_vanishingIdeal_singleton_iff x p).mp (h hp),
    fun h p hp ↦ (mem_vanishingIdeal_singleton_iff x p).mpr (h p hp)⟩

private theorem on_points {T : Set (Spec ι)} (ht : IsConstructible T) :
    ConstructibleSet (point ⁻¹' T) := by
  induction ht using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    obtain ⟨I, he⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hU.isClosed_compl
    have h : ConstructibleSet (point ⁻¹' Uᶜ) := by
      rw [he, point_zero]
      exact (algebraic_zeroLocus I).constructible
    simpa only [Set.preimage_compl, compl_compl] using h.compl
  | union _ _ _ _ h k => exact h.union k
  | compl _ _ h => exact h.compl

private def closedLift (A : Set (ι → ℂ)) : Set (Spec ι) :=
  PrimeSpectrum.zeroLocus (vanishingIdeal A)

private theorem lift_constructible [Fintype ι] (A : Set (ι → ℂ)) :
    IsConstructible (closedLift A) :=
  IsConstructible.of_compl ((PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg
    (IsNoetherian.noetherian (vanishingIdeal A))).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl)

private theorem mem_lift {x : ι → ℂ} {A : Set (ι → ℂ)} (ha : AlgebraicSet A) :
    point x ∈ closedLift A ↔ x ∈ A := by
  change x ∈ point ⁻¹' PrimeSpectrum.zeroLocus (vanishingIdeal A) ↔ x ∈ A
  rw [point_zero, ← show A = _ from ha]

private theorem image_piece [Fintype ι] [Fintype κ] {A B : Set (ι → ℂ)}
    (ha : AlgebraicSet A) (hb : AlgebraicSet B)
    {f : (ι → ℂ) → κ → ℂ} (hf : ∀ i, PolyOn id (fun x ↦ f x i)) :
    ConstructibleSet (f '' (A \ B)) := by
  choose p hp using hf
  let φ := MvPolynomial.aeval (R := ℂ) p
  let g := PrimeSpectrum.comap φ.toRingHom
  have hmap (x : ι → ℂ) : g (point x) = point (f x) := by
    have he : (MvPolynomial.aeval x).comp φ = MvPolynomial.aeval (f x) := by
      ext i
      rw [AlgHom.comp_apply, show φ (MvPolynomial.X i) = p i from aeval_X p i,
        aeval_X]
      exact (hp i x).symm
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro q
    change φ q ∈ vanishingIdeal {x} ↔ q ∈ vanishingIdeal {f x}
    rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
    have h : eval x (φ q) = eval (f x) q := DFunLike.congr_fun he q
    rw [h]
  have hft : φ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial κ ℂ))
    rw [show φ.toRingHom.comp (algebraMap ℂ (MvPolynomial κ ℂ)) =
      algebraMap ℂ (MvPolynomial ι ℂ) from RingHom.ext φ.commutes,
      RingHom.finiteType_algebraMap]
    infer_instance
  let U := closedLift A \ closedLift B
  have hc : IsConstructible (g '' U) :=
    PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.mp hft)
      ((lift_constructible A).sdiff (lift_constructible B))
  have he : f '' (A \ B) = point ⁻¹' (g '' U) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨point x, ⟨(mem_lift ha).mpr hx, fun h ↦ hn ((mem_lift hb).mp h)⟩, hmap x⟩
    · rintro ⟨q, hq, hqy⟩
      have hy : IsClosed {point y} :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
          (show (vanishingIdeal {y}).IsMaximal from inferInstance)
      have hu : IsLocallyClosed U :=
        (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
          (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
      obtain ⟨z, ⟨hz, hzy⟩, hzc⟩ := jacobsonSpace_iff_locallyClosed.mp
        (inferInstance : JacobsonSpace (Spec ι)) (U ∩ g ⁻¹' {point y}) ⟨q, hq, hqy⟩
        (hu.inter (hy.preimage g.continuous).isLocallyClosed)
      obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton z.asIdeal).mp
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hzc)
      obtain rfl : z = point x := PrimeSpectrum.ext hx
      exact ⟨x, ⟨(mem_lift ha).mp hz.1, fun h ↦ hz.2 ((mem_lift hb).mpr h)⟩,
        point_injective ((hmap x).symm.trans hzy)⟩
  rw [he]
  exact on_points hc

end Chevalley

theorem ConstructibleSet.image [Fintype ι] [Fintype κ] {A : Set (ι → ℂ)}
    (h : ConstructibleSet A) {f : (ι → ℂ) → κ → ℂ} (hf : ∀ i, PolyOn id (fun x ↦ f x i)) :
    ConstructibleSet (f '' A) := by
  obtain ⟨m, C, D, hC, h⟩ := h
  have he : A = ⋃ i, (C i \ D i) := by ext x; simp [h]
  rw [he, Set.image_iUnion]
  exact constructible_iUnion (fun i ↦ Chevalley.image_piece (hC i).1 (hC i).2 hf)

theorem ConstructibleSet.project [Fintype ι] [Fintype κ] {S : Set (ι ⊕ κ → ℂ)}
    (h : ConstructibleSet S) : ConstructibleSet {x | ∃ y : κ → ℂ, Sum.elim x y ∈ S} := by
  have he : {x | ∃ y : κ → ℂ, Sum.elim x y ∈ S} = (fun z ↦ z ∘ Sum.inl) '' S := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Sum.elim x y, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ Sum.inr, ?_⟩
      have hη : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
      rwa [hη]
  rw [he]
  exact h.image (fun i ↦ PolyOn.coord _ (Sum.inl i))

end HilbertModality
