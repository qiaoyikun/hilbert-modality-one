import HilbertModality.LawComparison
import HilbertModality.Dimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! Finite bounds for the dimensions of all strata in a fixed affine space. -/
noncomputable section

namespace HilbertModality
open scoped ENat

theorem affineDim_singleton {ι : Type} (x : ι → ℂ) : affineDim {x} = natDim 0 := by
  unfold affineDim
  rw [ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)]
  simp [natDim]

theorem dim_eq_nat_of_bounds {a : Dim} {n : ℕ}
    (lo : natDim 0 ≤ a) (hi : a ≤ natDim n) : ∃ m, a = natDim m := by
  cases a using WithBot.recBotCoe with
  | bot => simp [natDim] at lo
  | coe x =>
    have hx : x ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hi
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top _) hx)
    exact ⟨m, rfl⟩

private theorem polynomial_bound (n : ℕ) :
    ∃ m, ringKrullDim (MvPolynomial (Fin n) ℂ) ≤ natDim m := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv,
      ringKrullDim_eq_zero_of_field]
    simp [natDim]
  | succ n ih =>
    obtain ⟨m, h⟩ := ih
    obtain ⟨r, hr⟩ := dim_eq_nat_of_bounds
      (by
        simpa [natDim] using
          (ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial (Fin n) ℂ))) h
    refine ⟨2*r+1, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.finSuccEquiv ℂ n).toRingEquiv]
    refine Polynomial.ringKrullDim_le.trans ?_
    rw [hr]
    simp only [natDim, ENat.coe_add, ENat.coe_mul, ENat.coe_one, Nat.cast_ofNat,
      WithBot.coe_add, WithBot.coe_mul, WithBot.coe_one, WithBot.coe_ofNat, le_refl]

theorem exists_affine_bound (ι : Type) [Fintype ι] :
    ∃ n : ℕ, ∀ S : Set (ι → ℂ), affineDim S ≤ natDim n := by
  obtain ⟨m, hm⟩ := polynomial_bound (Fintype.card ι)
  refine ⟨m, fun S ↦ (ringKrullDim_quotient_le (MvPolynomial.vanishingIdeal S)).trans ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.renameEquiv ℂ (Fintype.equivFin ι)).toRingEquiv]
  exact hm

theorem exists_law_bound (d : ℕ) : ∃ n : ℕ, ∀ S : Set (Law d), lawDim S ≤ natDim n := by
  obtain ⟨n, hn⟩ := exists_affine_bound (LawIndex d)
  exact ⟨n, fun S ↦ hn (lawCoordinates '' S)⟩

theorem lawDim_eq_nat {d : ℕ} {S : Set (Law d)} (h : S.Nonempty) :
    ∃ n, lawDim S = natDim n := by
  obtain ⟨n, hn⟩ := exists_law_bound d
  obtain ⟨x, hx⟩ := h.image lawCoordinates
  exact dim_eq_nat_of_bounds (by
    rw [← affineDim_singleton x]
    exact affineDim_mono (Set.singleton_subset_iff.mpr hx)) (hn S)

theorem modalityAtLeast_zero_iff (H : HF) : ModalityAtLeast H 0 ↔ Realizable H := by
  rw [realizable_iff_nonempty_X]
  constructor
  · rintro ⟨j, ⟨β, hβ⟩, _⟩
    exact ⟨β, hβ.1⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨j, hj⟩ := lawDim_eq_nat (show (lawOrbit β).Nonempty from ⟨β, lawOrbit_refl β⟩)
    have hs : β ∈ Xstratum H j := ⟨hβ, hj⟩
    exact ⟨j, ⟨β, hs⟩, hj.ge.trans (lawDim_mono (lawOrbit_subset_stratum hs))⟩

end HilbertModality
