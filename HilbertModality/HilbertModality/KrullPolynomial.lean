import HilbertModality.Geometry
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.Field

/-! The dimension of affine space, via the height theorem at closed points. -/
namespace HilbertModality
open MvPolynomial

private theorem pointIdeal {n : ℕ} (x : Fin n → ℂ) :
    vanishingIdeal {x} = Ideal.span (Set.range fun i ↦ X i - C (x i)) := by
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range fun i ↦ X i - C (x i))
  have he : (Ideal.Quotient.mk I).comp (C.comp (eval x)) = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp only [RingHom.comp_apply, eval_X]
      symm
      apply Ideal.Quotient.eq.mpr
      exact Ideal.subset_span ⟨i,rfl⟩
  apply le_antisymm
  · intro p hp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    rw [← he, RingHom.comp_apply, RingHom.comp_apply,
      (mem_vanishingIdeal_singleton_iff x p).mp hp, map_zero, map_zero]
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    simp [mem_vanishingIdeal_singleton_iff]

theorem krull_polynomial (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) ℂ) = natDim n := by
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim_eq_iSup_height]
    refine iSup_le fun p ↦ ?_
    obtain ⟨M,hm,hp⟩ := Ideal.exists_le_maximal _ p.isPrime.ne_top
    have hle : M.spanFinrank ≤ n := by
      obtain ⟨x,hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton M).mp hm
      rw [hx, pointIdeal, Ideal.span, Submodule.spanFinrank]
      have h : Cardinal.mk (Set.range (fun i ↦ X i - C (x i))) ≤ n :=
        (Cardinal.mk_range_le).trans (by simp)
      simpa using Cardinal.toNat_le_toNat
        ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin n) ℂ) _).trans h)
        (Cardinal.nat_lt_aleph0 _)
    apply WithBot.coe_le_coe.mpr
    change p.asIdeal.primeHeight ≤ _
    rw [← Ideal.height_eq_primeHeight]
    exact (Ideal.height_mono hp).trans ((M.height_le_spanFinrank hm.ne_top).trans
      (ENat.coe_le_coe.mpr hle))
  · have h := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := ℂ) (Fin n)
    rw [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at h
    simpa [natDim] using h

end HilbertModality
