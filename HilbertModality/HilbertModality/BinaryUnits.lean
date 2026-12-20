import HilbertModality.ConicMoves
import HilbertModality.LawToIdeal
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination

/-! Square roots of units by successive approximation in the maximal ideal. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel}

theorem unit_of_close {x y : A.carrier} (hu : IsUnit x) (he : x - y ∈ maximal A) :
    IsUnit y := by
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (x - y + y) by rwa [sub_add_cancel])).resolve_left he

theorem unit_two (A : LocalModel) : IsUnit (2 : A.carrier) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map
    (algebraMap ℂ A.carrier)

/-- Adic Cauchy sequences stabilize once a power of the ideal vanishes. -/
theorem adicComplete {R : Type*} [CommRing R] {I : Ideal R} {k : ℕ} (h : I ^ k = ⊥) :
    IsAdicComplete I R where
  haus' x hx := by simpa [h] using hx k
  prec' f hf := by
    refine ⟨f k, fun n ↦ ?_⟩
    rcases le_total n k with hn | hn
    · exact hf hn
    have he : f k = f n := by simpa [h] using hf hn
    rw [he]

open Polynomial in
/-- Lift a nonzero root in the complex residue field by Hensel's lemma. -/
theorem root_of_complete [IsAdicComplete (maximal A) A.carrier] {n : ℕ}
    (hn : 0 < n) {u : A.carrier}
    (hu : IsUnit u) : ∃ r : A.carrier, IsUnit r ∧ r^n = u := by
  obtain ⟨c,hc⟩ := A.sub_scalar_mem u
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  let b := algebraMap ℂ A.carrier a
  have hb : u - b ^ n ∈ maximal A := by
    unfold b
    rw [← map_pow,ha]
    exact hc
  have hbu : IsUnit b := (isUnit_pow_iff hn.ne').mp (unit_of_close (A := A) hu hb)
  have hnu : IsUnit (n : A.carrier) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0)).map
        (algebraMap ℂ A.carrier)
  let p := (Polynomial.X : Polynomial A.carrier)^n - C u
  have h0 : p.eval b ∈ maximal A := by simpa [p] using (maximal A).neg_mem hb
  have h1 : IsUnit (p.derivative.eval b) := by
    simpa [p, derivative_X_pow] using hnu.mul (hbu.pow (n-1))
  obtain ⟨r,hr,_⟩ := HenselianRing.is_henselian p (monic_X_pow_sub_C u hn.ne') b h0
    (h1.map (Ideal.Quotient.mk (maximal A)))
  have he : r^n = u := by simpa [IsRoot,p,sub_eq_zero] using hr
  exact ⟨r,(isUnit_pow_iff hn.ne').mp (by rwa [he]),he⟩

theorem unit_root {e : ℕ} (hz : maximal A ^ (e+1) = ⊥) {u : A.carrier} (hu : IsUnit u) :
    ∃ r : A.carrier, IsUnit r ∧ r^2 = u := by
  haveI := adicComplete hz
  exact root_of_complete (A := A) (by decide : 0 < 2) hu

end HilbertModality.Binary
