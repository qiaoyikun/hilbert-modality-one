import HilbertModality.BinaryFinite
import Mathlib.RingTheory.Nakayama

/-! Reduction at the start of a one-dimensional tail. -/
noncomputable section
namespace HilbertModality.Binary.Scalar
open Module
variable {A : LocalModel} {x y : A.carrier} {e d : ℕ}

theorem lift_le (hn : maximal A ^ (e+1) = ⊥) (i : ℕ) (J : Ideal A.carrier)
    (h : maximal A ^ i ≤ J ⊔ maximal A ^ (i+1)) : maximal A ^ i ≤ J := by
  haveI : IsNoetherian A.carrier A.carrier := isNoetherian_of_tower ℂ inferInstance
  haveI := adicComplete hn
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsAdicComplete.le_jacobson_bot (maximal A))
  rw [smul_eq_mul, ← pow_succ']
  exact h

theorem principal (hx : x ∈ maximal A)
    (hn : maximal A ^ (e+1) = ⊥) (hr : layerRank A (d+1) = 1)
    (hne : x^(d+1) ∉ maximal A ^ (d+2)) : maximal A ^ (d+1) = Ideal.span {x^(d+1)} := by
  let U := powerSpace A (d+1)
  let K := (powerSpace A (d+2)).comap U.subtype
  let v : U := ⟨x^(d+1),Ideal.pow_mem_pow hx _⟩
  have hv : K.mkQ v ≠ 0 := fun hz ↦ hne ((Submodule.Quotient.mk_eq_zero K).mp hz)
  refine le_antisymm (lift_le hn _ _ ?_) (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hx _)))
  intro z hz
  let w : U := ⟨z,hz⟩
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one
    (show finrank ℂ (U ⧸ K) = 1 from hr) hv (K.mkQ w)
  have hz' : w - a • v ∈ K := by
    apply (Submodule.Quotient.eq K).mp
    change K.mkQ w = K.mkQ (a • v)
    rw [map_smul, ha]
  apply Submodule.mem_sup.mpr
  refine ⟨a • x^(d+1),?_,z - a • x^(d+1),hz',by abel⟩
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- A generator of one power lets us kill mixed products by a shear. -/
theorem adjust {R : Type*} [CommRing R] {I : Ideal R} {x y : R} (hx : x ∈ I)
    (hp : I^(d+1) = Ideal.span {x^(d+1)}) (hy : y ∈ I) :
    ∃ a, x^d*(y+a*x) = 0 := by
  have hm : x^d*y ∈ I^(d+1) := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx d) hy
  rw [hp] at hm
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨-a, by rw [pow_succ] at ha; linear_combination ha⟩

theorem shear (h : Gen A x y) (hp : maximal A^(d+1) = Ideal.span {x^(d+1)}) :
    ∃ z, Gen A x z ∧ x^d*z = 0 := by
  obtain ⟨a,ha⟩ := adjust h.left hp h.right
  exact ⟨_,h.shear (-a),by simpa using ha⟩

/-- Cubic polarization modulo any ideal, including the zero ideal. -/
theorem mixed_cube_mem {R : Type*} [CommRing R] [Algebra ℂ R] {J : Ideal R} {x y : R}
    (hp : (x+y)^3 ∈ J) (hm : (x-y)^3 ∈ J) (hy : y^3 ∈ J) : x^2*y ∈ J := by
  have hu : IsUnit (6 : R) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (6 : ℂ) ≠ 0)).map (algebraMap ℂ R)
  apply (J.unit_mul_mem_iff_mem hu).mp
  rw [show 6*(x^2*y) = (x+y)^3-(x-y)^3-2*y^3 by ring]
  exact J.sub_mem (J.sub_mem hp hm) (Ideal.mul_mem_left _ _ hy)

/-- Nested ideals whose positive powers agree at one degree agree in
every higher degree. -/
theorem ideal_powers_eq_of_eq {R : Type*} [CommSemiring R] {I J : Ideal R}
    {d : ℕ} (hd : 0 < d) (h : J ≤ I) (he : I^d = J^d) (i : ℕ) (hi : d ≤ i) :
    I^i = J^i := by
  induction i, hi using Nat.le_induction with
  | base => exact he
  | succ i hi ih =>
    rw [pow_succ I, pow_succ J, ih]
    refine le_antisymm ?_ (Ideal.mul_mono_right h)
    obtain _ | i := i
    · omega
    calc
      J^(i+1) * I = J * (J^i * I) := by rw [pow_succ', mul_assoc]
      _ ≤ J * (I^i * I) := Ideal.mul_mono_right (Ideal.mul_mono_left (pow_le_pow_left' h _))
      _ = J^(i+1) * J := by rw [← pow_succ, ih, mul_comm]

theorem principal_powers (hx : x ∈ maximal A)
    (hp : maximal A^(d+1) = Ideal.span {x^(d+1)}) (i : ℕ) (hi : d+1 ≤ i) :
    maximal A^i = Ideal.span {x^i} := by
  rw [← Ideal.span_singleton_pow] at hp ⊢
  exact ideal_powers_eq_of_eq (Nat.succ_pos _) ((Ideal.span_singleton_le_iff_mem _).mpr hx) hp i hi

theorem powers (h : Gen A x y) (hp : maximal A^(d+1) = Ideal.span {x^(d+1)}) :
    (hm : x^d*y = 0) →
    (i : ℕ) → (hi : d+1 ≤ i) → maximal A^i = Ideal.span {x^i} :=
  fun _ ↦ principal_powers h.left hp

theorem in_top (hx : x ∈ maximal A) (hd : d+1 ≤ e)
    (hp : ∀ i, d+1 ≤ i → maximal A^i = Ideal.span {x^i}) (hne : x^e ≠ 0)
    {z : A.carrier} (hz : z ∈ maximal A ^ (d+1)) (hk : x*z = 0) :
    z ∈ maximal A ^ e := by
  suffices ht : ∀ i, d+1 ≤ i → i ≤ e → z ∈ maximal A ^ i from ht e hd le_rfl
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact fun _ ↦ hz
  | succ i hi ih =>
    intro he
    have hh := ih (by omega)
    rw [hp i hi] at hh
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hh
    have hnv : v ∈ maximal A := by
      by_contra ho
      apply hne
      apply pow_eq_zero_of_le he
      apply (IsLocalRing.notMem_maximalIdeal.mp ho).mul_left_eq_zero.mp
      rw [pow_succ', mul_assoc, ← hv, hk]
    rw [pow_succ,hv]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hnv

end HilbertModality.Binary.Scalar
