import HilbertModality.BinaryColumns

/-! Roots in subalgebras and simultaneous normalization of two independent unit weights. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x : A.carrier} {k e : ℕ} {a b : ℂ}
local notation (name := phiUDUnits) "φ" => algebraMap ℂ A.carrier

theorem invert (S : Subalgebra ℂ A.carrier) {u : S} (h : IsUnit u.val) : IsUnit u := by
  let f := LinearMap.mul ℂ S u
  have hf : Function.Injective f := fun a b h' ↦
    Subtype.ext (h.mul_left_cancel (congrArg Subtype.val h'))
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective hf 1
  exact isUnit_of_mul_eq_one u b hb

theorem inverse {u : A.carrier} (h : u ∈ series A x) (hu : IsUnit u) :
    ∃ v ∈ series A x, IsUnit v ∧ u*v = 1 := by
  obtain ⟨v,hv⟩ := (invert (series A x) (u := ⟨u,h⟩) hu).exists_right_inv
  have he : u*v.val = 1 := congrArg Subtype.val hv
  exact ⟨v.val,v.property,isUnit_of_mul_eq_one _ u (by rw [mul_comm,he]),he⟩

open Polynomial in
theorem series_root (hn : maximal A^(e+1) = ⊥) {u : A.carrier} (h : u ∈ series A x)
    (hu : IsUnit u) (hk : 0 < k) : ∃ v ∈ series A x, IsUnit v ∧ v^k = u := by
  let S := series A x
  let J := (maximal A).comap S.val
  have hz : J^(e+1) = ⊥ := by
    apply bot_unique
    intro t ht
    have hh : t.val ∈ maximal A^(e+1) := Ideal.le_comap_pow S.val (e+1) ht
    rw [hn,Ideal.mem_bot] at hh
    exact Subtype.ext hh
  letI := adicComplete hz
  let U : S := ⟨u,h⟩
  obtain ⟨c,hc⟩ := A.sub_scalar_mem u
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c hk
  have hm : u - (φ a)^k ∈ maximal A := by rw [← map_pow,ha];exact hc
  let b : S := ⟨φ a,S.algebraMap_mem a⟩
  have hbu : IsUnit b :=
    invert S ((isUnit_pow_iff hk.ne').mp (unit_of_close (A := A) hu hm))
  have hnu : IsUnit (k : S) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne' : (k : ℂ) ≠ 0)).map (algebraMap ℂ S)
  let p := (Polynomial.X : Polynomial S)^k - C U
  have hb : U-b^k ∈ J := hm
  have h0 : p.eval b ∈ J := by simpa [p] using J.neg_mem hb
  have h1 : IsUnit (p.derivative.eval b) := by
    simpa [p,derivative_X_pow] using hnu.mul (hbu.pow (k-1))
  obtain ⟨r,hr,_⟩ := HenselianRing.is_henselian p (monic_X_pow_sub_C U hk.ne') b h0
    (h1.map (Ideal.Quotient.mk J))
  have he : r^k = U := by simpa [IsRoot,p,sub_eq_zero] using hr
  have hh : r.val^k = u := congrArg Subtype.val he
  exact ⟨r.val,r.property,(isUnit_pow_iff hk.ne').mp (by rwa [hh]),hh⟩

theorem roots (hn : maximal A^(e+1) = ⊥) (u : A.carrierˣ) (n : ℤ) (h : n ≠ 0) :
    ∃ w : A.carrierˣ, w^n = u := by
  have positive (k : ℕ) (hk : 0 < k) : ∃ w : A.carrierˣ, w^k = u := by
    obtain ⟨r,hr,he⟩ := root hn hk u.isUnit
    exact ⟨hr.unit,Units.ext (by simpa using he)⟩
  cases n with
  | ofNat k =>
    obtain ⟨w,hw⟩ := positive k (by cases k <;> simp_all)
    exact ⟨w,by simpa⟩
  | negSucc k =>
    obtain ⟨w,hw⟩ := positive _ (Nat.succ_pos k)
    refine ⟨w⁻¹,?_⟩
    rw [show Int.negSucc k = -((k+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,inv_pow,inv_inv,hw]

theorem matrix (hn : maximal A^(e+1) = ⊥) (a b c d : ℤ) (h : a*d-b*c ≠ 0)
    (u v : A.carrierˣ) : ∃ p q : A.carrierˣ, p^a*q^b = u ∧ p^c*q^d = v := by
  obtain ⟨U,hU⟩ := roots hn u _ h
  obtain ⟨V,hV⟩ := roots hn v _ h
  refine ⟨U^d*V^(-b),U^(-c)*V^a,?_,?_⟩
  · rw [mul_zpow,mul_zpow,mul_mul_mul_comm,← zpow_mul,← zpow_mul,← zpow_mul,← zpow_mul,
      ← zpow_add,← zpow_add,show d*a + -c*b = a*d-b*c by ring,
      show -b*a+a*b = 0 by ring,zpow_zero,mul_one,hU]
  rw [mul_zpow,mul_zpow,mul_mul_mul_comm,← zpow_mul,← zpow_mul,← zpow_mul,← zpow_mul,
    ← zpow_add,← zpow_add,show d*c + -c*d = 0 by ring,show -b*c+a*d = a*d-b*c by ring,
    zpow_zero,one_mul,hV]

theorem scale_pair (hn : maximal A^(e+1) = ⊥) (p q i j : ℕ) (h : p*j ≠ q*i)
    {u v : A.carrier} (hu : IsUnit u) (hv : IsUnit v) :
    ∃ a b : A.carrier, IsUnit a ∧ IsUnit b ∧ a^p = b^i*u ∧ a^q = b^j*v := by
  obtain ⟨a,b,h₁,h₂⟩ := matrix hn p (-i) q (-j) (by
    rw [mul_neg,neg_mul,neg_sub_neg]
    exact sub_ne_zero.mpr (by norm_cast;simpa [mul_comm] using h.symm))
    hu.unit hv.unit
  rw [zpow_neg,zpow_natCast,zpow_natCast,mul_inv_eq_iff_eq_mul] at h₁ h₂
  exact ⟨a,b,a.isUnit,b.isUnit,by simpa [mul_comm] using congrArg Units.val h₁,
    by simpa [mul_comm] using congrArg Units.val h₂⟩
end HilbertModality.Binary.Lifting
