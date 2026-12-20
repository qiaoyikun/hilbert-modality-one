import HilbertModality.TripleTable

/-! Changing the scale of the quadratic coefficients while preserving the cubic. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {e : ℕ} {a b c d u v w : ℂ}

theorem Has.weight (h : Has A e a b c d u v w) (he : 4 ≤ e) {s : ℂ} (hs : s ≠ 0) :
    Has A e a b c d (s*u) (s*v) (s*w) := by
  obtain ⟨x,y,z,h⟩ := h
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq s⁻¹ (by omega : 0 < e-3)
  have ht0 : t ≠ 0 := fun eq ↦ inv_ne_zero hs
    (ht.symm.trans (by rw [eq,zero_pow (by omega : e-3 ≠ 0)]))
  let φ := algebraMap ℂ A.carrier
  have hu := (isUnit_iff_ne_zero.mpr ht0).map φ
  have hg := h.gen.scale (hu.pow 3)
  have hg' := (hg.swap.scale (hu.pow e)).swap
  have hh := (hg'.flip.swap.scale (hu.pow e)).swap.flip
  have hl : s*t^e = t^3 := by
    calc
      _ = s * (t^(e-3)*t^3) := by rw [← pow_add,Nat.sub_add_cancel (by omega : 3 ≤ e)]
      _ = _ := by rw [ht,← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  have heq : φ s * φ t ^ e = φ t ^ 3 := by rw [← map_pow,← map_mul,hl,map_pow]
  have hv : (φ t ^ 3 * x)^e = (φ t ^ e)^3*x^e := by rw [mul_pow,← pow_mul,mul_comm 3, pow_mul]
  have hw : φ s * (φ t ^ 3 * x)^e = φ t ^ 3 * (φ t ^ e)^2 * x^e := by
    rw [hv,← mul_assoc,show (φ t ^ e)^3 = φ t ^ e * (φ t ^ e)^2 by ring,
      ← mul_assoc,heq]
  refine ⟨_,_,_,hh,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (φ t ^ 3)^2 * φ t ^ e * h.xy
  · linear_combination (φ t ^ 3)^2 * φ t ^ e * h.xz
  · rw [hv];linear_combination (φ t ^ e)^3*h.yyy
  · rw [hv];linear_combination (φ t ^ e)^3*h.yyz
  · rw [hv];linear_combination (φ t ^ e)^3*h.yzz
  · rw [hv];linear_combination (φ t ^ e)^3*h.zzz
  · rw [map_mul];linear_combination φ t ^ 3*(φ t ^ e)^2*h.xyy - φ u*hw
  · rw [map_mul];linear_combination φ t ^ 3*(φ t ^ e)^2*h.xyz - φ v*hw
  · rw [map_mul];linear_combination φ t ^ 3*(φ t ^ e)^2*h.xzz - φ w*hw

end HilbertModality.Ternary
