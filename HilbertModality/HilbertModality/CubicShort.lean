import HilbertModality.CubicScale
import HilbertModality.BinaryEndpoint

/-! A singular direction of the dual binary cubic is not required.
Choose any zero, then normalize the two remaining mixed coefficients. -/
noncomputable section
namespace HilbertModality.Binary.Cubic
open Module
variable {A : LocalModel} {x y : A.carrier}

open Polynomial in
private theorem cubic_root (b c : ℂ) : ∃ t : ℂ, t^3 + 3*b*t + c = 0 := by
  let p : Polynomial ℂ := Polynomial.X^3 + C (3*b)*Polynomial.X + C c
  have hd : p.degree ≠ 0 := by
    intro h
    have h3 : p.coeff 3 = 0 := coeff_eq_zero_of_degree_lt (by rw [h];norm_num)
    norm_num [p,coeff_X_pow,coeff_C_mul_X,coeff_C] at h3
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hd
  exact ⟨t,by simpa [IsRoot,p] using ht⟩

private theorem null_cube (h : Gen A x y) (hm : x^2*y = 0)
    {b c : ℂ} (hb : x*y^2 = b • x^3) (hc : y^3 = c • x^3) :
    ∃ z, Gen A x z ∧ z^3 = 0 := by
  obtain ⟨t,ht⟩ := cubic_root b c
  let φ := algebraMap ℂ A.carrier
  have he := congrArg φ ht
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at he
  rw [Algebra.smul_def] at hb hc
  refine ⟨_,h.shear (-φ t),?_⟩
  unfold φ at *
  linear_combination hc + 3*algebraMap ℂ A.carrier t*hb +
    3*(algebraMap ℂ A.carrier t)^2*hm + x^3*he

private theorem boundary (h : Gen A x y) (hx : x^3 = 0) (hy : y^3 = 0)
    (hm : x^2*y = 0) : Normal A 3 := by
  let φ := algebraMap ℂ A.carrier
  have h1 : φ (val 2) * 3 = 2 := by
    simpa only [map_mul,map_ofNat] using congrArg φ (show (2/3 : ℂ) * 3 = 2 by norm_num)
  have h2 : φ (val 3) * 3 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg φ (show (1/3 : ℂ) * 3 = 1 by norm_num)
  have hg : Gen A (x+y) y := by simpa using (h.swap.shear (-1)).swap
  refine ⟨_,_,2,3,0,hg,?_,?_,by simpa [val] using hy⟩
  · rw [Algebra.smul_def]
    change (x+y)^2*y = φ (val 2)*(x+y)^3
    linear_combination (1-3*φ (val 2))*hm + (1-φ (val 2))*hy -
      φ (val 2)*hx - x*y^2*h1
  · rw [Algebra.smul_def]
    change (x+y)*y^2 = φ (val 3)*(x+y)^3
    linear_combination (1-φ (val 3))*hy - φ (val 3)*hx - 3*φ (val 3)*hm - x*y^2*h2

private theorem diagonal (h : Gen A x y) (hr : finrank ℂ (powerSpace A 3) = 1)
    (hn : maximal A^4 = ⊥) (hy : y^3 = 0) (hm : x^2*y = 0) : Normal A 3 := by
  by_cases hx : x^3 = 0
  · exact boundary h hx hy hm
  have hv : x*y^2 ∈ maximal A^3 := by
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul h.left (Ideal.pow_mem_pow h.right _)
  obtain ⟨b,hb⟩ := proportional hr (Ideal.pow_mem_pow h.left _) hx hv
  by_cases hb0 : b = 0
  · exact ⟨_,_,0,0,0,h,by simpa [val] using hm,by simpa [val,hb0] using hb.symm,
      by simpa [val] using hy⟩
  have hu := (isUnit_iff_ne_zero.mpr hb0).map (algebraMap ℂ A.carrier)
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  obtain ⟨a,ha,ha'⟩ := unit_root hn (isUnit_of_mul_eq_one w _ (by rw [mul_comm,hw]))
  refine ⟨_,_,0,1,0,h.scale ha,?_,?_,?_⟩
  · change x^2*(a*y) = (0 : ℂ) • x^3
    rw [zero_smul,mul_left_comm,hm,mul_zero]
  · change x*(a*y)^2 = (1 : ℂ) • x^3
    rw [one_smul,mul_pow,ha',mul_left_comm,← hb,← mul_assoc,mul_comm w,hw,one_mul]
  · simp [val,mul_pow,hy]

theorem scale_short (h : Gen A x y) (hr : finrank ℂ (powerSpace A 3) = 1)
    (hn : maximal A^4 = ⊥) (hx : x^3 ≠ 0) (hm : x^2*y = 0)
    {b c : ℂ} (hb : x*y^2 = b • x^3) (hc : y^3 = c • x^3) : Normal A 3 := by
  obtain ⟨z,hg,hz⟩ := null_cube h hm hb hc
  have hv : x*z^2 ∈ maximal A^3 := by
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul hg.left (Ideal.pow_mem_pow hg.right _)
  have ht : x^2*z ∈ maximal A^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hg.left 2) hg.right
  obtain ⟨a,ha⟩ := proportional hr (Ideal.pow_mem_pow hg.left _) hx ht
  obtain ⟨l,hl⟩ := proportional hr (Ideal.pow_mem_pow hg.left _) hx hv
  let φ := algebraMap ℂ A.carrier
  by_cases hl0 : l = 0
  · have hv' : x*z^2 = 0 := by simpa [hl0] using hl.symm
    by_cases ha0 : a = 0
    · exact diagonal hg hr hn hz (by simpa [ha0] using ha.symm)
    obtain ⟨w,hw⟩ := ((isUnit_iff_ne_zero.mpr ha0).map φ).exists_right_inv
    have hw' := isUnit_of_mul_eq_one w _ (by rw [mul_comm,hw])
    refine ⟨_,_,1,0,0,hg.scale hw',?_,?_,by simp [val,mul_pow,hz]⟩
    · change x^2*(w*z) = (1 : ℂ) • x^3
      rw [one_smul,mul_left_comm,← ha,← mul_assoc,mul_comm w,hw,one_mul]
    · change x*(w*z)^2 = (0 : ℂ) • x^3
      rw [zero_smul,mul_pow,mul_left_comm,hv',mul_zero]
  have hu := (unit_two A).mul ((isUnit_iff_ne_zero.mpr hl0).map φ)
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  let t := φ a*w
  apply diagonal (hg.swap.shear t).swap hr hn hz
  unfold t
  unfold φ at *
  linear_combination -ha + 2*algebraMap ℂ A.carrier a*w*hl +
    (algebraMap ℂ A.carrier a*w)^2*hz - algebraMap ℂ A.carrier a*x^3*hw

end HilbertModality.Binary.Cubic
