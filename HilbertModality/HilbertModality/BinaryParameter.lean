import HilbertModality.BinarySeries
import HilbertModality.BinaryLong

/-! Off the equality j = 2r the two unit factors can be normalized.
On the equality, remove the scalar part of v/u² and normalize the
first remaining term. Only one complex scalar survives. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel} {x z u v : A.carrier} {b e r j t s : ℕ}

private theorem balance (hn : maximal A ^ (e+1) = ⊥)
    (hv : IsUnit v) (hj : j ≠ 2*r) :
    ∃ a : A.carrier, IsUnit a ∧ a^j = (a^r)^2*v := by
  rcases lt_or_gt_of_ne hj with hj | hj
  · obtain ⟨w,hw⟩ := hv.exists_right_inv
    have hw' := isUnit_of_mul_eq_one w v (by rw [mul_comm,hw])
    obtain ⟨a,ha,ha'⟩ := root hn (by omega : 0 < 2*r-j) hw'
    refine ⟨a,ha,?_⟩
    rw [← pow_mul,show r*2 = j+(2*r-j) by omega,pow_add,ha',mul_assoc,mul_comm w v,hw,mul_one]
  · obtain ⟨a,ha,ha'⟩ := root hn (by omega : 0 < j-2*r) hv
    refine ⟨a,ha,?_⟩
    calc a^j = a^(r*2+(j-2*r)) := by congr 1; omega
         _ = _ := by rw [pow_add,pow_mul,ha']

private theorem adjust (hn : maximal A ^ (e+1) = ⊥) (h : Gen A x z)
    (hm : x^b*z = 0) (hu : IsUnit u) (hv : IsUnit v) (c : ℂ)
    (he : z^2 = x^r*u*z + x^j*v + c • (x^(2*r)*u^2)) (hj : j ≠ 2*r) :
    ∃ X Z, Gen A X Z ∧ X^b*Z = 0 ∧ Z^2 = X^r*Z + X^j + c • X^(2*r) := by
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  have hw' := isUnit_of_mul_eq_one w u (by rw [mul_comm,hw])
  obtain ⟨a,ha,hc⟩ := balance hn ((hw'.pow 2).mul hv) hj
  refine ⟨_,_,(h.swap.scale ha).swap.scale ((ha.pow r).mul hw'),?_,?_⟩
  · rw [mul_pow,mul_mul_mul_comm,hm,mul_zero]
  · rw [mul_pow _ z,he,mul_pow a x r,mul_pow a x j,hc,mul_pow a x (2*r),
      Algebra.smul_def,Algebra.smul_def,show 2*r = r*2 by omega,pow_mul a]
    have hw2 : u^2*w^2 = 1 := by rw [← mul_pow,hw,one_pow]
    linear_combination (a^r)^2*w*x^r*z*hw +
      (a^r)^2*algebraMap ℂ A.carrier c*x^(r*2)*hw2

theorem parameter_form (ha : HasHilbert A (H t s)) (hs : 2 ≤ s) :
    ∃ (x z : A.carrier) (r j k : ℕ) (c : ℂ), Gen A x z ∧ x^(t+2)*z = 0 ∧
      z^2 = x^r*z + x^(j+1) + c • x^(k+1) := by
  obtain ⟨x,z,h,hd,hx,hm⟩ := long_form ha hs
  have hn := nil ha
  have hz := (h.vanish hn).1
  obtain ⟨r,j,u,v,hu,hv,hu',hv',he⟩ := square_series h hd hz
  have hj : t+2+s < t+2+j := by
    by_contra! hc
    exact hx (pow_eq_zero_of_le hc (pure_vanish (A := A) hm hv he))
  by_cases heq : j = 2*r
  · obtain ⟨c,i,w,hi,hw,hw'⟩ := split_ratio h.left hz hu hu' hv'
    have hq : z^2 = x^r*u*z + x^(j+i)*w + c • (x^(2*r)*u^2) := by
      rw [he,hw',pow_add,heq,Algebra.smul_def]
      ring
    obtain ⟨X,Z,hg,hm',hq'⟩ := adjust hn h hm hu hw c hq (by omega)
    exact ⟨X,Z,r,j+i-1,2*r-1,c,hg,hm',by
      rw [show j+i-1+1=j+i by omega,show 2*r-1+1=2*r by omega,hq']⟩
  · obtain ⟨X,Z,hg,hm',hq⟩ := adjust (r := r) (j := j) hn h hm hu hv 0 (by simpa using he) heq
    exact ⟨X,Z,r,j-1,0,0,hg,hm',by rw [show j-1+1=j by omega];simpa using hq⟩

end HilbertModality.Binary
