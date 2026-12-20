import HilbertModality.BinaryExpansion
import HilbertModality.BinaryRoots

/-! After the last mixed monomial is killed, multiplication by x^b forces
the exponent j of the pure term to exceed the tail length. In the long
range j > 2r whenever the mixed term survives. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel} {x z u v : A.carrier} {b e r j t s : ℕ}

theorem pure_vanish (hm : x^b*z = 0) (hv : IsUnit v)
    (he : z^2 = x^r*u*z + x^j*v) : x^(b+j) = 0 := by
  apply hv.mul_left_eq_zero.mp
  rw [pow_add]
  linear_combination (z-x^r*u)*hm - x^b*he

theorem normalize_mixed (hn : maximal A ^ (e+1) = ⊥) (h : Gen A x z)
    (hm : x^b*z = 0) (hu : IsUnit u) (hv : IsUnit v)
    (he : z^2 = x^r*u*z + x^j*v) (hj : 2*r < j) :
    ∃ X Z, Gen A X Z ∧ X^b*Z = 0 ∧ Z^2 = X^r*Z + X^j := by
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  have hw' := isUnit_of_mul_eq_one w u (by rw [mul_comm,hw])
  obtain ⟨a,ha,ha'⟩ := root hn (by omega : 0 < j-2*r) ((hw'.pow 2).mul hv)
  have hc : a^j = (a^r)^2*(w^2*v) := by
    calc a^j = a^(r*2+(j-2*r)) := by congr 1; omega
         _ = _ := by rw [pow_add,pow_mul,ha']
  refine ⟨_,_,(h.swap.scale ha).swap.scale ((ha.pow r).mul hw'),?_,?_⟩
  · rw [mul_pow,mul_mul_mul_comm,hm,mul_zero]
  · rw [mul_pow _ z,he,mul_pow a x r,mul_pow a x j,hc]
    linear_combination (a^r)^2*w*x^r*z*hw

theorem normal_long (ha : HasHilbert A (H t s)) (hs : 2*t+2 ≤ s) :
    ∃ (x z : A.carrier) (r j : ℕ), Gen A x z ∧ r ≤ t+2 ∧ j ≤ t+2+s+1 ∧
      x^(t+2)*z = 0 ∧ z^2 = x^r*z + x^j := by
  obtain ⟨x,z,h,hd,hx,hm⟩ := long_form ha (by omega)
  have hn := nil ha
  have hz := (h.vanish hn).1
  obtain ⟨r,j,u,v,hu,hv,he⟩ := square_terms h hd hz
  obtain ⟨j,hj,he⟩ : ∃ j ≤ t+2+s+1, z^2 = x^r*u*z + x^j*v := by
    by_cases hj : j ≤ t+2+s+1
    · exact ⟨_,hj,he⟩
    exact ⟨_,le_rfl,by rw [he,pow_eq_zero_of_le (le_of_not_ge hj) hz,hz]⟩
  rcases lt_or_ge r (t+2) with hr | hr
  · have hj' : t+2+s < t+2+j := by
      by_contra! hc
      exact hx (pow_eq_zero_of_le hc (pure_vanish (A := A) hm hv he))
    obtain ⟨X,Z,hg,hm',he'⟩ := normalize_mixed hn h hm hu hv he (by omega)
    exact ⟨X,Z,r,j,hg,hr.le,hj,hm',he'⟩
  · obtain ⟨w,hw⟩ := hv.exists_right_inv
    have hw' := isUnit_of_mul_eq_one w v (by rw [mul_comm,hw])
    obtain ⟨a,ha',ha''⟩ := unit_root hn hw'
    have hm' : x^(t+2)*(a*z) = 0 := by rw [mul_left_comm,hm,mul_zero]
    refine ⟨_,_,t+2,j,h.scale ha',le_rfl,hj,hm',?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [hm',zero_add,mul_pow,ha'',he,pow_add]
    linear_combination w*x^l*u*hm + x^j*hw

theorem long_finite (t s : ℕ) (hs : 2*t+2 ≤ s) : FinitelyManyClasses (H t s) := by
  let d := t+2+s+1
  apply cover (fun i : Fin (t+3) × Fin (d+1) ↦ Model d (t+2) i.2.val d i.1.val)
  intro A ha
  obtain ⟨x,z,r,j,h,hr,hj,hm,he⟩ := normal_long ha hs
  have hn := nil ha
  have hz := (h.vanish hn).1
  exact ⟨(⟨r,Nat.lt_succ_of_le hr⟩,⟨j,Nat.lt_succ_of_le hj⟩),
    model_equiv h ⟨_,hn⟩ hz he (hm.trans hz.symm) (ha.finrank_sum.trans (size t s))⟩

end HilbertModality.Binary
