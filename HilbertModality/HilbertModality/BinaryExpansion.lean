import HilbertModality.BinaryPowers
import Mathlib.RingTheory.Adjoin.Polynomial
import Mathlib.Algebra.Polynomial.Div

/-! Express the square of the transverse generator as two monomials with unit factors. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel} {x z : A.carrier} {e t s : ℕ}

def series (A : LocalModel) (x : A.carrier) : Subalgebra ℂ A.carrier :=
  Algebra.adjoin ℂ {x}

theorem series_x (A : LocalModel) (x : A.carrier) : x ∈ series A x :=
  Algebra.self_mem_adjoin_singleton ℂ x

open Polynomial in
/-- Factor a polynomial in x using its multiplicity at zero. The zero polynomial
is represented by a vanishing power with unit factor 1. -/
theorem series_term (hx : x ∈ maximal A) (hz : x^(e+1) = 0)
    {v : A.carrier} (hv : v ∈ series A x) :
    ∃ (r : ℕ) (u : A.carrier), IsUnit u ∧ u ∈ series A x ∧ v = x^r*u := by
  rw [series, Algebra.adjoin_singleton_eq_range_aeval] at hv
  obtain ⟨p,rfl⟩ := hv
  by_cases hp : p = 0
  · exact ⟨e+1,1,isUnit_one,one_mem _,by simp [hp,hz]⟩
  obtain ⟨q,hp',hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero, X_dvd_iff] at hp' hq
  refine ⟨p.rootMultiplicity 0, aeval x q, ?_, aeval_mem_adjoin_singleton ℂ x, ?_⟩
  · apply unit_of_close (A := A) ((isUnit_iff_ne_zero.mpr hq).map (algebraMap ℂ A.carrier))
    have he := congrArg (aeval x) q.X_mul_divX_add
    rw [map_add, map_mul, aeval_X, aeval_C] at he
    rw [← he, sub_add_cancel_right]
    exact (maximal A).neg_mem (Ideal.mul_mem_right _ _ hx)
  · exact (congrArg (aeval x) hp').trans (by rw [map_mul, map_pow, aeval_X])

theorem square_series (h : Gen A x z) (hd : Direction A x) (hz : x^(e+1) = 0) :
    ∃ (r j : ℕ) (u v : A.carrier), IsUnit u ∧ IsUnit v ∧
      u ∈ series A x ∧ v ∈ series A x ∧ z^2 = x^r*u*z + x^j*v := by
  let φ := algebraMap ℂ A.carrier
  have hx (w) (hw : w ∈ maximal A ^ 2) : ∃ a ∈ maximal A, x*a = w :=
    Ideal.mem_span_singleton_mul.mp (hd.le hw)
  have approx (n : ℕ) (w) (hw : w ∈ maximal A) :
      ∃ p q a, p ∈ series A x ∧ q ∈ series A x ∧ w = p*z+q*x+x^n*a := by
    induction n generalizing w with
    | zero => exact ⟨0,0,w,zero_mem _,zero_mem _,by simp⟩
    | succ n ih =>
      obtain ⟨a,b,rfl⟩ := h.write _ hw
      obtain ⟨c,hc⟩ := A.sub_scalar_mem a
      obtain ⟨d,hb⟩ := A.sub_scalar_mem b
      have hm : (a-φ c)*x+(b-φ d)*z ∈ maximal A ^ 2 := by
        rw [pow_two]
        exact Submodule.add_mem _ (Ideal.mul_mem_mul hc h.left) (Ideal.mul_mem_mul hb h.right)
      obtain ⟨w,hw,he⟩ := hx _ hm
      obtain ⟨p,q,l,hp,hq,hl⟩ := ih w hw
      have lift {v : A.carrier} (hv : v ∈ series A x) (k : ℂ) : φ k + x*v ∈ series A x :=
        add_mem ((series A x).algebraMap_mem k) (mul_mem (series_x A x) hv)
      refine ⟨φ d+x*p,φ c+x*q,l,lift hp d,lift hq c,?_⟩
      rw [hl] at he
      rw [pow_succ]
      linear_combination -he
  obtain ⟨w,hw,he⟩ := hx (z^2) (by rw [pow_two,pow_two]; exact Ideal.mul_mem_mul h.right h.right)
  obtain ⟨p,q,a,hp,hq,ha⟩ := approx (e+1) w hw
  obtain ⟨r,u,hu,hu',rfl⟩ := series_term h.left hz hp
  obtain ⟨j,v,hv,hv',rfl⟩ := series_term h.left hz hq
  exact ⟨r+1,j+2,u,v,hu,hv,hu',hv',by rw [← he,ha,hz];simp only [pow_succ];ring⟩

theorem square_terms (h : Gen A x z) (hd : Direction A x) (hz : x^(e+1) = 0) :
    ∃ (r j : ℕ) (u v : A.carrier), IsUnit u ∧ IsUnit v ∧
      z^2 = x^r*u*z + x^j*v := by
  obtain ⟨r,j,u,v,hu,hv,_,_,he⟩ := square_series h hd hz
  exact ⟨r,j,u,v,hu,hv,he⟩

theorem long_form (ha : HasHilbert A (H t s)) (hs : 2 ≤ s) :
    ∃ x z, Gen A x z ∧ Direction A x ∧ x^(t+2+s) ≠ 0 ∧ x^(t+2)*z = 0 := by
  obtain ⟨x,y,h,hy⟩ := initial ha
  have hd := direction h hy
  have he : maximal A ^ (t+2+s) ≠ ⊥ := by rw [← degree];exact ha.2.1
  have hr : layerRank A (t+2+1) = 1 := by
    rw [ha.2.2.2]
    have hl : t+2+1 = (1 :: 2 :: 2 :: block 2 t).length := by simp [block]
    change coeff ((1 :: 2 :: 2 :: block 2 t) ++ block 1 s) (t+2+1) = 1
    rw [hl]
    simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_append_right,block,
      List.getElem?_replicate,show 0 < s by omega]
  have hp := hd.principal h.left (nil ha) he (by omega : t+2+2 ≤ t+2+s) hr
  have hne := hd.nonzero (by omega) he hp
  obtain ⟨z,hz,hm⟩ := Scalar.shear h hp
  exact ⟨x,z,hz,hd,hne,hm⟩

end HilbertModality.Binary
