import HilbertModality.BinaryCubicPlateau

/-! Depression and separation of a simple factor over the local algebra. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c : ℂ} {r : ℕ} {u : A.carrier}
local notation (name := phiUTDep) "φ" => algebraMap ℂ A.carrier

theorem depressed (h : Gen A x y) (hr : Ready A x 3) (hn : maximal A^(e+1) = ⊥) :
    ∃ z U V W, Gen A x z ∧ U ∈ series A x ∧ V ∈ series A x ∧ W ∈ series A x ∧
      z^4 = U*x^2*z^2+V*x^3*z+W*x^4 := by
  obtain ⟨w,hw,he⟩ := hr.factor (k := 1) (Ideal.pow_mem_pow h.right 4)
  obtain ⟨a,ha,b,hb,c,hc,f,hf,rfl⟩ := hr.four h hn hw
  let t := φ (4:ℂ)⁻¹*f
  have ht : t ∈ series A x := mul_mem ((series A x).algebraMap_mem _) hf
  have ht' : 4*t = f := by
    unfold t
    rw [← mul_assoc,← map_ofNat φ 4,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  let U := c+6*t^2
  let V := b+2*c*t+8*t^3
  let W := a+b*t+c*t^2+3*t^4
  have num (i : ℕ) : (i : A.carrier) ∈ series A x := by
    simpa only [map_natCast] using (series A x).algebraMap_mem i
  refine ⟨_,U,V,W,h.shear t,?_,?_,?_,?_⟩
  · exact add_mem hc (mul_mem (num 6) (pow_mem ht _))
  · exact add_mem (add_mem hb (mul_mem (mul_mem (num 2) hc) ht)) (mul_mem (num 8) (pow_mem ht _))
  · exact add_mem (add_mem (add_mem ha (mul_mem hb ht)) (mul_mem hc (pow_mem ht _)))
      (mul_mem (num 3) (pow_mem ht _))
  unfold U V W
  linear_combination -he-x*y^3*ht'

def F (a b c t : ℂ) := t^4-a*t^2-b*t-c
def G (a b t : ℂ) := 4*t^3-2*a*t-b

theorem roots (a b c : ℂ) : (∃ t, F a b c t = 0 ∧ G a b t ≠ 0) ∨
    ∃ r, a = 2*r^2 ∧ b = 0 ∧ c = -r^4 := by
  obtain ⟨r,hr⟩ := Hypersurface.root4 (-c) (-b) (-a) 0 1 one_ne_zero
  have hF : F a b c r = 0 := by unfold F;linear_combination hr
  by_cases hg : G a b r = 0
  · unfold G at hg
    by_cases ha : a = 2*r^2
    · exact .inr ⟨r,ha,by linear_combination -hg-2*r*ha,
        by linear_combination -hr+r*hg+r^2*ha⟩
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (a-2*r^2) (by decide : 0 < 2)
    have hn : w ≠ 0 := fun h ↦ ha (sub_eq_zero.mp (by rw [← hw,h];ring))
    obtain ⟨v,hv,hm,ht⟩ : ∃ v, v^2 = a-2*r^2 ∧ v ≠ 0 ∧ v ≠ 2*r := by
      by_cases h : w = 2*r
      · exact ⟨-w,by simpa,neg_ne_zero.mpr hn,by
          rw [← h];intro he;apply hn;linear_combination -he/2⟩
      exact ⟨w,hw,hn,h⟩
    left
    refine ⟨v-r,?_,?_⟩
    · unfold F
      linear_combination hr+(v-2*r)*hg+(v-2*r)^2*hv
    unfold G
    rw [show 4*(v-r)^3-2*a*(v-r)-b = 2*v*(v-2*r)^2 by
      linear_combination hg+(2*v-4*r)*hv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hm) (pow_ne_zero _ (sub_ne_zero.mpr ht))
  exact .inl ⟨r,hF,hg⟩

section
variable {U V W : A.carrier} {t : ℂ}

open Polynomial in
theorem hensel (hn : maximal A^(e+1) = ⊥) (hF : F a b c t = 0) (hG : G a b t ≠ 0)
    (hU : U-φ a ∈ maximal A) (hV : V-φ b ∈ maximal A) (hW : W-φ c ∈ maximal A) :
    ∃ r : A.carrier, r^4-U*r^2-V*r-W = 0 ∧ IsUnit (4*r^3-2*U*r-V) := by
  letI := adicComplete hn
  let p := (Polynomial.X : Polynomial A.carrier)^4 - C U*Polynomial.X^2 - C V*Polynomial.X - C W
  have hh := congrArg φ hF
  simp only [F,map_sub,map_mul,map_pow,map_zero] at hh
  have hp : p.eval (φ t) ∈ maximal A := by
    simp only [p,eval_sub,eval_pow,eval_mul,eval_X,eval_C]
    convert Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ (φ t^2) hU) (Ideal.mul_mem_left _ (φ t) hV)) hW) using 1
    linear_combination hh
  have hv (r : A.carrier) (hr : r-φ t ∈ maximal A) : IsUnit (4*r^3-2*U*r-V) := by
    apply unit_of_close (A := A) ((isUnit_iff_ne_zero.mpr hG).map φ)
    simp only [G,map_mul,map_sub,map_ofNat,map_pow]
    convert Submodule.add_mem _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ (2*U-4*(r^2+r*φ t+φ t^2)) hr)
      (Ideal.mul_mem_left _ (2*φ t) hU)) hV using 1
    ring
  have hd : IsUnit (p.derivative.eval (φ t)) := by
    convert hv (φ t) (by simp) using 1
    simp [p,derivative_X_pow]
    ring
  have hm : p.Monic := by
    unfold p
    rw [sub_sub,sub_sub]
    apply monic_X_pow_sub
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_mul_le_of_le degree_C_le (degree_X_pow 2).le).trans_lt ?_
      norm_num
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_mul_le_of_le degree_C_le degree_X.le).trans_lt ?_
      norm_num
    refine degree_C_le.trans_lt ?_
    norm_num
  obtain ⟨r,hr,hc⟩ := HenselianRing.is_henselian p hm (φ t) hp
    (hd.map (Ideal.Quotient.mk (maximal A)))
  exact ⟨r,by simpa [p,IsRoot] using hr,hv r hc⟩

end

def Simple (A : LocalModel) (x y : A.carrier) :=
  ∃ t ∈ maximal A^2, x*y^3 = x^2*t

theorem split {U V W r : A.carrier} (h : Gen A x y)
    (he : y^4 = U*x^2*y^2+V*x^3*y+W*x^4) (hr : r^4-U*r^2-V*r-W = 0)
    (hu : IsUnit (4*r^3-2*U*r-V)) :
    ∃ u v, Gen A u v ∧ Simple A u v := by
  let z := y-r*x
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  have hv : z*x^3*(4*r^3-2*U*r-V) =
      -z^2*(z^2+4*r*z*x+(6*r^2-U)*x^2) := by
    unfold z
    linear_combination he-x^4*hr
  have g : Gen A z x := (h.shear r).swap
  refine ⟨z,x,g,-d*(z^2+4*r*z*x+(6*r^2-U)*x^2),?_,?_⟩
  · have ht : z*x ∈ maximal A^2 := by rw [sq];exact Ideal.mul_mem_mul g.left g.right
    exact Ideal.mul_mem_left _ _ (Submodule.add_mem _ (Submodule.add_mem _
      (Ideal.pow_mem_pow g.left 2) (by rw [mul_assoc];exact Ideal.mul_mem_left _ _ ht))
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.right 2)))
  linear_combination d*hv-z*x^3*hd

theorem Simple.factor (h : Gen A x y) (hr : Simple A x y) {u : A.carrier}
    (hu : u ∈ maximal A^3) : ∃ v ∈ maximal A^2, x*u = x^2*v := by
  let P := fun u ↦ ∃ v ∈ maximal A^2, x*u = x^2*v
  suffices P (u*1) by simpa [P] using this
  refine Lifting.words h P ?_ 3 1 ?_ u hu
  · rintro _ _ ⟨v,hv,h⟩ ⟨w,hw,g⟩
    exact ⟨_,Submodule.add_mem _ hv hw,by rw [mul_add,h,g,mul_add]⟩
  intro i j hij a
  cases i with
  | zero =>
    obtain ⟨v,hv,he⟩ := hr
    rw [show j = 3 by omega]
    exact ⟨_,Ideal.mul_mem_left _ a hv,by linear_combination a*he⟩
  | succ i =>
    have hm : x^i*y^j ∈ maximal A^2 := (show i+j = 2 by omega) ▸ mixed h i j
    exact ⟨_,Ideal.mul_mem_left _ a hm,by rw [pow_succ];ring⟩
end HilbertModality.Binary.Four
