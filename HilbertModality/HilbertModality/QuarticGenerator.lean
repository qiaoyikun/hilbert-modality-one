import HilbertModality.ScalarLayer

/-! Five directions suffice to detect a nonzero binary quartic. -/
noncomputable section
namespace HilbertModality.Binary.Quartic
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}

private theorem test (J : Ideal A.carrier) (h : Gen A x y) (h1 : x^4 ∈ J) (h2 : y^4 ∈ J)
    (ha : x^3*y ∈ J) (hb : x^2*y^2 ∈ J) (hc : x*y^3 ∈ J) : maximal A ^ 4 ≤ J := by
  rw [show maximal A ^ 4 = (maximal A * maximal A) * (maximal A * maximal A) by ring]
  apply Ideal.mul_le.mpr
  intro u hu v hv
  refine Submodule.mul_induction_on (C := fun w ↦ w*v ∈ J) hu ?_
    (fun p q hp hq ↦ by dsimp only;rw [add_mul];exact J.add_mem hp hq)
  intro p hp q hq
  refine Submodule.mul_induction_on (C := fun w ↦ p*q*w ∈ J) hv ?_
    (fun u v hu hv ↦ by dsimp only;rw [mul_add];exact J.add_mem hu hv)
  intro f hf g hg
  obtain ⟨a,b,rfl⟩ := h.write _ hp
  obtain ⟨c,d,rfl⟩ := h.write _ hq
  obtain ⟨l,m,rfl⟩ := h.write _ hf
  obtain ⟨s,t,rfl⟩ := h.write _ hg
  rw [show (a*x+b*y)*(c*x+d*y)*((l*x+m*y)*(s*x+t*y)) =
    (a*c*l*s)*x^4 + (a*c*(l*t+m*s)+(a*d+b*c)*l*s)*(x^3*y) +
    (a*c*m*t+(a*d+b*c)*(l*t+m*s)+b*d*l*s)*(x^2*y^2) +
    ((a*d+b*c)*m*t+b*d*(l*t+m*s))*(x*y^3) + (b*d*m*t)*y^4 by ring]
  exact J.add_mem (J.add_mem (J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ h1)
    (Ideal.mul_mem_left _ _ ha)) (Ideal.mul_mem_left _ _ hb)) (Ideal.mul_mem_left _ _ hc))
    (Ideal.mul_mem_left _ _ h2)

theorem fourth (h : Gen A x y) (hn : maximal A ^ (e+1) = ⊥)
    (he : maximal A ^ e ≠ ⊥) (hd : 4 ≤ e) :
    ∃ x y, Gen A x y ∧ x^4 ∉ maximal A ^ 5 := by
  by_contra! h0
  let J := maximal A ^ 5
  have h1 := h0 _ _ h
  have h2 := h0 _ _ h.swap
  have hp : (x+y)^4 ∈ J := by simpa using h0 _ _ (h.swap.shear (-1)).swap
  have hm : (x-y)^4 ∈ J := by simpa using h0 _ _ (h.swap.shear 1).swap
  have ht : (x+2*y)^4 ∈ J := by simpa using h0 _ _ (h.swap.shear (-2)).swap
  have cancel (v : A.carrier) (hv : 24*v ∈ J) : v ∈ J := by
    have hu : IsUnit (24 : A.carrier) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (24 : ℂ) ≠ 0)).map
        (algebraMap ℂ A.carrier)
    obtain ⟨w,hw⟩ := hu.exists_right_inv
    have hh := Ideal.mul_mem_right w J hv
    rw [mul_right_comm,hw,one_mul] at hh
    exact hh
  have hb : x^2*y^2 ∈ J := by
    apply cancel
    rw [show 24*(x^2*y^2) = 2*((x+y)^4+(x-y)^4)-4*(x^4+y^4) by ring]
    exact J.sub_mem (Ideal.mul_mem_left _ _ (J.add_mem hp hm))
      (Ideal.mul_mem_left _ _ (J.add_mem h1 h2))
  have hq : 8*(x^3*y)+32*(x*y^3) ∈ J := by
    rw [show 8*(x^3*y)+32*(x*y^3) = (x+2*y)^4-x^4-16*y^4-24*(x^2*y^2) by ring]
    exact J.sub_mem (J.sub_mem (J.sub_mem ht h1) (Ideal.mul_mem_left _ _ h2))
      (Ideal.mul_mem_left _ _ hb)
  have ha : x^3*y ∈ J := by
    apply cancel
    rw [show 24*(x^3*y) = 4*((x+y)^4-(x-y)^4)-(8*(x^3*y)+32*(x*y^3)) by ring]
    exact J.sub_mem (Ideal.mul_mem_left _ _ (J.sub_mem hp hm)) hq
  have hc : x*y^3 ∈ J := by
    apply cancel
    rw [show 24*(x*y^3) = 8*(x^3*y)+32*(x*y^3)-((x+y)^4-(x-y)^4) by ring]
    exact J.sub_mem hq (J.sub_mem hp hm)
  have hl := Scalar.lift_le hn 4 ⊥ (by rw [bot_sup_eq];exact test J h h1 h2 ha hb hc)
  exact he (bot_unique ((Ideal.pow_le_pow_right hd).trans hl))

end HilbertModality.Binary.Quartic
