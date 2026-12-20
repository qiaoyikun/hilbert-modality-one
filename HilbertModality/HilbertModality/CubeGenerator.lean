import HilbertModality.ScalarLayer

/-! A generator whose cube generates the first one-dimensional layer. -/
noncomputable section
namespace HilbertModality.Binary.Cubic
open Module
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}

private theorem pure_cubes (h : Gen A x y)
    (hn : maximal A ^ (e+1) = ⊥) (he : maximal A ^ e ≠ ⊥) (hd : 3 ≤ e) :
    ∃ x y, Gen A x y ∧ x^3 ∉ maximal A ^ 4 := by
  by_contra! h0
  have h1 := h0 _ _ h
  have h2 := h0 _ _ h.swap
  have hp : (x+y)^3 ∈ maximal A ^ 4 := by
    simpa [add_comm] using h0 _ _ (h.shear (-1)).swap
  have hm : (x-y)^3 ∈ maximal A ^ 4 := by
    simpa using h0 _ _ (h.swap.shear 1).swap
  let J := maximal A ^ 4
  have ha := Scalar.mixed_cube_mem hp hm h2
  have hb : x*y^2 ∈ J := by
    rw [mul_comm]
    apply Scalar.mixed_cube_mem _ _ h1
    · rwa [add_comm]
    · rw [← neg_sub x y,show (-(x-y))^3 = -(x-y)^3 by ring]; exact J.neg_mem hm
  have hl : maximal A ^ 3 ≤ J := by
    rw [show maximal A ^ 3 = maximal A * maximal A * maximal A by ring]
    apply Ideal.mul_le.mpr
    intro u hu v hv
    obtain ⟨a,b,rfl⟩ := h.write _ hv
    refine Submodule.mul_induction_on (C := fun w ↦ w*(a*x+b*y) ∈ J) hu ?_ ?_
    · intro p hp q hq
      obtain ⟨c,d,rfl⟩ := h.write _ hp
      obtain ⟨f,g,rfl⟩ := h.write _ hq
      rw [show (c*x+d*y)*(f*x+g*y)*(a*x+b*y) =
        (c*f*a)*x^3 + (c*f*b+(c*g+d*f)*a)*(x^2*y) +
        ((c*g+d*f)*b+d*g*a)*(x*y^2) + (d*g*b)*y^3 by ring]
      exact J.add_mem (J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ h1)
        (Ideal.mul_mem_left _ _ ha)) (Ideal.mul_mem_left _ _ hb)) (Ideal.mul_mem_left _ _ h2)
    · intro p q hp hq
      rw [add_mul]
      exact J.add_mem hp hq
  have hb := Scalar.lift_le hn 3 ⊥ (by rw [bot_sup_eq];exact hl)
  exact he (bot_unique ((Ideal.pow_le_pow_right hd).trans hb))

theorem generators_cube {L : HF} (ha : HasHilbert A (1::2::L)) (hr : layerRank A 3 = 1)
    (hd : 3 ≤ lastDegree (1::2::L)) :
    ∃ x y, Gen A x y ∧ maximal A ^ 3 = Ideal.span {x^3} := by
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hx⟩ := pure_cubes h ha.2.2.1 ha.2.1 hd
  exact ⟨x,y,h,Scalar.principal (d := 2) h.left ha.2.2.1 hr hx⟩

end HilbertModality.Binary.Cubic
