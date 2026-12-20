import HilbertModality.BinaryColumns

/-! A root and a shear give the upper bound for a terminal binary quartic. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y z : A.carrier} {D : ℂ →+ ℂ} {a b c d : ℂ}
local notation (name := phiUDQuart) "φ" => algebraMap ℂ A.carrier

abbrev Short := [1,2,3,4,1]

structure Fourth (A : LocalModel) (x y z : A.carrier) (a b c d : ℂ) : Prop where
  gen : Gen A x y
  xz : x*z = 0
  yz : y*z = 0
  h₀ : x^4 = algebraMap ℂ A.carrier a*z
  h₁ : x^3*y = algebraMap ℂ A.carrier b*z
  h₂ : x^2*y^2 = algebraMap ℂ A.carrier c*z
  h₃ : x*y^3 = algebraMap ℂ A.carrier d*z
  h₄ : y^4 = 0

theorem genAdd (h : Gen A x y) (t : A.carrier) : Gen A (x+t*y) y := by
  simpa using (h.swap.shear (-t)).swap

theorem Fourth.shear (h : Fourth A x y z a b c d) (t : ℂ) :
    Fourth A (x+φ t*y) y z (a+4*t*b+6*t^2*c+4*t^3*d) (b+3*t*c+3*t^2*d) (c+2*t*d) d := by
  refine ⟨genAdd h.gen _,?_,h.yz,?_,?_,?_,?_,h.h₄⟩
  · linear_combination h.xz+φ t*h.yz
  all_goals try simp only [map_add,map_mul,map_pow,map_ofNat]
  · linear_combination h.h₀+4*φ t*h.h₁+6*φ t^2*h.h₂+4*φ t^3*h.h₃+φ t^4*h.h₄
  · linear_combination h.h₁+3*φ t*h.h₂+3*φ t^2*h.h₃+φ t^3*h.h₄
  · linear_combination h.h₂+2*φ t*h.h₃+φ t^2*h.h₄
  linear_combination h.h₃+φ t*h.h₄

theorem mixed (h : Gen A x y) (i j : ℕ) : x^i*y^j ∈ maximal A^(i+j) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) (Ideal.pow_mem_pow h.right _)

theorem fourth (ha : HasHilbert A Short) : ∃ x y z a b c d, Fourth A x y z a b c d := by
  obtain ⟨x,y,h⟩ := generators ha
  have hn : maximal A^5 = ⊥ := ha.2.2.1
  obtain ⟨x,y,h,hx⟩ := Quartic.fourth h hn ha.2.1 (by decide)
  have hr : finrank ℂ (powerSpace A 4) = 1 := ha.power_rank 4
  have prop {w} (hw : w ∈ maximal A^4) : ∃ a : ℂ, w = φ a*x^4 := by
    obtain ⟨a,ha⟩ := proportional hr (Ideal.pow_mem_pow h.left 4)
      (show x^4 ≠ 0 by simpa [hn] using hx) hw
    exact ⟨a,ha.symm⟩
  obtain ⟨b,hb⟩ := prop (show x^3*y ∈ maximal A^4 by simpa using mixed h 3 1)
  obtain ⟨c,hc⟩ := prop (mixed h 2 2)
  obtain ⟨d,hd⟩ := prop (show x*y^3 ∈ maximal A^4 by simpa using mixed h 1 3)
  obtain ⟨a,he⟩ := prop (Ideal.pow_mem_pow h.right 4)
  obtain ⟨t,ht⟩ := Hypersurface.root4 a (-4*d) (6*c) (-4*b) 1 one_ne_zero
  have hz : (y-φ t*x)^4 = 0 := by
    have hw := congrArg φ ht
    simp only [map_add,map_mul,map_pow,map_neg,map_ofNat,map_one,map_zero] at hw
    linear_combination he-4*φ t*hd+6*φ t^2*hc-4*φ t^3*hb+x^4*hw
  let g := h.shear (φ t)
  obtain ⟨b,hb⟩ := prop (show x^3*(y-φ t*x) ∈ maximal A^4 by simpa using mixed g 3 1)
  obtain ⟨c,hc⟩ := prop (mixed g 2 2)
  obtain ⟨d,hd⟩ := prop (show x*(y-φ t*x)^3 ∈ maximal A^4 by simpa using mixed g 1 3)
  exact ⟨_,_,_,1,b,c,d,g,by rw [← pow_succ'];exact (g.vanish hn).1,
    by rw [mul_comm];exact (g.vanish hn).2,by simp,hb,hc,hd,hz⟩

theorem size4 {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y Z : R}
    (h₀ : X^4 = ψ a*Z) (h₁ : X^3*Y = ψ b*Z) (h₂ : X^2*Y^2 = ψ c*Z)
    (h₃ : X*Y^3 = ψ d*Z) (h₄ : Y^4 = 0) (hx : X*Z = 0) (hy : Y*Z = 0) :
    BoundSize ψ {X,Y} 11 := by
  let len : Fin 5 → ℕ := ![4,3,2,1,1]
  let col : Fin 5 → R := ![1,Y,Y^2,Y^3,Z]
  have hh : Known ψ X len col Z := .start 4 (by unfold len;decide)
  refine columns ψ X Y len col (by unfold len;decide) (.start 0 (by unfold len;decide)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^4*1)
      rw [mul_one,h₀];exact .mul _ hh
    · change Known _ _ _ _ (X^3*Y)
      rw [h₁];exact .mul _ hh
    · change Known _ _ _ _ (X^2*Y^2)
      rw [h₂];exact .mul _ hh
    · change Known _ _ _ _ (X^1*Y^3)
      rw [pow_one,h₃];exact .mul _ hh
    change Known _ _ _ _ (X^1*Z)
    rw [pow_one,hx];exact .zero
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1)
    rw [mul_one];exact .start 1 (by unfold len;decide)
  · change Known _ _ _ _ (Y*Y)
    rw [← sq];exact .start 2 (by unfold len;decide)
  · change Known _ _ _ _ (Y*Y^2)
    rw [← pow_succ'];exact .start 3 (by unfold len;decide)
  · change Known _ _ _ _ (Y*Y^3)
    rw [← pow_succ',h₄];exact .zero
  change Known _ _ _ _ (Y*Z)
  rw [hy];exact .zero

theorem liftProduct (hD : Leibniz D) (u v p : ℂ) {i j : ℕ}
    (h : x^i*y^j = φ a*z) (hd : D a = (i*u+j*v-p)*a) :
    (tau A x (φ u*x))^i*(tau A y (φ v*y))^j = twisted A hD a*tau A z (φ p*z) := by
  rw [product,h]
  refine TrivSqZeroExt.ext rfl ?_
  change _ = φ a*(φ p*z)+φ (D a)*z
  rw [tau_snd,hd]
  simp only [map_mul,map_sub,map_add]
  ring

theorem Fourth.finish (ha : HasHilbert A Short) (h : Fourth A x y z a b c d)
    (hh : c = 0 ∨ d = 0) : OneDirection A := by
  apply four_rates a b c d hh
  intro D hD p q ha' hb hc hd
  apply binary h.gen ha.2.2.1 ha.finrank_sum hD (φ 0*x) (φ q*y)
  refine size4 _ (Z := tau A z (φ (-p)*z)) (a := a) (b := b) (c := c) (d := d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [pow_zero,mul_one] using liftProduct (x := x) (y := y) (i := 4) (j := 0)
      hD 0 q (-p) (a := a) (z := z) (by simpa using h.h₀) (by simp [ha'])
  · simpa only [pow_one] using liftProduct (x := x) (y := y) (i := 3) (j := 1)
      hD 0 q (-p) (a := b) (z := z) (by simpa using h.h₁) (by simp [hb,add_comm])
  · exact liftProduct hD 0 q (-p) h.h₂ (by simp [hc,add_comm])
  · simpa only [pow_one] using liftProduct (x := x) (y := y) (i := 1) (j := 3)
      hD 0 q (-p) (a := d) (z := z) (by simpa using h.h₃) (by simp [hd,add_comm])
  · rw [rad,h.h₄,mul_zero];rfl
  · exact Quartet.Tail.tau_zero h.xz (by linear_combination (φ 0+φ (-p))*h.xz)
  exact Quartet.Tail.tau_zero h.yz (by linear_combination (φ q+φ (-p))*h.yz)

theorem short : ModalityAtMost Short 1 := by
  apply intrinsic
  intro A ha
  obtain ⟨x,y,z,a,b,c,d,h⟩ := fourth ha
  by_cases hd : d = 0
  · exact h.finish ha (.inr hd)
  exact (h.shear (-c/(2*d))).finish ha (.inl (by field_simp;ring))
end HilbertModality.Binary.Lifting
