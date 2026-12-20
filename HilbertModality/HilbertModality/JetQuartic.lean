import HilbertModality.JetCubic

/-! Quartic jets with a quadratic initial term and the upper bound for (1,3,5,7,9). -/
noncomputable section
namespace HilbertModality.Hypersurface
open Module MvPolynomial
variable {n e : ℕ}

section
variable {a c e : ℂ}

theorem shear4 (a b c d e t : ℂ) : Same 4 (four a b c d e)
    (four (a+b*t+c*t^2+d*t^3+e*t^4) (b+2*c*t+3*d*t^2+4*e*t^3)
      (c+3*d*t+6*e*t^2) (d+4*e*t) e) := by
  apply Same.step _ (shear t)
  simp only [four,map_add,mapC,map_mul,map_pow,sub_X,sub_Y,map_ofNat]
  ring_nf
  exact Ideal.zero_mem _

theorem flip4 (a b c d e : ℂ) : Same 4 (four a b c d e) (four e d c b a) := by
  apply Same.step _ flip
  simp only [four,map_add,mapC,map_mul,map_pow,sub_X,sub_Y]
  ring_nf
  exact Ideal.zero_mem _

theorem diag4 (a b c d e : ℂ) {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Same 4 (four a b c d e)
      (four (s^4*a) (t*(s^3*b)) (t^2*(s^2*c)) (t^3*(s*d)) (t^4*e)) := by
  have h : Good (dilate ![s,t]) := dilate_good (by
    intro i;fin_cases i;exact hs;exact ht)
  apply Same.step _ h
  have hx : dilate ![s,t] Xb = C s*Xb := dilate_var _ _
  have hy : dilate ![s,t] Yb = C t*Yb := dilate_var _ _
  simp only [four,map_add,mapC,map_mul,map_pow,hx,hy]
  ring_nf
  exact Ideal.zero_mem _

end

theorem root4 (a b c d e : ℂ) (he : e ≠ 0) :
    ∃ t : ℂ, a+b*t+c*t^2+d*t^3+e*t^4 = 0 := by
  let p : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X^2 + Polynomial.C d * Polynomial.X^3 +
    Polynomial.C e * Polynomial.X^4
  have h : p.degree ≠ 0 := by
    intro h
    have hz : p.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h];norm_num)
    simp only [p,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_X,Polynomial.coeff_C] at hz
    norm_num at hz
    exact he hz
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p h
  exact ⟨t,by simpa [Polynomial.IsRoot,p] using ht⟩

theorem kill4 (a b c d e : ℂ) :
    ∃ u v w z, Same 4 (four a b c d e) (four u v w z 0) := by
  by_cases he : e = 0
  · subst e;exact ⟨a,b,c,d,.refl _⟩
  obtain ⟨t,ht⟩ := root4 a b c d e he
  have hh := shear4 a b c d e t
  rw [ht] at hh
  exact ⟨_,_,_,_,hh.trans (flip4 _ _ _ _ _)⟩

def Fourth (p : Poly 2) := ∃ a b c d, Ternary.Bit a ∧ Ternary.Bit c ∧ Ternary.Bit d ∧
  Same 4 p (four a b c d 0)

theorem Fourth.back {p q : Poly 2} (h : Same 4 p q) (hq : Fourth q) : Fourth p := by
  obtain ⟨a,b,c,d,ha,hc,hd,hh⟩ := hq
  exact ⟨a,b,c,d,ha,hc,hd,h.trans hh⟩

theorem four_reduced (a b c d : ℂ) : Fourth (four a b c d 0) := by
  by_cases hd : d = 0
  · subst d
    obtain ⟨s,hs,ha⟩ := Ternary.scale_bit a (show 0 < 4 by decide)
    obtain ⟨t,ht,hc⟩ := Ternary.scale_bit (s^2*c) (show 0 < 2 by decide)
    have h := diag4 a b c 0 0 hs ht
    simp only [mul_zero] at h
    exact ⟨_,_,_,_,ha,hc,.inl rfl,h⟩
  obtain ⟨u,rfl⟩ := PlaneCubic.solve (mul_ne_zero (by norm_num : (-3:ℂ) ≠ 0) hd) c
  let C₀ := -3*d*u
  have h := shear4 a b C₀ d 0 u
  simp only [zero_mul,mul_zero,add_zero,show C₀+3*d*u=0 by unfold C₀;ring] at h
  refine Fourth.back h ?_
  generalize a+b*u+C₀*u^2+d*u^3 = A, b+2*C₀*u+3*d*u^2 = B
  obtain ⟨s,hs,ha⟩ := Ternary.scale_bit A (show 0 < 4 by decide)
  obtain ⟨t,ht,hd'⟩ := Ternary.scale_bit (s*d) (show 0 < 3 by decide)
  have hh := diag4 A B 0 d 0 hs ht
  simp only [mul_zero] at hh
  exact ⟨_,_,_,_,ha,.inl rfl,hd',hh⟩

theorem quartic : Lines 2 4 (· ∈ B 4) := by
  refine ⟨Bool × Bool × Bool,inferInstance,fun i ↦ four (Conics.bit i.1) 0
    (Conics.bit i.2.1) (Conics.bit i.2.2) 0,fun _ ↦ Xb^3*Yb,fun p hp ↦ ?_⟩
  obtain ⟨a,b,c,d,e,h⟩ := degree4 hp
  obtain ⟨u,v,w,z,hh⟩ := kill4 a b c d e
  obtain ⟨a,b,c,d,ha,hc,hd,he⟩ := four_reduced u v w z
  obtain ⟨i,rfl⟩ := part a ha
  obtain ⟨j,rfl⟩ := part c hc
  obtain ⟨k,rfl⟩ := part d hd
  refine ⟨(i,j,k),b,(same h).trans (hh.trans ?_)⟩
  dsimp only
  rw [show b • (Xb^3*Yb) = C b*(Xb^3*Yb) from Algebra.smul_def _ _]
  convert he using 1
  simp only [four,map_zero]
  ring

def jac (a c : ℂ) (r s : Poly 2) :=
  3*C a*Xb^2*r + 3*C c*Yb^2*r + 6*C c*Xb*Yb*s

def quad (a b c : ℂ) := C a*Xb^2 + C b*Xb*Yb + C c*Yb^2

theorem quad_mem (a b c : ℂ) : quad a b c ∈ B 2 := by
  rw [quad,pow_two,pow_two,mul_assoc (C b)]
  exact (B 2).add_mem ((B 2).add_mem (Ideal.mul_mem_left _ _ (times bx bx))
    (Ideal.mul_mem_left _ _ (times bx by'))) (Ideal.mul_mem_left _ _ (times by' by'))

theorem near {r s : Poly 2} (hr : r ∈ B 2) (hs : s ∈ B 2) :
    Near (sub (Xb+r) (Yb+s)) := by
  intro i
  fin_cases i
  · change sub _ _ Xb - Xb ∈ _
    rwa [sub_X,add_sub_cancel_left]
  change sub _ _ Yb - Yb ∈ _
  rwa [sub_Y,add_sub_cancel_left]

theorem fourth_mem (a b c d e : ℂ) : four a b c d e ∈ B 4 := by
  have hX := times bx bx
  have hY := times by' by'
  have hxy := times bx by'
  have h : four a b c d e =
      C a*(Xb*Xb*(Xb*Xb)) + C b*(Xb*Xb*(Xb*Yb)) + C c*(Xb*Xb*(Yb*Yb)) +
      C d*(Xb*Yb*(Yb*Yb)) + C e*(Yb*Yb*(Yb*Yb)) := by unfold four;ring
  rw [h]
  exact (B 4).add_mem ((B 4).add_mem ((B 4).add_mem ((B 4).add_mem
    (Ideal.mul_mem_left _ _ (times hX hX)) (Ideal.mul_mem_left _ _ (times hX hxy)))
    (Ideal.mul_mem_left _ _ (times hX hY))) (Ideal.mul_mem_left _ _ (times hxy hY)))
    (Ideal.mul_mem_left _ _ (times hY hY))

theorem error {r s : Poly 2} (hr : r ∈ B 2) (hs : s ∈ B 2) (a c : ℂ) :
    sub (Xb+r) (Yb+s) (trip a 0 c 0) - (trip a 0 c 0 + jac a c r s) ∈ B 5 := by
  have he : sub (Xb+r) (Yb+s) (trip a 0 c 0) - (trip a 0 c 0 + jac a c r s) =
      (3*C a*Xb+C a*r)*(r*r) + (3*C c*Xb+3*C c*r)*(s*s) + (6*C c*Yb)*(r*s) := by
    simp only [trip,jac,map_add,map_mul,mapC,map_ofNat,map_pow,map_zero,sub_X,sub_Y]
    ring
  rw [he]
  have ht : r ∈ B 1 := lower hr (by decide)
  have h1 (u v : Poly 2) : u*Xb+v*r ∈ B 1 :=
    (B 1).add_mem (Ideal.mul_mem_left _ _ bx) (Ideal.mul_mem_left _ _ ht)
  have h2 : 6*C c*Yb ∈ B 1 := Ideal.mul_mem_left _ _ by'
  exact (B 5).add_mem ((B 5).add_mem (times (h1 _ _) (times hr hr))
    (times (h1 _ _) (times hs hs))) (times h2 (times hr hs))

theorem adjust {p q t r s : Poly 2} {a c : ℂ} (hp : Same 4 p (trip a 0 c 0 + q))
    (hq : q ∈ B 4) (hr : r ∈ B 2) (hs : s ∈ B 2)
    (he : jac a c r s + q = t) : Same 4 p (trip a 0 c 0 + t) := by
  apply hp.trans
  apply Same.step _ (near hr hs).good
  rw [← he,map_add,← add_assoc,add_sub_add_comm]
  exact (B 5).add_mem (error hr hs a c) ((near hr hs).raise hq)

def Rem (a c : ℂ) (p : Poly 2) :=
  ∃ u v w z t, Same 4 p (trip a 0 c 0 + four u v w z t)

theorem mixed (a : ℂ) : Lines 2 4 (Rem a 1) := by
  refine ⟨Unit,inferInstance,fun _ ↦ trip a 0 1 0,fun _ ↦ Xb^4,?_⟩
  rintro p ⟨u,v,w,z,t,h⟩
  obtain ⟨r,rfl⟩ := PlaneCubic.solve (by norm_num : (-3:ℂ) ≠ 0) t
  obtain ⟨b,rfl⟩ := PlaneCubic.solve (by norm_num : (-6:ℂ) ≠ 0) v
  obtain ⟨d,rfl⟩ := PlaneCubic.solve (by norm_num : (-6:ℂ) ≠ 0) z
  obtain ⟨l,hl⟩ := PlaneCubic.solve (by norm_num : (-6:ℂ) ≠ 0) (w+3*a*r)
  rw [show w = -6*l-3*a*r by linear_combination hl] at h
  refine ⟨(),u,adjust h (fourth_mem _ _ _ _ _) (quad_mem 0 0 r) (quad_mem b l d) ?_⟩
  dsimp only
  rw [show u • Xb^4 = C u * Xb^4 from Algebra.smul_def _ _]
  simp only [jac,quad,four,map_zero,map_one,map_sub,map_mul,map_neg,map_ofNat]
  ring

theorem pure : Lines 2 4 (Rem 1 0) := by
  refine ⟨Bool,inferInstance,fun i ↦ trip 1 0 0 0 + C (Conics.bit i)*Yb^4,
    fun _ ↦ Xb*Yb^3,?_⟩
  rintro p ⟨u,v,w,z,t,h⟩
  obtain ⟨r,rfl⟩ := PlaneCubic.solve (by norm_num : (-3:ℂ) ≠ 0) u
  obtain ⟨b,rfl⟩ := PlaneCubic.solve (by norm_num : (-3:ℂ) ≠ 0) v
  obtain ⟨l,rfl⟩ := PlaneCubic.solve (by norm_num : (-3:ℂ) ≠ 0) w
  have h' := adjust (t := C z*Xb*Yb^3+C t*Yb^4) h (fourth_mem _ _ _ _ _)
    (quad_mem r b l) (quad_mem 0 0 0) (by
      simp only [jac,quad,four,map_zero,map_one,map_mul,map_neg,map_ofNat]
      ring)
  obtain ⟨s,hs,hh⟩ := Ternary.scale_bit t (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := part _ hh
  have hg : Good (dilate ![1,s]) :=
    dilate_good (by intro j;fin_cases j;exact one_ne_zero;exact hs)
  have hx : dilate ![1,s] Xb = C 1*Xb := dilate_var _ _
  have hy : dilate ![1,s] Yb = C s*Yb := dilate_var _ _
  refine ⟨i,s^3*z,h'.trans (.step _ hg ?_)⟩
  dsimp only
  rw [← hi,show (s^3*z) • (Xb*Yb^3) = C (s^3*z)*(Xb*Yb^3) from Algebra.smul_def _ _]
  simp only [trip,map_add,map_mul,mapC,map_ofNat,map_pow,hx,hy,map_zero,map_one]
  ring_nf
  exact Ideal.zero_mem _

theorem Lines.transport {P Q : Poly n → Prop} (h : Lines n e P)
    (f : ∀ x, Q x → ∃ y, Same e x y ∧ P y) : Lines n e Q := by
  obtain ⟨σ,hs,p,q,h⟩ := h
  refine ⟨σ,hs,p,q,fun x hx ↦ ?_⟩
  obtain ⟨y,he,hy⟩ := f x hx
  obtain ⟨i,u,h⟩ := h y hy
  exact ⟨i,u,he.trans h⟩

theorem binary_four : Lines 2 4 (· ∈ B 3) := by
  apply (quartic.union (pure.union ((mixed 0).union (mixed 1)))).transport
  intro p hp
  obtain ⟨a,c,r,ha,hc,h,hr⟩ := binary_cubic hp
  obtain ⟨u,v,w,z,t,ht⟩ := degree4 hr
  have hm : Rem a c r :=
    ⟨u,v,w,z,t,same (by rw [← sub_sub];exact ht)⟩
  refine ⟨r,h,?_⟩
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
  · exact .inl (by simpa [trip] using hr)
  · exact .inr (.inr (.inl hm))
  · exact .inr (.inl hm)
  · exact .inr (.inr (.inr hm))

theorem three_variables : ModalityAtMost [1,3,5,7,9] 1 := by
  have hr : finrank ℂ (Trunc [1,3,5,7,9]) = 35 :=
    f1_trunc_rank (H := [1,3,6,10,15]) (by decide)
  have hs : finrank ℂ (PlaneCubic.power [1,3,5,7,9] 3) = 25 :=
    PlaneCubic.rank_full (H := [1,3,6,10,15]) (by decide) 3
  have ht : finrank ℂ (QuotientJet (embDim [1,3,5,7,9]) 3) = 10 :=
    f1_trunc_rank (H := [1,3,6]) (by decide)
  apply upper (k := 3) rfl
  · rw [hr,ht];decide
  · rw [hs,hr];decide
  exact (Lines.step (by decide) unary binary_four).square (by decide)
end HilbertModality.Hypersurface
