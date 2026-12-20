import HilbertModality.EightTriple

/-! Remove the trailing coefficients of the two series and normalize
the two survivors. Their weights are independent through degree five. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel} {x : A.carrier} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

private theorem expand_unit {u z : A.carrier} (t : A.carrier) (i : ℕ)
    (hk : u^2*z = 0) : (1+t*u)^i*z = z + i*t*(u*z) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,ih,Nat.cast_succ]
    linear_combination (i:A.carrier)*t^2*hk

private theorem unit (hx : x ∈ maximal A) (u : A.carrier) : IsUnit (1+u*x) := by
  apply unit_of_close (A := A) isUnit_one
  simpa using (maximal A).neg_mem (Ideal.mul_mem_left _ u hx)

set_option maxHeartbeats 650000 in
theorem Cubic.move (hf : Cubic A a b c d) (hn : maximal A^6 = ⊥) (s t : ℂ) :
    Cubic A a b (c+(2*t-3*s)*a) (d+(3*t-4*s)*b) := by
  obtain ⟨x,y,h,he⟩ := hf
  obtain ⟨hx,hy⟩ := h.vanish (e := 5) hn
  let u := φ s
  let v := φ t
  let U := 1+u*x
  let V := 1+v*x
  have e1 : x^2*(x^3*y) = 0 := by linear_combination hy
  have e2 : x^2*x^4 = 0 := by linear_combination hx
  have e4 : x^2*x^5 = 0 := by linear_combination x*hx
  have e5 : x^2*y^3 = 0 := by
    linear_combination x^2*he + φ a*hy + (φ b+φ c*y+φ d*x)*hx
  have huv : (U*x)^3*(V*y) = x^3*y+(3*u+v)*x^4*y := by
    rw [show (U*x)^3*(V*y) = V*(U^3*(x^3*y)) by ring]
    have h3 : U^3*(x^3*y) = x^3*y+3*u*(x*(x^3*y)) := by
      simpa [U] using expand_unit u 3 e1
    rw [h3]
    unfold V
    linear_combination 3*u*v*hy
  have hu4 : (U*x)^4 = x^4+4*u*x^5 := by
    rw [mul_pow]
    simpa [U,← pow_succ'] using expand_unit u 4 e2
  have hu5 : (U*x)^5 = x^5 := by
    rw [mul_pow]
    simpa [U,← pow_succ',hx] using expand_unit u 5 e4
  have hv4 : (U*x)^4*(V*y) = x^4*y := by
    rw [hu4];unfold V
    linear_combination (v+4*u+4*u*v*x)*hy
  have hv3 : (V*y)^3 = y^3+3*v*(x*y^3) := by
    rw [mul_pow]
    simpa [V] using expand_unit v 3 e5
  refine ⟨U*x,V*y,(h.swap.scale (unit h.left u)).swap.scale (unit h.left v),?_⟩
  rw [hv3,mul_assoc (φ a),huv,mul_assoc _ ((U*x)^4) (V*y),hv4,hu4,hu5]
  simp only [map_mul,map_add,map_sub,map_ofNat]
  unfold u v
  linear_combination (1+3*φ t*x)*he + 3*φ t*(φ c*hy + φ d*hx)

theorem Cubic.scale (hf : Cubic A a b c d) {s t p q r w : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (ha : t^2*a = s^3*p) (hb : t^3*b = s^4*q) (hc : t^2*c = s^4*r)
    (hd : t^3*d = s^5*w) : Cubic A p q r w := by
  obtain ⟨x,y,h,he⟩ := hf
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)
  have h1 := congrArg φ ha
  have h2 := congrArg φ hb
  have h3 := congrArg φ hc
  have h4 := congrArg φ hd
  simp only [map_mul,map_pow] at h1 h2 h3 h4
  refine ⟨_,_,hg,?_⟩
  linear_combination (φ t)^3*he + φ t*x^3*y*h1 + x^4*h2 + φ t*x^4*y*h3 + x^5*h4

private theorem solve (a c : ℂ) : ∃ u : ℂ, a = 0 ∨ c+u*a = 0 := by
  by_cases ha : a = 0
  · exact ⟨0,.inl ha⟩
  exact ⟨-c/a,.inr (by rw [div_mul_cancel₀ _ ha,add_neg_cancel])⟩

theorem Cubic.normal (hf : Cubic A a b c d) (hn : maximal A^6 = ⊥) :
    ∃ i j k l, Bit i ∧ Bit j ∧ Bit k ∧ Bit l ∧ Cubic A i j k l := by
  obtain ⟨u,hu⟩ := solve a c
  obtain ⟨v,hv⟩ := solve b d
  have h := hf.move hn (2*v-3*u) (3*v-4*u)
  rw [show 2*(3*v-4*u)-3*(2*v-3*u) = u by ring,
    show 3*(3*v-4*u)-4*(2*v-3*u) = v by ring] at h
  rcases hu with ha|ha <;> rcases hv with hb|hb
  · rw [ha,hb] at h
    obtain ⟨s,t,p,q,hs,ht,hp,hq,h1,h2⟩ := weights (c+u*0) (d+v*0) (by decide : 2*5 ≠ 4*3)
    exact ⟨0,0,p,q,.inl rfl,.inl rfl,hp,hq,h.scale hs ht (by simp) (by simp) h1 h2⟩
  · rw [hb,ha] at h
    obtain ⟨s,t,p,q,hs,ht,hp,hq,h1,h2⟩ := weights (c+u*0) b (by decide : 2*4 ≠ 4*3)
    exact ⟨0,q,p,0,.inl rfl,hq,hp,.inl rfl,h.scale hs ht (by simp) h2 h1 (by simp)⟩
  · rw [ha,hb] at h
    obtain ⟨s,t,p,q,hs,ht,hp,hq,h1,h2⟩ := weights a (d+v*0) (by decide : 2*5 ≠ 3*3)
    exact ⟨p,0,0,q,hp,.inl rfl,.inl rfl,hq,h.scale hs ht h1 (by simp) (by simp) h2⟩
  rw [ha,hb] at h
  obtain ⟨s,t,p,q,hs,ht,hp,hq,h1,h2⟩ := weights a b (by decide : 2*4 ≠ 3*3)
  exact ⟨p,q,0,0,hp,hq,.inl rfl,.inl rfl,h.scale hs ht h1 h2 (by simp) (by simp)⟩

end HilbertModality.Binary.Eight
