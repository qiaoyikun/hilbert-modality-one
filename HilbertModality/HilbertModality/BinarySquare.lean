import HilbertModality.BinaryLeading

/-! Completing the square one degree at a time. The unit multiplying the first
surviving pure power can be absorbed into the second generator. -/
noncomputable section
namespace HilbertModality.Binary

variable {A : LocalModel} {x y : A.carrier} {e : ℕ}

private theorem improve (h : Gen A x y) (j : ℕ) {p : A.carrier}
    (hp : p ∈ maximal A) (he : x^(j+1)*p = y^2) :
    ∃ z u, Gen A x z ∧ x^(j+2)*u = z^2 := by
  obtain ⟨a,b,rfl⟩ := h.write p hp
  obtain ⟨c,hc⟩ := (unit_two A).exists_right_inv
  let t := b*c
  have ht : b = 2*t := by
    unfold t
    linear_combination -b * hc
  refine ⟨_,a+t^2*x^j,h.shear (t*x^j),?_⟩
  rw [ht] at he
  simp only [pow_succ] at he ⊢
  linear_combination he

private theorem normalize (hn : maximal A ^ (e+1) = ⊥) (hx : x^(e+1) = 0)
    (s j : ℕ) (hs : e ≤ s+j) (h : Gen A x y) {p : A.carrier}
    (hp : p ∈ maximal A) (he : x^(j+1)*p = y^2) :
    ∃ (z : A.carrier) (k : ℕ), Gen A x z ∧ k ≤ e+1 ∧ z^2 = x^k := by
  induction s generalizing j y p with
  | zero =>
    have hz : x^(j+1) = 0 := pow_eq_zero_of_le (by omega : e+1 ≤ j+1) hx
    exact ⟨y,e+1,h,le_rfl,by rw [← he,hz,zero_mul,hx]⟩
  | succ s ih =>
    by_cases hj : e ≤ j
    · have hz : x^(j+1) = 0 := pow_eq_zero_of_le (by omega : e+1 ≤ j+1) hx
      exact ⟨y,e+1,h,le_rfl,by rw [← he,hz,zero_mul,hx]⟩
    obtain ⟨z,u,hg,hz⟩ := improve h j hp he
    by_cases hu : IsUnit u
    · obtain ⟨r,hr,hr'⟩ := unit_root hn hu
      obtain ⟨d,hd⟩ := hr.exists_right_inv
      have hd' : IsUnit d := isUnit_of_mul_eq_one d r (by rw [mul_comm,hd])
      refine ⟨_,j+2,hg.scale hd',by omega,?_⟩
      rw [mul_pow,← hz,← hr',mul_left_comm,← mul_pow,mul_comm d r,hd,one_pow,mul_one]
    · exact ih (j+1) (by omega) hg hu hz

/-- The quadratic relation in a binary algebra with h₂ = 2 can be made a pure power. -/
theorem square_form {L : HF} (ha : HasHilbert A (1::2::2::L)) :
    ∃ (x y : A.carrier) (k : ℕ), Gen A x y ∧ k ≤ lastDegree (1::2::2::L)+1 ∧ y^2 = x^k := by
  obtain ⟨x,y,h,p,hp,he⟩ := initial ha
  let e := lastDegree (1::2::2::L)
  have hx : x^(e+1) = 0 := by
    have h' : x^(e+1) ∈ maximal A ^ (e+1) := Ideal.pow_mem_pow h.left _
    rw [show maximal A ^ (e+1) = ⊥ from ha.2.2.1] at h'
    exact h'
  exact ⟨x,normalize ha.2.2.1 hx e 0 le_rfl h hp (by simpa using he)⟩

end HilbertModality.Binary
