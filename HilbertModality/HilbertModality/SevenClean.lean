import HilbertModality.SevenForms

/-! A quadratic change removes the final coefficient when the preceding one survives. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d q : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

private theorem clean (h : Gen A x y) (hn : maximal A^(e+1) = ⊥) (hl : 5 ≤ e)
    (h1 : x^3*y = 0) (h2 : x*y^3 = 0) (hB : x*y^2 = φ b*x^(e-1)+φ c*x^e) (hb : b ≠ 0) :
    ∃ z, Gen A x z ∧ x^2*z = x^2*y ∧ z^3 = y^3 ∧ z^4 = y^4 ∧ x*z^2 = φ b*x^(e-1) := by
  let t := φ (-c/(2*b))
  have ht : 2*t*φ b = -φ c := by
    have he := congrArg φ (show 2*(-c/(2*b))*b = -c by field_simp; ring)
    simpa only [t,map_mul,map_neg,map_ofNat] using he
  have hp : x^2*y^2 = φ b*x^e := by
    rw [pow_two x,mul_assoc,hB,mul_add,mul_left_comm x (φ b),← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ e),mul_left_comm x (φ c),← pow_succ',
      (h.vanish hn).1,mul_zero,add_zero]
  have hu : IsUnit (1+t*x) := by
    apply unit_of_close (A := A) isUnit_one
    simpa using (maximal A).neg_mem (Ideal.mul_mem_left _ t h.left)
  have h3 : ((1+t*x)*y)^3 = y^3 := by
    linear_combination (3*t+3*t^2*x+t^3*x^2)*h2
  refine ⟨_,h.scale hu,?_,h3,?_,?_⟩
  · linear_combination t*h1
  · rw [pow_succ,h3]
    linear_combination t*y*h2
  · linear_combination hB + 2*t*hp + t^2*y*h1 + x^e*ht

theorem D.clean (h : D A e d b c) (hn : maximal A^(e+1) = ⊥) (hl : 5 ≤ e)
    (hb : b ≠ 0) : D A e d b 0 := by
  obtain ⟨x,y,h,h1,h2,hB⟩ := h
  have hz : x*y^3 = 0 := by rw [h2,mul_left_comm,← pow_succ',(h.vanish hn).1,mul_zero]
  obtain ⟨z,hg,ha,hz3,_,hz2⟩ := Seven.clean h hn hl h1 hz hB hb
  exact ⟨x,z,hg,by linear_combination x*ha + h1,hz3.trans h2,by simpa using hz2⟩

theorem O.clean (h : O A e a q b c) (hn : maximal A^(e+1) = ⊥) (hl : 5 ≤ e)
    (hb : b ≠ 0) : O A e a q b 0 := by
  obtain ⟨x,y,h,h1,h2,hq,hB⟩ := h
  obtain ⟨z,hg,ha,hz3,hz4,hz2⟩ := Seven.clean h hn hl (by linear_combination x*h1 + φ a*h2)
    h2 hB hb
  exact ⟨x,z,hg,by rw [ha,h1,hz3],by rw [hz3,h2],hz4.trans hq,by simpa using hz2⟩

end HilbertModality.Binary.Seven
