import HilbertModality.TenMove

/-! Reducing the four terminal coefficients to two disjoint pairs. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ} {c d l m : ℂ}

theorem Raw.reduce (h : Raw A n c d l m) :
    (∃ c m, Raw A n c 0 0 m) ∨ (∃ d l, Raw A n 0 d l 0) := by
  by_cases hm : m = 0
  · subst m
    by_cases hd : d = 0
    · subst d
      by_cases hl : l = 0
      · exact .inl ⟨c,0,by simpa [hl] using h⟩
      right
      exact ⟨0,l,by simpa [div_mul_cancel₀ _ hl] using h.mix (-c/l)⟩
    have ht : (n+4:ℂ) ≠ 0 := by exact_mod_cast (by omega : n+4 ≠ 0)
    let u := c/((n+4:ℂ)*d)
    have he : (n+4:ℂ)*u*d = c := by unfold u;field_simp;ring
    exact .inr ⟨d,l,by simpa [he] using h.move u 0⟩
  have ht : (n+3:ℂ) ≠ 0 := by exact_mod_cast (by omega : n+3 ≠ 0)
  let u := l/((n+3:ℂ)*m)
  have he : (n+3:ℂ)*u*m = l := by unfold u;field_simp;ring
  left
  have hh := (h.mix (-d/m)).move u 0
  rw [div_mul_cancel₀ _ hm,add_neg_cancel,he,sub_self] at hh
  exact ⟨_,_,hh⟩

def Square (A : LocalModel) (n p : ℕ) (c d l m : ℂ) : Prop :=
  ∃ x y z, Gen A x y z ∧ x*z = 0 ∧ y^2 = x^p ∧
    y*z = algebraMap ℂ A.carrier d*x^(n+3)+algebraMap ℂ A.carrier c*x^(n+2)*y ∧
    z^2 = algebraMap ℂ A.carrier m*x^(n+3)+algebraMap ℂ A.carrier l*x^(n+2)*y

theorem Raw.complete (h : Raw A n c d l m) :
    ∃ p a, 3 ≤ p ∧ p ≤ n+4 ∧ Square A n p c (a*d) (l/a) m := by
  obtain ⟨x,y,z,h,hy,hz⟩ := h
  obtain ⟨Y,p,a,hg,hp,hp',hY,ha,hh⟩ :=
    high_square h.cut h.gen h.xz (by omega) h.dir h.sq
  have h1 := silent h.dir h.xz hh
  have h2 : x^(n+2)*(Y-φ a*y) = 0 := by
    have ht : x^(n+2)*(Y-φ a*y) ∈ maximal A^(n+2+2) := by
      rw [pow_add];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) hh
    rw [show n+2+2 = n+3+1 by omega,h.cut] at ht
    exact ht
  refine ⟨p,a,hp,hp',x,Y,z,hg,h.xz,hY,?_,?_⟩
  · rw [map_mul]
    linear_combination h1 + φ a*hy - φ c*h2
  have hl : φ (l/a)*φ a = φ l := by rw [← map_mul,div_mul_cancel₀ _ ha]
  linear_combination hz - φ (l/a)*h2 - x^(n+2)*y*hl

end HilbertModality.Ternary.Ten
