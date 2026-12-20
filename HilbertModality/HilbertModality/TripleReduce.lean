import HilbertModality.TripleTable

/-! Put the binary cubic in the transverse variables into four possible forms. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {e : ℕ} {a b c d u v w : ℂ}

def Bit (v : ℂ) : Prop := v = 0 ∨ v = 1

theorem scale_bit (s : ℂ) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ, t ≠ 0 ∧ Bit (t^n*s) := by
  by_cases h : s = 0
  · exact ⟨1,one_ne_zero,Or.inl (by simp [h])⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq s⁻¹ hn
  exact ⟨t,fun hz ↦ inv_ne_zero h (ht.symm.trans (by rw [hz,zero_pow hn.ne'])),
    Or.inr (by rw [ht,inv_mul_cancel₀ h])⟩

open Polynomial in
private theorem null (ha : a ≠ 0) (b c d : ℂ) :
    ∃ t : ℂ, d+3*t*c+3*t^2*b+t^3*a = 0 := by
  let p : Polynomial ℂ := C d + C (3*c)*Polynomial.X + C (3*b)*Polynomial.X^2 +
    C a*Polynomial.X^3
  have hd : p.degree ≠ 0 := by
    intro h
    have h3 : p.coeff 3 = 0 := coeff_eq_zero_of_degree_lt (by rw [h];norm_num)
    simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h3
    norm_num at h3
    exact ha h3
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hd
  simp only [IsRoot,p,eval_add,eval_mul,eval_C,eval_pow,eval_X] at ht
  exact ⟨t,by linear_combination ht⟩

/-- Any condition on binary cubic coefficients stable under the three elementary
changes of variables admits a representative with only two binary choices. -/
theorem reduce_binary_cubic (P : ℂ → ℂ → ℂ → ℂ → Prop)
    (flip : ∀ {a b c d}, P a b c d → P d c b a)
    (scale : ∀ {a b c d}, P a b c d → ∀ {t : ℂ}, t ≠ 0 → P (t^3*a) (t^2*b) (t*c) d)
    (mix : ∀ {a b c d}, P a b c d → ∀ t : ℂ,
      P (a+3*t*b+3*t^2*c+t^3*d) (b+2*t*c+t^2*d) (c+t*d) d)
    (h : P a b c d) : ∃ i k, Bit i ∧ Bit k ∧ P i 0 k 0 := by
  have diag {l m : ℂ} (hm : P l 0 m 0) : ∃ i k, Bit i ∧ Bit k ∧ P i 0 k 0 := by
    obtain ⟨t,ht,ha⟩ := scale_bit l (by decide : 0 < 3)
    obtain ⟨r,hr,hc⟩ := scale_bit (t*m) (by decide : 0 < 2)
    have hg := flip (scale (flip (scale hm ht)) hr)
    simp only [mul_zero] at hg
    exact ⟨_,_,ha,hc,hg⟩
  have reduce {a b c} (hf : P a b c 0) : ∃ i k, Bit i ∧ Bit k ∧ P i 0 k 0 := by
    by_cases hc : c = 0
    · subst c
      by_cases hb : b = 0
      · subst b
        exact diag hf
      have hg := flip (mix hf (-a/(3*b)))
      have h0 : a + 3*(-a/(3*b))*b = 0 := by field_simp;ring
      simp only [mul_zero,add_zero,h0] at hg
      exact diag hg
    have hg := mix hf (-b/(2*c))
    have h0 : b + 2*(-b/(2*c))*c = 0 := by field_simp;ring
    simp only [mul_zero,add_zero,h0] at hg
    exact diag hg
  by_cases ha : a = 0
  · subst a
    exact reduce (flip h)
  obtain ⟨t,ht⟩ := null ha b c d
  have hg := mix (flip h) t
  rw [ht] at hg
  exact reduce (flip hg)

def Reduced (A : LocalModel) (e : ℕ) : Prop :=
  ∃ a c u v w, Bit a ∧ Bit c ∧ Has A e a 0 c 0 u v w

theorem Has.reduce (h : Has A e a b c d u v w) : Reduced A e := by
  let P := fun a b c d ↦ ∃ u v w, Has A e a b c d u v w
  suffices h' : ∃ i k, Bit i ∧ Bit k ∧ P i 0 k 0 by
    obtain ⟨i,k,hi,hk,u,v,w,hg⟩ := h'
    exact ⟨_,_,_,_,_,hi,hk,hg⟩
  refine reduce_binary_cubic P ?_ ?_ ?_ (a := a) (b := b) (c := c) (d := d) ⟨_,_,_,h⟩
  · rintro _ _ _ _ ⟨u,v,w,hg⟩
    exact ⟨_,_,_,hg.flip⟩
  · rintro _ _ _ _ ⟨u,v,w,hg⟩ _ ht
    exact ⟨_,_,_,hg.scale ht⟩
  · rintro _ _ _ _ ⟨u,v,w,hg⟩ t
    exact ⟨_,_,_,hg.mix t⟩

end HilbertModality.Ternary
