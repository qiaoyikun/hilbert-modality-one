import HilbertModality.TenSplitMove

/-! Independent rescalings of the two chains. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ} {c l m : ℂ} {b : ℂ}

theorem Split.scale (h : Split A n b c l m) {s t B C L M : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hb : s*b = t^(n+3)*B) (hc : t*c = s^(n+3)*C)
    (hl : l = t^(n+3)*L) (hm : m = s^(n+3)*M) : Split A n B C L M := by
  obtain ⟨x,y,z,h,h0,h1,h2,h3⟩ := h
  have hg := ((h.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)).swap
  have hB := congrArg φ hb
  have hC := congrArg φ hc
  have hL := congrArg φ hl
  have hM := congrArg φ hm
  simp only [map_mul,map_pow] at hB hC hL hM
  refine ⟨_,_,_,hg,?_,?_,?_,?_⟩
  · linear_combination φ s*φ t*h0
  · rw [mul_pow]
    linear_combination φ s*h1 + y^(n+3)*hB
  · rw [mul_pow]
    linear_combination φ t*h2 + x^(n+3)*hC
  · rw [mul_pow,mul_pow]
    linear_combination h3 + x^(n+3)*hM + y^(n+3)*hL

private theorem reverse {t u r a : ℂ} (ht : t ≠ 0) (hr : r ≠ 0) (hu : Bit u)
    (h : t*a⁻¹ = r*u) : r*a = t*u := by
  rcases hu with rfl|rfl
  · rw [mul_zero] at h ⊢
    have ha := (mul_eq_zero.mp h).resolve_left ht
    rw [inv_eq_zero.mp ha,mul_zero]
  rw [mul_one] at h ⊢
  by_cases ha : a = 0
  · exact (hr (by simpa [ha] using h.symm)).elim
  rw [← h,mul_assoc,inv_mul_cancel₀ ha,mul_one]

theorem Split.reduce (h : Split A n b c l m) (hn : maximal A^(n+3+1) = ⊥) :
    ∃ b c, (b = 0 ∨ l = 0) ∧ (c = 0 ∨ m = 0) ∧ Split A n b c l m := by
  have half {b c l m} (hh : Split A n b c l m) :
      ∃ b, (b = 0 ∨ l = 0) ∧ Split A n b c l m := by
    by_cases hl : l = 0
    · exact ⟨b,.inr hl,hh⟩
    exact ⟨0,.inl rfl,by simpa [div_mul_cancel₀ _ hl] using hh.move hn (-b/l)⟩
  obtain ⟨b,hb,h⟩ := half h
  obtain ⟨c,hc,h⟩ := half h.swap
  exact ⟨b,c,hb,hc,h.swap⟩

theorem Split.normal (h : Split A n b c l m) (hn : maximal A^(n+3+1) = ⊥) :
    ∃ b c l m, Bit b ∧ Bit c ∧ Bit l ∧ Bit m ∧ Split A n b c l m := by
  obtain ⟨b,c,hb,hc,h⟩ := h.reduce hn
  have ht : 0 < (n+3)*(n+3) := Nat.mul_pos (by omega) (by omega)
  have aux {c l} (h : Split A n 0 c l 0) :
      ∃ c l, Bit c ∧ Bit l ∧ Split A n 0 c l 0 := by
    obtain ⟨s,t,C,L,hs,ht',hC,hL,h1,h2⟩ := weights c l⁻¹
      (show 1*0 ≠ (n+3)*(n+3) by omega)
    rw [pow_one] at h1
    rw [pow_zero,one_mul] at h2
    have he := reverse (pow_ne_zero _ ht') one_ne_zero hL (show t^(n+3)*l⁻¹ = 1*L by simpa using h2)
    rw [one_mul] at he
    exact ⟨_,_,hC,hL,h.scale hs ht' (by simp) h1 he (by simp)⟩
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  · obtain ⟨s,t,L,M,hs,ht',hL,hM,h1,h2⟩ := weights l⁻¹ m
      (show (n+3)*(n+3) ≠ 0*0 by omega)
    rw [pow_zero,one_mul] at h1 h2
    have he := reverse (pow_ne_zero _ ht') one_ne_zero hL
      (show t^(n+3)*l⁻¹ = 1*L by simpa using h1)
    rw [one_mul] at he
    exact ⟨0,0,L,M,.inl rfl,.inl rfl,hL,hM,h.scale hs ht' (by simp) (by simp) he h2⟩
  · obtain ⟨c,l,hc,hl,h⟩ := aux h
    exact ⟨_,_,_,_,.inl rfl,hc,hl,.inl rfl,h⟩
  · obtain ⟨b,m,hb,hm,h⟩ := aux h.swap
    exact ⟨_,_,_,_,hb,.inl rfl,.inl rfl,hm,h.swap⟩
  have hgt := Nat.mul_le_mul (by omega : 3 ≤ n+3) (by omega : 3 ≤ n+3)
  obtain ⟨s,t,B,C,hs,ht',hB,hC,h1,h2⟩ := weights b⁻¹ c
    (show (n+3)*(n+3) ≠ 1*1 by omega)
  rw [pow_one] at h1 h2
  exact ⟨B,C,0,0,hB,hC,.inl rfl,.inl rfl,
    h.scale hs ht' (reverse (pow_ne_zero _ ht') hs hB h1) h2 (by simp) (by simp)⟩

end HilbertModality.Ternary.Ten
