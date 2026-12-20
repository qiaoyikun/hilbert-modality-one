import HilbertModality.TenReduce

/-! The determinant for the only potentially resonant pair is 3p - 2e - 2. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ} {c d l m : ℂ}

variable {p : ℕ}

theorem Square.scale (h : Square A n p c d l m) (hp : p ≤ n+4)
    {s t C D L M : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hc : t*c = s^(2*(n+2))*C) (hd : t*d = s^(2*(n+3)-p)*D)
    (hl : t^2*l = s^(2*(n+2)+p)*L) (hm : t^2*m = s^(2*(n+3))*M) :
    Square A n p C D L M := by
  obtain ⟨x,y,z,h,hx,hy,h1,h2⟩ := h
  have hu := (isUnit_iff_ne_zero.mpr hs).map φ
  have hg := (((h.scale (hu.pow 2)).swap.scale (hu.pow p)).swap.flip.swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)).swap.flip
  have hC := congrArg φ hc
  have hD := congrArg φ hd
  have hL := congrArg φ hl
  have hM := congrArg φ hm
  simp only [map_mul,map_pow] at hC hD hL hM
  rw [pow_add] at hL
  have hD' : φ s^p*(φ t*φ d) = φ s^(2*(n+3))*φ D := by
    rw [hD,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : p ≤ 2*(n+3))]
  refine ⟨_,_,_,hg,?_,?_,?_,?_⟩
  · linear_combination (φ s)^2*φ t*hx
  · rw [mul_pow,mul_pow,hy,← pow_mul,← pow_mul,mul_comm p 2]
  · rw [mul_pow _ x,mul_pow _ x,← pow_mul,← pow_mul]
    linear_combination (φ s)^p*φ t*h1 + x^(n+3)*hD' + (φ s)^p*x^(n+2)*y*hC
  · rw [mul_pow _ x,mul_pow _ x,← pow_mul,← pow_mul]
    linear_combination (φ t)^2*h2 + x^(n+3)*hM + x^(n+2)*y*hL

theorem Raw.normal (h : Raw A n c d l m) (hn : (n+2)%3 ≠ 1) :
    ∃ p c d l m, 3 ≤ p ∧ p ≤ n+4 ∧ Bit c ∧ Bit d ∧ Bit l ∧ Bit m ∧
      Square A n p c d l m := by
  rcases h.reduce with ⟨c,m,h⟩|⟨d,l,h⟩
  · obtain ⟨p,a,hp,hu,hf⟩ := h.complete
    rw [mul_zero,zero_div] at hf
    obtain ⟨s,t,C,M,hs,ht,hC,hM,h1,h2⟩ := weights c m
      (show 1*(2*(n+3)) ≠ 2*(n+2)*2 by omega)
    simp only [pow_one] at h1
    exact ⟨p,C,0,0,M,hp,hu,hC,.inl rfl,.inl rfl,hM,
      hf.scale hu hs ht h1 (by simp) (by simp) h2⟩
  obtain ⟨p,a,hp,hu,hf⟩ := h.complete
  obtain ⟨s,t,D,L,hs,ht,hD,hL,h1,h2⟩ := weights (a*d) (l/a)
    (show 1*(2*(n+2)+p) ≠ (2*(n+3)-p)*2 by omega)
  simp only [pow_one] at h1
  exact ⟨p,0,D,L,0,hp,hu,.inl rfl,hD,hL,.inl rfl,
    hf.scale hu hs ht (by simp) h1 h2 (by simp)⟩

end HilbertModality.Ternary.Ten
