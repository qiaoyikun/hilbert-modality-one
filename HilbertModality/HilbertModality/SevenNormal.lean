import HilbertModality.SevenScale
import HilbertModality.SevenClean

/-! Finite coefficient sets in all nonresonant degrees. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

def Normal (A : LocalModel) (e : ℕ) : Prop :=
  (∃ b c, Bit b ∧ Bit c ∧ R A e b c) ∨
  (∃ d b c, Bit d ∧ Bit b ∧ Bit c ∧ D A e d b c) ∨
  ∃ a q b c, Bit a ∧ Bit q ∧ Bit b ∧ Bit c ∧ O A e a q b c

theorem normal (h : Frame A e x y) (he : e ≠ 6) : Normal A e := by
  have hl := h.len
  rcases h.forms with ⟨b,c,hf⟩|⟨d,b,c,hf⟩|⟨a,q,b,c,rfl,hf⟩
  · obtain ⟨s,t,u,v,hs,ht,hu,hv,h1,h2⟩ := weights b c
      (show 3*e ≠ (e-1)*3 by omega)
    exact .inl ⟨u,v,hu,hv,hf.scale hs ht h1 h2⟩
  · right;left
    by_cases hb : b = 0
    · subst b
      obtain ⟨s,t,w,v,hs,ht,hw,hv,h1,h2⟩ := weights d c
        (show 3*(e-1) ≠ e*2 by omega)
      exact ⟨w,0,v,hw,.inl rfl,hv,hf.scale hl hs ht h1 (by simp) h2⟩
    obtain ⟨s,t,w,u,hs,ht,hw,hu,h1,h2⟩ := weights d b
      (show 3*(e-2) ≠ e*2 by omega)
    exact ⟨w,u,0,hw,hu,.inl rfl,(hf.clean h.cut hl hb).scale hl hs ht h1 h2 (by simp)⟩
  right;right
  by_cases ha : a = 0
  · subst a
    rw [zero_mul] at hf
    obtain ⟨s,t,r,v,hs,ht,hr,hv,h1,h2⟩ := weights q c (show 4*(e-1) ≠ e*2 by omega)
    exact ⟨0,r,0,v,.inl rfl,hr,.inl rfl,hv,hf.scale hl hs ht (by simp) h1 (by simp) h2⟩
  have aux {s t w : ℂ} (ht : t ≠ 0) (hw : Bit w) (hw' : t^2*a⁻¹ = s^2*w) :
      s^2*a = t^2*1 := by
    rcases hw with rfl|rfl
    · exact (mul_ne_zero (pow_ne_zero 2 ht) (inv_ne_zero ha) (hw'.trans (mul_zero _))).elim
    rw [mul_one] at hw'
    rw [← hw',mul_assoc,inv_mul_cancel₀ ha]
  by_cases hq : q = 0
  · subst q
    rw [mul_zero] at hf
    obtain ⟨s,t,w,v,hs,ht,hw,hv,h1,h2⟩ := weights a⁻¹ c (show 2*(e-1) ≠ 2*2 by omega)
    exact ⟨1,0,0,v,.inr rfl,.inl rfl,.inl rfl,hv,
      hf.scale hl hs ht (aux ht hw h1) (by simp) (by simp) h2⟩
  obtain ⟨s,t,w,r,hs,ht,hw,hr,h1,h2⟩ := weights a⁻¹ q (show 2*e ≠ 2*4 by omega)
  have h3 := aux ht hw h1
  have h4 : t^2*(a*q) = s^(e-2)*r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    rw [← mul_assoc (s^2) (s^(e-2)),← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ e),← h2]
    linear_combination t^2*q*h3
  exact ⟨1,r,r,0,.inr rfl,hr,hr,.inl rfl,
    (hf.clean h.cut hl (mul_ne_zero ha hq)).scale hl hs ht h3 h2 h4 (by simp)⟩

end HilbertModality.Binary.Seven
