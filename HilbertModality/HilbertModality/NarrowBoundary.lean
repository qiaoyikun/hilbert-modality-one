import HilbertModality.NarrowScaling

/-! Lifts across the two adjacent boundary cases. -/
noncomputable section
namespace HilbertModality.Narrow.Drop
open Module Ternary Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {b t r j : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUELongEdge) "φ" => algebraMap ℂ A.carrier
open TrivSqZeroExt
variable {l : Bool} {a p q : ℂ}

namespace Mixed
variable (h : Mixed A x y z b t r j l p q)
include h

theorem longEdge (hl : l = true) (hr : r+1 = b) (ht : b < t)
    (hD : Leibniz D) (hp : D p = 0) (hq : D q = (b-(t:ℂ))*a*q) :
    Lifts A D := by
  subst l
  have hj := h.inc
  have hi := h.nonzero
  let c : ℂ := if j = 1 then j*a else 0
  let f := -c/(4*p)
  have hc : φ c = -(4*φ p*φ f) := by
    rw [show c = -(4*p*f) by unfold f;field_simp,map_neg,map_mul,map_mul,map_ofNat]
  have h₁ : φ (j*a)*x^j*(x^r*y) = φ c*(x^b*y) := by
    rw [mul_assoc,← mul_assoc (x^j),← pow_add]
    by_cases he : j = 1
    · rw [show j+r = b by omega,show c = j*a from if_pos he]
    rw [product_shift h.cut (by omega),show c = 0 from if_neg he,map_zero,zero_mul,mul_zero]
  have h₂ : x^j*(x^b*y) = 0 := by
    rw [← mul_assoc,← pow_add,product_shift h.cut (by omega)]
  have h₃ : x^(t-r)*(x^r*y) = 0 := by
    rw [← mul_assoc,← pow_add,product_shift h.cut (by omega)]
  have h₄ := product_shift h.cut (by omega : b+1 ≤ t)
  have he := (Binary.unit_two A).mul h.del
  obtain ⟨F,hF⟩ := solve he (φ (j*a)*x^j + φ (f*q)*x^(t-r))
  refine h.scale (a := a) (g := 0) (f := f) (P := φ (f*q)*x^t) (F := F) hD ?_
    (shift_div _ (by omega)) (by ring) (by simp) ?_ ?_ hq
  · rw [map_zero,sub_zero,← he.dvd_mul_left,hF]
    exact dvd_add (shift_div _ hj) (shift_div _ (by omega))
  · rw [hc] at h₁
    apply he.mul_right_eq_zero.mp
    linear_combination x^r*y*hF + h₁ + φ (f*q)*h₃ + 4*φ f*h₂ +
      4*(φ p+x^j)*φ (f*q)*h₄
  rw [hF,hp,map_zero,sub_zero,add_sub_cancel_left, mul_assoc,← pow_add,
    show t-r+2*r = t+r by omega,pow_add,mul_assoc]

theorem shortEdge (hl : l = true) (hr : r+1 = t) (ht : t < b)
    (hD : Leibniz D) (hp : D p = 0) (hq : D q = (b-(t:ℂ))*a*q) :
    Lifts A D := by
  subst l
  have hj := h.inc
  have hi := h.regular
  have hn := h.active
  let c : ℂ := if j = 1 then j*a else 0
  let f := -c/((1+4*p)*q)
  have hc : φ c = -((1+4*φ p)*φ (f*q)) := by
    rw [show c = -((1+4*p)*(f*q)) by unfold f;field_simp;ring,
      map_neg,map_mul,map_add,map_one,map_mul,map_ofNat]
  have h₁ : φ (j*a)*x^j*x^(b+r) = φ c*x^(b+t) := by
    rw [mul_assoc,← pow_add]
    by_cases he : j = 1
    · rw [show j+(b+r) = b+t by omega,show c = j*a from if_pos he]
    rw [pow_eq_zero_of_le (by omega : b+t+1 ≤ j+(b+r)) h.xnil,show c = 0 from if_neg he,
      map_zero,zero_mul,mul_zero]
  have h₂ : x^j*x^(b+t) = 0 := by
    rw [← pow_add,pow_eq_zero_of_le (by omega : b+t+1 ≤ j+(b+t)) h.xnil]
  have h₃ : x^(b-r)*x^(b+r) = 0 := by
    rw [← pow_add,pow_eq_zero_of_le (by omega : b+t+1 ≤ b-r+(b+r)) h.xnil]
  have h₄ := pow_eq_zero_of_le (by omega : b+t+1 ≤ b+b) h.xnil
  obtain ⟨F,hF⟩ := solve h.disc (2*φ (j*a)*x^j - 2*φ f*x^(b-r))
  refine h.completeSquare (a := a) (g := 0) (f := f) (F := F) hD ?_ (by simp) ?_ ?_ hq
  · rw [map_zero,sub_zero,← h.disc.dvd_mul_left,hF]
    exact dvd_sub (shift_div _ hj) (shift_div _ (by omega))
  · rw [hc] at h₁
    apply h.disc.mul_right_eq_zero.mp
    rw [h₄,mul_zero,add_zero]
    linear_combination x^(b+r)*hF + 2*h₁ - 2*φ f*h₃ + 8*φ (f*q)*h₂
  rw [hF,hp,map_zero,add_zero,sub_mul,mul_assoc (2*φ f),← pow_add,
    show b-r+2*r = b+r by omega]
  ring
end Mixed
end HilbertModality.Narrow.Drop
