import HilbertModality.NarrowEndpointEquations

/-! Radial and transverse lifts, including the case of a zero weight. -/
noncomputable section
namespace HilbertModality.Narrow.Drop
open Module Ternary Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {k b t r j : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUEGeneral) "φ" => algebraMap ℂ A.carrier
open TrivSqZeroExt
variable {l : Bool} {a p q : ℂ}

theorem joint (p q α β : ℂ) (h : ∀ D : ℂ →+ ℂ, Leibniz D →
    α*D p+β*D q = 0 → Lifts A D) : OneDirection A := by
  intro D E hD hE
  by_cases hd : α*D p+β*D q = 0
  · exact ⟨1,0,.inl one_ne_zero,h _ (hD.linear hE _ _) (by simpa)⟩
  refine ⟨-(α*E p+β*E q),α*D p+β*D q,.inr hd,h _ (hD.linear hE _ _) ?_⟩
  simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  ring

theorem shift_div {R : Type} [CommRing R] {x : R} (d : R) (hk : 1 ≤ k) :
    x ∣ d*x^k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

namespace Mixed
variable (h : Mixed A x y z b t r j l p q)
include h

theorem regularLong (hr : b ≤ r) (hD : Leibniz D) (hp : D p = 0)
    (hq : D q = (if l then (b-(t:ℂ))*a else (b+2*(t:ℂ)-3*r)*a)*q) :
    Lifts A D := by
  have hu := (Binary.unit_two A).mul h.del
  obtain ⟨F,hF⟩ := solve hu (φ (j*a)*x^j)
  have hh : x ∣ F := hu.dvd_mul_left.mp (hF ▸ shift_div _ h.inc)
  refine h.scale (a := a) (f := 0) (g := 0) (P := 0) (F := F) hD
    (by rw [map_zero,sub_zero];exact hh) (dvd_zero _) (by simp) (fun _ ↦ rfl)
    ?_ (by rw [hF,hp];simp) (by cases l <;> simpa using hq)
  obtain ⟨v,hv⟩ := hh
  simp only [map_zero,mul_zero,zero_mul,add_zero]
  rw [hv,mul_comm x v,mul_assoc v,← pow_succ',mul_assoc,
    product_shift h.cut (by omega),mul_zero]

theorem completeSquare {f g : ℂ} {F : A.carrier} (hD : Leibniz D)
    (hs : x ∣ F-φ g) (hf : l = false → f = 0)
    (hu : F*x^(b+r)+2*φ f*x^(b+b)+2*φ (f*q)*x^(b+t) = 0)
    (hd : (1+4*(φ p+x^j))*F*x^(2*r) =
      2*(φ (j*a)*x^j+φ (D p))*x^(2*r)-2*φ f*x^(b+r))
    (hq : D q = (if l then (b-(t:ℂ))*a else (b+2*(t:ℂ)-3*r)*a-3*g)*q) :
    Lifts A D := by
  have he := Binary.unit_two A
  obtain ⟨P,hP⟩ := solve he (-(F*x^r+2*φ f*x^b))
  refine h.scale hD hs (P := P) (he.dvd_mul_left.mp ?_) ?_ hf ?_ ?_ hq
  · rw [hP]
    exact dvd_neg.mpr (dvd_add (shift_div _ h.lo) (shift_div _ (by have := h.first;omega)))
  · apply he.mul_left_cancel
    linear_combination x^b*hP - hu
  · linear_combination y*hP
  apply he.mul_left_cancel
  linear_combination hd - x^r*hP

theorem regularShort {g : ℂ} (hr : t ≤ r) (hD : Leibniz D)
    (hp : 2*D p = (1+4*p)*g) (hg : g = 0 ∨ t < r)
    (hq : D q = (if l then (b-(t:ℂ))*a else (b+2*(t:ℂ)-3*r)*a-3*g)*q) :
    Lifts A D := by
  obtain ⟨F,hF⟩ := solve h.disc (2*(φ (j*a)*x^j+φ (D p)))
  have hs : x ∣ F-φ g := by
    have hh := congrArg φ hp
    simp only [map_mul,map_add,map_ofNat,map_one] at hh
    apply h.disc.dvd_mul_left.mp
    rw [mul_sub,hF,show 2*(φ (j*a)*x^j+φ (D p))-(1+4*(φ p+x^j))*φ g =
      (2*φ (j*a)-4*φ g)*x^j by linear_combination hh]
    exact shift_div _ h.inc
  refine h.completeSquare (f := 0) hD hs (fun _ ↦ rfl) ?_ (by rw [hF];simp) hq
  simp only [map_zero,mul_zero,zero_mul,add_zero]
  rcases hg with hg|hg
  · rw [hg,map_zero,sub_zero] at hs
    obtain ⟨v,hv⟩ := hs
    rw [hv,mul_comm x v,mul_assoc,← pow_succ',
      pow_eq_zero_of_le (by omega : b+t+1 ≤ b+r+1) h.xnil,mul_zero]
  rw [pow_eq_zero_of_le (by omega : b+t+1 ≤ b+r) h.xnil,mul_zero]

theorem shear (hl : l = false) (hr : 2*r = t+1) : OneDirection A := by
  subst l
  have hb := h.first
  have ht := h.second
  have hr' := h.off
  have hp := h.nonzero
  have hq := h.active
  have hz : y*z = x^(b+t) := h.yz'
  have hw : z^2 = φ q*(x^b*y) := h.zz
  have he : x^(b-1)*y^2 = φ p*x^(b+t) := by
    rw [h.sq',mul_add,← mul_assoc,← pow_add,product_shift h.cut (by omega),
      zero_add,← mul_assoc,← pow_add,show b-1+2*r = b+t by omega,mul_add,← pow_add,
      pow_eq_zero_of_le (by have := h.inc;omega : b+t+1 ≤ b+t+j) h.xnil,add_zero,mul_comm]
  have hy : x^(b-1)*y*z = 0 := by
    rw [mul_assoc,hz,← pow_add,pow_eq_zero_of_le (by omega : b+t+1 ≤ b-1+(b+t)) h.xnil]
  apply oneParameter p
  intro D hD hd
  let g := D q/(2*q)
  let u := g/(q*p)
  have hg : D q = 2*g*q := by unfold g;field_simp;ring
  have hu : g = u*q*p := by unfold u;field_simp;ring
  refine h.toForm.lift (u := φ u*z) (v := 0) (w := φ g*z-φ u*φ q*(x^(b-1)*y))
    (a := 0) hD hb (fun i hi ↦ transverse (by rw [mul_left_comm,h.kill,mul_zero])
      (by omega)) ?_ (by simp) (by simp [hd]) ?_ ?_
  · rw [← show x*x^(b-1) = x^b by rw [← pow_succ',Nat.sub_add_cancel (by omega)]] at hw
    linear_combination φ g*h.kill + φ u*hw
  · simp only [dotEnd,Bool.false_eq_true,if_false,mul_zero,map_zero,zero_mul,add_zero]
    rw [hu,map_mul,map_mul]
    linear_combination φ u*φ q*φ p*hz - φ u*φ q*he
  rw [hg]
  simp only [dotEnd,End,Bool.not_false,if_true,map_ofNat,map_mul,mul_zero,map_zero,zero_mul,
    add_zero]
  linear_combination 2*φ g*hw - 2*φ u*φ q*hy
end Mixed
end HilbertModality.Narrow.Drop
