import HilbertModality.NarrowDifferentials

/-! Linearized endpoint equations when both parameters are active. -/
noncomputable section
namespace HilbertModality.Narrow.Drop
open Module Ternary Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {k b t r j : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUEMixed) "φ" => algebraMap ℂ A.carrier
open TrivSqZeroExt
variable {l : Bool} {a p q : ℂ} {u : A.carrier}

structure Mixed (A : LocalModel) (x y z : A.carrier) (b t r j : ℕ)
    (l : Bool) (p q : ℂ) : Prop extends Form A x y z b t r (2*r+j) l 1 p q where
  first : 2 ≤ b
  second : 2 ≤ t
  last : 2*r ≤ b+t
  inc : 1 ≤ j
  nonzero : p ≠ 0
  regular : 1+4*p ≠ 0
  active : q ≠ 0

theorem pow_shift {R : Type} [CommRing R] {x y : R} (h : x*y = 0) (hk : 1 ≤ k) :
    x^k*y = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ,mul_assoc,h,mul_zero]

theorem product_shift {R : Type} [CommRing R] {x y : R} (h : x^b*y = 0) (hk : b ≤ k) :
    x^k*y = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add,mul_assoc,h,mul_zero]

theorem plusUnit (ha : a ≠ 0) (hu : u ∈ maximal A) : IsUnit (φ a+u) := by
  have he := (isUnit_iff_ne_zero.mpr ha).map φ
  apply Binary.unit_of_close he
  rw [sub_add_cancel_left]
  exact (maximal A).neg_mem hu

theorem solve {R : Type} [CommRing R] {U : R} (hu : IsUnit U) (a : R) :
    ∃ F, U*F = a := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  exact ⟨v*a,by rw [← mul_assoc,hv,one_mul]⟩

namespace Mixed
variable (h : Mixed A x y z b t r j l p q)
include h

theorem del : IsUnit (φ p+x^j) :=
  plusUnit h.nonzero (Ideal.pow_mem_of_mem _ h.gen.left j h.inc)

theorem disc : IsUnit (1+4*(φ p+x^j)) := by
  have hm : 4*x^j ∈ maximal A :=
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ h.gen.left j h.inc)
  simpa only [map_add,map_one,map_mul,map_ofNat,mul_add,add_assoc] using plusUnit h.regular hm

theorem sq' : y^2 = x^r*y + x^(2*r)*(φ p+x^j) := by
  rw [h.sq,pow_add];ring

theorem yz' : y*z = End l x y b (b+t) := by rw [h.yz,map_one,one_mul]

theorem zkill : x^b*z = 0 := pow_shift h.kill (by have := h.first;omega)

theorem ykill : x^(b+t)*y = 0 := product_shift h.cut (by have := h.second;omega)

theorem annihilates : x^b*y*y = 0 := by
  have he : y^2*z = 0 := by
    rw [h.sq',add_mul,mul_comm (x^r),mul_assoc,pow_shift h.kill h.lo,mul_zero,
      mul_right_comm _ (φ p+x^j),pow_shift h.kill (by have := h.lo;omega),zero_mul,add_zero]
  have hv := h.yz'
  have hw := h.zz
  cases l
  · have hv' : y*z = x^(b+t) := hv
    have hw' : z^2 = φ q*(x^b*y) := hw
    apply ((isUnit_iff_ne_zero.mpr h.active).map φ).mul_right_eq_zero.mp
    rw [← mul_assoc,← hw',sq,mul_assoc,mul_comm z y,hv',mul_comm]
    exact pow_shift h.kill (by have := h.first;omega)
  have hv' : y*z = x^b*y := hv
  rw [← hv',mul_right_comm,← sq,he]

theorem order : t < 2*r := by
  have he := h.annihilates
  rw [mul_assoc,← sq,h.sq',mul_add,← mul_assoc,← pow_add,
    product_shift h.cut (by have := h.lo;omega : b+1 ≤ b+r),zero_add,
    ← mul_assoc,← pow_add] at he
  have hf := h.del.mul_left_eq_zero.mp he
  by_contra hh
  exact h.top (pow_eq_zero_of_le (by omega : b+2*r ≤ b+t) hf)

theorem off : 2 ≤ r := by have := h.order;have := h.second;omega

theorem binary {a f : ℂ} {P F : A.carrier}
    (hf : l = false → f = 0)
    (hc : (F*x^r+2*P+2*φ f*x^b)*y = 0)
    (hd : (2*(φ p+x^j)*F-φ (j*a)*x^j-φ (D p))*x^(2*r) = P*x^r) :
    let v := (φ (r*a)+F)*y + P + φ f*z
    2*y*v = x^r*v+φ (r*a)*x^r*y+φ (((2*r+j : ℕ):ℂ)*a)*x^(2*r+j)+
      (φ p*(φ (2*(r:ℂ)*a)*x^(2*r))+φ (D p)*x^(2*r)) := by
  have he : φ f*(y*z) = φ f*(x^b*y) := by
    rw [h.yz']
    cases l
    · rw [hf rfl,map_zero,zero_mul,zero_mul]
    rfl
  have hz := pow_shift h.kill h.lo
  dsimp only
  rw [pow_add]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,map_add,map_mul,map_natCast,
    map_ofNat] at hd ⊢
  linear_combination 2*((r:A.carrier)*φ a+F)*h.sq' + hc + hd + 2*he - φ f*hz

theorem scaleEnds' {F P : A.carrier} {f g a : ℂ} (hs : x ∣ F-φ g)
    (ht : x ∣ P) (hu : x^b*P = φ (f*q)*x^(b+t)) :
    let v := (φ (r*a)+F)*y + P + φ f*z
    x^(b+1)*v = 0 ∧
    x^b*v = φ (r*a+g)*(x^b*y)+φ (f*q)*x^(b+t) ∧
    v*z = φ (r*a+g)*(y*z)+φ f*z^2 := by
  obtain ⟨u,hu'⟩ := hs
  obtain ⟨w,hw⟩ := ht
  let v := (φ (r*a)+F)*y + P + φ f*z
  have hv : x^b*v = φ (r*a+g)*(x^b*y)+φ (f*q)*x^(b+t) := by
    unfold v
    rw [map_add]
    have hh := h.cut
    rw [pow_succ] at hh
    linear_combination x^b*y*hu' + hu + φ f*h.zkill + u*hh
  refine ⟨?_,hv,?_⟩
  · change x^(b+1)*v = 0
    rw [pow_succ',mul_assoc,hv]
    have hh := h.cut
    have he := h.xnil
    rw [pow_succ'] at hh he
    linear_combination φ (r*a+g)*hh + φ (f*q)*he
  dsimp only
  rw [map_add]
  linear_combination y*z*hu' + z*hw + (y*u+w)*h.kill

theorem scale {a f g : ℂ} {P F : A.carrier} (hD : Leibniz D)
    (hs : x ∣ F-φ g) (ht : x ∣ P) (hu : x^b*P = φ (f*q)*x^(b+t))
    (hf : l = false → f = 0)
    (hc : (F*x^r+2*P+2*φ f*x^b)*y = 0)
    (hd : (2*(φ p+x^j)*F-φ (j*a)*x^j-φ (D p))*x^(2*r) = P*x^r)
    (hq : D q = (if l then (b-(t:ℂ))*a else (b+2*(t:ℂ)-3*r)*a-3*g)*q) :
    Lifts A D := by
  let d : ℂ := if l then b*a else (b+(t:ℂ)-r)*a-g
  let v := (φ (r*a)+F)*y + P + φ f*z
  obtain ⟨hcut,hR,hz⟩ := h.scaleEnds' (a := a) hs ht hu
  refine h.toForm.lift (u := φ a*x) (v := v) (w := φ d*z) hD h.first
    (fun i _ ↦ radial x a i) ?_ hcut (h.binary hf hc hd) ?_ ?_
  · linear_combination (φ d+φ a)*h.kill
  · unfold v
    rw [map_one,one_mul,hz,← mul_assoc,mul_comm y,mul_assoc,h.yz']
    cases l
    · simp only [dotEnd,End,Bool.false_eq_true,if_false,hf rfl,map_zero,zero_mul,
        add_zero,d,Nat.cast_add,map_add,map_sub,map_mul]
      ring
    simp only [dotEnd,End,if_true,d,hR]
    simp only [h.zz,End,Bool.not_true,Bool.false_eq_true,if_false,
      map_add,map_mul]
    ring
  unfold v
  rw [show 2*z*(φ d*z) = 2*φ d*z^2 by ring,h.zz,hq]
  cases l
  · simp only [dotEnd,End,Bool.not_false,if_true,hR]
    simp only [Bool.false_eq_true,if_false,d,
      hf rfl,zero_mul,map_zero,add_zero,Nat.cast_add,map_add,map_sub,map_mul,map_ofNat]
    ring
  simp only [dotEnd,End,Bool.not_true,Bool.false_eq_true,if_false,if_true,d,Nat.cast_add,
    map_add,map_sub,map_mul]
  ring
end Mixed
end HilbertModality.Narrow.Drop
