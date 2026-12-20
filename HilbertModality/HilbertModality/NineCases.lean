import HilbertModality.NinePassive
import HilbertModality.NineStem

/-! In the remaining case exactly one transverse direction acts on w. -/
noncomputable section
namespace HilbertModality.Ternary.Nine
open Module Middle
variable {A : LocalModel} {x y z w : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier
variable {a c j : ℂ}

def Active (A : LocalModel) (e : ℕ) (a c j : ℂ) : Prop :=
  ∃ x y z w, Gen A x y z ∧ x^e ≠ 0 ∧ w ∈ maximal A^2 ∧ w^2 = 0 ∧
    x*w = 0 ∧ y*w = x^e ∧ z*w = 0 ∧
    x*y = algebraMap ℂ A.carrier a*w ∧ x*z = 0 ∧
    y^2 = algebraMap ℂ A.carrier c*w+algebraMap ℂ A.carrier a*x^(e-1) ∧
    y*z = 0 ∧ z^2 = algebraMap ℂ A.carrier j*x^e

private theorem cancel (h : Stem A e x y z w) {v : A.carrier}
    (hv : v ∈ maximal A^2) (hx : x*v = 0) (hy : y*v = 0) (hw : y*w = x^e) :
    ∃ t : ℂ, v = φ t*x^e := by
  obtain ⟨r,t,ht⟩ := h.pair v hv hx
  have hm := Ten.top_zero h.cut (Ideal.pow_mem_pow h.gen.left _) h.gen.mid
  have hr : φ r*x^e = 0 := by
    linear_combination hy - y*ht - φ r*hw - φ t*hm
  by_cases h0 : r = 0
  · exact ⟨t,by simpa [h0] using ht⟩
  exact (h.nz (((isUnit_iff_ne_zero.mpr h0).map φ).mul_right_eq_zero.mp hr)).elim

set_option maxHeartbeats 800000 in
theorem cases (h : Stem A e x y z w) :
    (∃ a b c d l f g j, Passive A e a b c d l f g j) ∨ ∃ a c j, Active A e a c j := by
  obtain ⟨y,z,w,a,b,h,hz,hy,h1,h2⟩ := h.ready
  have hm : y*z ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul h.gen.mid h.gen.right
  have h3 : x*(y*z) = 0 := by linear_combination z*h1 + φ a*hz
  have h4 : x*z^2 = 0 := by linear_combination z*h2 + φ b*hz
  have hw := Ideal.pow_le_self (by decide : 2 ≠ 0) h.wm
  rcases hy with hy|hy
  · obtain ⟨c,f,hc⟩ := h.pair _ (Ideal.pow_mem_pow h.gen.mid 2)
      (by linear_combination y*h1+φ a*hy)
    obtain ⟨d,g,hd⟩ := h.pair _ hm h3
    obtain ⟨l,j,hl⟩ := h.pair _ (Ideal.pow_mem_pow h.gen.right 2) h4
    exact .inl ⟨a,b,c,d,l,f,g,j,x,y,z,w,h.gen,h.cut,h.len,hw,h.xw,hy,hz,0,0,
      by simpa using h1,by simpa using h2,hc,hd,hl⟩
  have hb : φ b*x^e = 0 := by linear_combination h3 - y*h2 - φ b*hy
  have hb0 : b = 0 := by
    by_contra he
    exact h.nz (((isUnit_iff_ne_zero.mpr he).map φ).mul_right_eq_zero.mp hb)
  rw [hb0,map_zero,zero_mul] at h2
  have hl := h.len
  have hp := Ideal.pow_le_pow_right (by omega : 2 ≤ e-1) (Ideal.pow_mem_pow h.gen.left (e-1))
  obtain ⟨c,f,hc⟩ := h.pair _ (Submodule.sub_mem _ (Ideal.pow_mem_pow h.gen.mid 2)
    (Ideal.mul_mem_left _ (φ a) hp)) (by
      rw [mul_sub,mul_left_comm x (φ a),← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)]
      linear_combination y*h1 + φ a*hy)
  have hpx : x^e*z = 0 := Ten.top_zero h.cut (Ideal.pow_mem_pow h.gen.left _) h.gen.right
  have hpz : x^(e-1)*z = 0 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ e-1)
    rw [hr,pow_succ,mul_assoc,h2,mul_zero]
  have hk : y^2*z = 0 := by
    linear_combination z*hc + φ a*hpz + φ c*hz + φ f*hpx
  obtain ⟨g,hg⟩ := cancel h hm h3 (by linear_combination hk) hy
  have hw0 : y*z^2 = 0 := by linear_combination z*hg + φ g*hpx
  obtain ⟨j,hj⟩ := cancel h (Ideal.pow_mem_pow h.gen.right 2) h4 hw0 hy
  let t := φ (-f/2)
  have ht : 2*t = -φ f := by
    unfold t
    rw [← map_ofNat φ 2,← map_mul,show (2:ℂ)*(-f/2) = -f by ring,map_neg]
  have gen := (Ten.perturb h.cut h.gen.swap (Ideal.mul_mem_left _ t h.wm)).swap
  have gen' := (Ten.perturb h.cut gen.flip.swap (Ideal.mul_mem_left _ (-φ g) h.wm)).swap.flip
  right
  refine ⟨a,c,j,_,_,_,w,gen',h.nz,h.wm,h.ann,h.xw,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination hy+t*h.ann
  · linear_combination hz-φ g*h.ann
  · linear_combination h1+t*h.xw
  · linear_combination h2-φ g*h.xw
  · linear_combination hc + 2*t*hy + t^2*h.ann + x^e*ht
  · linear_combination hg - φ g*hy + t*hz - t*φ g*h.ann
  · linear_combination hj - 2*φ g*hz + (φ g)^2*h.ann

-- Encode the products without repetitions being excluded.

def Labelled (A : LocalModel) (e : ℕ) : Prop :=
  ∃ a b c d l f g j u v p : ℂ,
    Bit a ∧ Bit b ∧ Bit c ∧ Bit d ∧ Bit l ∧ Bit f ∧ Bit g ∧ Bit j ∧ Bit u ∧ Bit v ∧ Bit p ∧
    ∃ x y z w, Gen A x y z ∧ w^2 = 0 ∧
      x*w = algebraMap ℂ A.carrier v*x^e ∧ y*w = algebraMap ℂ A.carrier p*x^e ∧ z*w = 0 ∧
      x*y = algebraMap ℂ A.carrier a*w ∧ x*z = algebraMap ℂ A.carrier b*w ∧
      y^2 = algebraMap ℂ A.carrier c*w + algebraMap ℂ A.carrier f*x^e +
        algebraMap ℂ A.carrier u*x^(e-1) ∧
      y*z = algebraMap ℂ A.carrier d*w + algebraMap ℂ A.carrier g*x^e ∧
      z^2 = algebraMap ℂ A.carrier l*w + algebraMap ℂ A.carrier j*x^e

set_option maxHeartbeats 650000 in
theorem Done.label (H : Done A e) : Labelled A e := by
  obtain ⟨a,b,c,d,l,f,g,j,ha,hb,hc,hd,hL,hf,hg,hj,
    x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  have hw2 : w^2 = 0 := by
    obtain ⟨u,v,t,hu⟩ := h.write _ hw
    linear_combination -w*hu + u*hx + v*hy + t*hz
  let P := x^(e-1)
  have hP : P ∈ maximal A^(e-1) := Ideal.pow_mem_pow h.left _
  have hp := Ideal.pow_le_pow_right (by omega : 2 ≤ e-1) hP
  have px : P*x = x^e := by unfold P;rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have pw : P*w = 0 := by
    unfold P
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ e-1)
    rw [hk,pow_succ,mul_assoc,hx,mul_zero]
  have kill {v} {a r : ℂ} (he : x*v = φ a*w+φ r*x^e) : P*v = 0 := by
    have hv := Ten.top_zero hn (Ideal.pow_mem_pow h.left _) h.left
    have hh : x^2*v = 0 := by linear_combination x*he + φ a*hx + φ r*hv
    unfold P
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ e-1)
    rw [hk,pow_add,mul_assoc,hh,mul_zero]
  have py := kill h1
  have pz := kill h2
  have pp : P^2 = 0 := by
    have ht : P*P ∈ maximal A^(e-1+2) := by rw [pow_add];exact Ideal.mul_mem_mul hP hp
    rw [show e-1+2 = e+1 by omega,hn] at ht
    rw [pow_two];exact ht
  have hh := (Ten.perturb hn h.swap (Ideal.mul_mem_left _ (-φ r) hp)).swap
  have hh' := (Ten.perturb hn hh.flip.swap (Ideal.mul_mem_left _ (-φ s) hp)).swap.flip
  refine ⟨a,b,c,d,l,f,g,j,0,0,0,ha,hb,hc,hd,hL,hf,hg,hj,.inl rfl,.inl rfl,.inl rfl,
    _,_,_,w,hh',hw2,by simpa using hx,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [map_zero,zero_mul];linear_combination hy - φ r*pw
  · linear_combination hz - φ s*pw
  · linear_combination h1 - φ r*px
  · linear_combination h2 - φ s*px
  · rw [map_zero,zero_mul,add_zero]
    linear_combination h3 - 2*φ r*py + (φ r)^2*pp
  · linear_combination h4 - φ r*pz - φ s*py + φ r*φ s*pp
  · linear_combination h5 - 2*φ s*pz + (φ s)^2*pp

theorem Active.bits (H : Active A e a c j) (ha : Bit a) (hc : Bit c) (hj : Bit j) :
    Labelled A e := by
  obtain ⟨x,y,z,w,h,_,_,hw,hx,hy,hz,h1,h2,h3,h4,h5⟩ := H
  exact ⟨a,0,c,0,0,0,0,j,a,0,1,ha,.inl rfl,hc,.inl rfl,.inl rfl,.inl rfl,.inl rfl,hj,
    ha,.inl rfl,.inr rfl,_,_,_,_,h,hw,by simpa using hx,by simpa using hy,hz,h1,
    by simpa using h2,by simpa using h3,by simpa using h4,by simpa using h5⟩

-- The long-tail determinant is 3-e.

theorem Active.scale (H : Active A e a c j) (hl : 3 ≤ e) {s t u v : ℂ}
    (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : t^2*a = s^(e-1)*u) (hv : t^3*c = s^e*v) :
    ∃ J, Bit J ∧ Active A e u v J := by
  obtain ⟨x,y,z,w,h,hnz,hw,hw2,hx,hy,hz,h1,h2,h3,h4,h5⟩ := H
  obtain ⟨r,hr,hj⟩ := scale_bit (j/s^e) (by decide : 0 < 2)
  let J := r^2*(j/s^e)
  let q := s^e/t
  have hq : t*q = s^e := by unfold q;field_simp
  have hJ : r^2*j = J*s^e := by unfold J;field_simp
  have hA : s*t*a = u*q := by
    apply mul_left_cancel₀ ht
    rw [mul_left_comm t u,hq]
    have hs' : s*s^(e-1) = s^e := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)]
    linear_combination s*hu + u*hs'
  have hC : t^2*c = v*q := by
    apply mul_left_cancel₀ ht
    rw [mul_left_comm t v,hq]
    linear_combination hv
  have hg := (((h.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)).swap.flip.swap.scale
    ((isUnit_iff_ne_zero.mpr hr).map φ)).swap.flip
  have e1 := congrArg φ hq
  have e2 := congrArg φ hJ
  have e3 := congrArg φ hA
  have e4 := congrArg φ hC
  have e5 := congrArg φ hu
  simp only [map_mul,map_pow] at e1 e2 e3 e4 e5
  refine ⟨J,hj,_,_,_,φ q*w,hg,by
    rw [mul_pow]
    exact fun ho ↦ hnz (((((isUnit_iff_ne_zero.mpr hs).map φ).pow e).mul_right_eq_zero).mp ho),
    Ideal.mul_mem_left _ _ hw,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,hw2,mul_zero]
  · linear_combination φ s*φ q*hx
  · rw [mul_pow]
    linear_combination φ t*φ q*hy + x^e*e1
  · linear_combination φ r*φ q*hz
  · linear_combination φ s*φ t*h1 + w*e3
  · linear_combination φ s*φ r*h2
  · rw [mul_pow _ x]
    linear_combination (φ t)^2*h3 + w*e4 + x^(e-1)*e5
  · linear_combination φ t*φ r*h4
  · rw [mul_pow _ x]
    linear_combination (φ r)^2*h5 + x^e*e2

theorem Active.long (H : Active A e a c j) (he : 4 ≤ e) : Labelled A e := by
  obtain ⟨s,t,u,v,hs,ht,hu,hv,h1,h2⟩ := weights a c
    (show 2*e ≠ (e-1)*3 by omega)
  obtain ⟨J,hj,h⟩ := H.scale (by omega) hs ht h1 h2
  exact h.bits hu hv hj

theorem Active.zero (H : Active A 3 0 c j) : Labelled A 3 := by
  obtain ⟨t,ht,hc⟩ := scale_bit c (by decide : 0 < 3)
  obtain ⟨J,hj,h⟩ := H.scale (by decide) one_ne_zero ht (u := 0) (v := t^3*c)
    (by simp) (by simp)
  exact h.bits (.inl rfl) hc hj

end HilbertModality.Ternary.Nine
