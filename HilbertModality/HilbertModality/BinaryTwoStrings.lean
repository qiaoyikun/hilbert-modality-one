import HilbertModality.BinaryTwoDirections
import HilbertModality.SeriesUnits

/-! Separate the two long strings of powers and derive the adapted product relations. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {k e : ℕ}
local notation (name := phiBFSetup) "φ" => algebraMap ℂ A.carrier

namespace Adapt
open Pivot
variable {m j i : ℕ} {U V C W P : A.carrier}

structure Frame (A : LocalModel) (x y : A.carrier) (k e : ℕ) : Prop where
  gen : Gen A x y
  cut : maximal A^(e+1) = ⊥
  last : x^e ≠ 0
  axis : Axis A x y k
  ready : Ready A x 2
  cross : x^k*y = 0
  pos : 0 < k
  bound : k ≤ e

theorem prepare (h : Gen A x y) (he : maximal A^e ≠ ⊥) (hn : maximal A^(e+1) = ⊥)
    (hr : layerRank A 3 ≤ 3) (hk : 0 < k) (hl : k ≤ e) (hs : layerRank A k = 2)
    (ht : k < e → layerRank A (k+1) = 1) : ∃ x y, Frame A x y k e := by
  obtain ⟨x,y,h,hd,hx,hw⟩ := Pivot.find h he hn (n := 2) hr hk hl hs
  rcases eq_or_lt_of_le hl with rfl|ht'
  · exact ⟨x,y,h,hn,hx,hw,hd,(h.vanish hn).2,hk,le_rfl⟩
  have hp := Scalar.principal h.left hn (ht ht') (alive h hn hx ht')
  have hm : x^k*y ∈ maximal A^(k+1) := by simpa using mixed h k 1
  rw [hp] at hm
  obtain ⟨t,hh⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨_,_,h.shear t,hn,hx,hw.shear h hk t,hd,?_,hk,hl⟩
  rw [mul_sub,hh,pow_succ];ring

theorem Frame.stop (f : Frame A x y k e) : x^(e+1) = 0 := (f.gen.vanish f.cut).1

theorem Frame.pure (f : Frame A x y k e) (hi : e < i) : x^i = 0 :=
  pow_eq_zero_of_le hi f.stop

theorem Frame.mix (f : Frame A x y k e) (hi : k ≤ i) : x^i*y = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add,mul_assoc,f.cross,mul_zero]

theorem Frame.term (f : Frame A x y k e) (hu : U ∈ series A x)
    (he : x^j*U = 0) (hi : i+j ≤ e+1) : ∃ V ∈ series A x, U = x^i*V := by
  obtain ⟨l,w,hw,hs,rfl⟩ := series_term f.gen.left f.stop hu
  rw [← mul_assoc,← pow_add,hw.mul_left_eq_zero] at he
  have h : i ≤ l := by
    by_contra! h0
    exact f.last (pow_eq_zero_of_le (by omega : j+l ≤ e) he)
  exact ⟨_,mul_mem (pow_mem (series_x _ _) (l-i)) hs,by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h]⟩

theorem Frame.separate (f : Frame A x y k e) (hu : IsUnit U) (hv : IsUnit V)
    (he : x^i*y*U+x^j*V = 0) : k ≤ i ∧ e < j := by
  obtain ⟨W,hw⟩ := hu.exists_right_inv
  have hi : k ≤ i := by
    by_contra! hi
    have hj : i+1 ≤ j := by
      by_contra! hj
      apply alive f.gen f.cut f.last (show j ≤ e by have := f.bound;omega)
      obtain ⟨T,ht⟩ := hv.exists_right_inv
      have hh := Ideal.mul_mem_right (U*T) _ (show x^i*y ∈ maximal A^(j+1) from
        Ideal.pow_le_pow_right (by omega : j+1 ≤ i+1) (by simpa using mixed f.gen i 1))
      convert Submodule.neg_mem _ hh using 1
      linear_combination T*he-x^j*ht
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hj
    obtain ⟨a,ha⟩ := A.sub_scalar_mem (-(x^t*V*W))
    apply f.axis.before f.gen (Nat.succ_pos i) hi a
    have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow f.gen.left (i+1)) ha
    convert hh using 1
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    rw [pow_add x t] at he
    linear_combination W*he-x^i*y*hw
  rw [f.mix hi,zero_mul,zero_add,hv.mul_left_eq_zero] at he
  exact ⟨hi,lt_of_not_ge fun hj ↦ f.last (pow_eq_zero_of_le hj he)⟩

theorem Frame.pair (f : Frame A x y k e) (hu : U ∈ series A x) (hv : V ∈ series A x)
    (he : x^m*(U*y+V) = 0) (hi : i+m ≤ k) (hj : j+m ≤ e+1) :
    (∃ P ∈ series A x, U = x^i*P) ∧ (∃ Q ∈ series A x, V = x^j*Q) := by
  obtain ⟨a,w,hw,hs,rfl⟩ := series_term f.gen.left f.stop hu
  obtain ⟨b,z,hz,ht,rfl⟩ := series_term f.gen.left f.stop hv
  have ⟨ha,hb⟩ := f.separate hw hz (i := m+a) (j := m+b) (by
    rw [pow_add,pow_add];linear_combination he)
  exact ⟨⟨_,mul_mem (pow_mem (series_x _ _) (a-i)) hs,by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ a)]⟩,
    ⟨_,mul_mem (pow_mem (series_x _ _) (b-j)) ht,by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : j ≤ b)]⟩⟩

theorem Frame.quadratic (f : Frame A x y k e) (hm : m+2 ≤ k)
    (hr : layerRank A (m+2) = 2) :
    ∃ C ∈ series A x, ∃ V ∈ series A x, x^m*y^2 = x^m*(x*C*y+x^2*V) := by
  have hp := alive f.gen f.cut f.last (hm.trans f.bound)
  have hw := f.axis.before f.gen (by omega) hm
  obtain ⟨a,b,hh⟩ := Middle.plane hr (Ideal.pow_mem_pow f.gen.left _)
    (show x^(m+2-1)*y ∈ maximal A^(m+2) by
      simpa [show m+2-1 = m+1 by omega] using mixed f.gen (m+1) 1)
    hp hw (mixed f.gen m 2)
  rw [show m+2+1 = m+1+2 by omega] at hh
  obtain ⟨u,hu,he⟩ := f.ready.factor hh
  obtain ⟨p,hp,q,hq,t,ht,rfl⟩ := f.ready.three f.gen f.cut hu
  have h₁ : IsUnit (1-x*t) := unit_of_close isUnit_one (by
    rw [sub_sub_cancel];exact Ideal.mul_mem_right _ _ f.gen.left)
  have hs := series_x A x
  obtain ⟨W,hW,_,hv⟩ := inverse (sub_mem (one_mem _) (mul_mem hs ht)) h₁
  refine ⟨(φ a+x*q)*W,mul_mem (add_mem ((series A x).algebraMap_mem _) (mul_mem hs hq)) hW,
    (φ b+x*p)*W,mul_mem (add_mem ((series A x).algebraMap_mem _) (mul_mem hs hp)) hW,?_⟩
  rw [show m+2-1 = m+1 by omega,pow_succ x (m+1),pow_succ x m] at he
  linear_combination -W*he-x^m*y^2*hv

theorem Frame.quad (f : Frame A x y k e) (hm : m+2 ≤ k)
    (hr : layerRank A (m+2) = 2) (hi : 2 ≤ i) (hj : i+k ≤ e+1 ∨ i = 2) :
    ∃ C ∈ series A x, ∃ V ∈ series A x, x^m*y^2 = x^m*(x*C*y+x^i*V) := by
  obtain ⟨C,hc,V,hv,he⟩ := f.quadratic hm hr
  rcases hj with hj|rfl
  · have hh : x^(k+2)*V = 0 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ k by omega)
      have h := f.cross
      rw [pow_add x l] at h
      rw [pow_add x _ 2,pow_add x l]
      linear_combination -x^l*he+(y-x*C)*h
    obtain ⟨W,hW,hW'⟩ := f.term hv hh (by omega : i-2+(k+2) ≤ e+1)
    refine ⟨C,hc,W,hW,?_⟩
    rw [he,hW',← mul_assoc (x^2),← pow_add,Nat.add_sub_of_le hi]
  exact ⟨C,hc,V,hv,he⟩

theorem Frame.cubic (f : Frame A x y k e) (hu : U ∈ maximal A^3) :
    ∃ h ∈ series A x, ∃ p ∈ series A x, ∃ q ∈ series A x,
      U = x*h*y^2+x^2*p*y+x^3*q := by
  obtain ⟨u,hu,he⟩ := f.ready.factor (k := 1) hu
  obtain ⟨p,hp,q,hq,t,ht,rfl⟩ := f.ready.three f.gen f.cut hu
  exact ⟨t,ht,q,hq,p,hp,by rw [← he];ring⟩

theorem Frame.third (f : Frame A x y k e) (hc : C ∈ series A x)
    (hv : V ∈ series A x) (hw : W = y^2-x*C*y-x^2*V) (hz : x^m*W = 0)
    (hi : i+m ≤ k) (hj : j+m ≤ e+1) :
    ∃ H ∈ series A x, ∃ P ∈ series A x, ∃ Q ∈ series A x,
      y*W = x*H*W+x^i*P*y+x^j*Q := by
  have hu : W ∈ maximal A^2 := by
    rw [hw]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Ideal.pow_mem_pow f.gen.right _)
      (by rw [sq];exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ f.gen.left) f.gen.right))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow f.gen.left _))
  obtain ⟨t,ht,p,hp,q,hq,he⟩ := f.cubic (show y*W ∈ maximal A^3 by
    rw [show 3 = 2+1 from rfl,pow_succ'];exact Ideal.mul_mem_mul f.gen.right hu)
  have hs := series_x A x
  let P := x^2*(p+t*C)
  let Q := x^3*(q+t*V)
  have hyp : y*W = x*t*W+P*y+Q := by
    unfold P Q
    linear_combination he-x*t*hw
  have h₀ : x^m*(P*y+Q) = 0 := by
    linear_combination -x^m*hyp+(y-x*t)*hz
  obtain ⟨⟨P',hp',he⟩,⟨Q',hq',hf⟩⟩ := f.pair
    (mul_mem (pow_mem hs _) (add_mem hp (mul_mem ht hc)))
    (mul_mem (pow_mem hs _) (add_mem hq (mul_mem ht hv))) h₀ hi hj
  exact ⟨t,ht,P',hp',Q',hq',by rw [hyp,← he,← hf]⟩
end Adapt
end HilbertModality.Binary.Lifting
