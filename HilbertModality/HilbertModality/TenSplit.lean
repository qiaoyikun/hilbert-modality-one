import HilbertModality.TenPower

/-! Separate the two pure chains and adjust the lift of the third generator. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ}

theorem pair (h : Gen A x y z) : Gen A (x+y) (x-y) z := by
  have hh : Gen A (x+y) x z := by simpa [add_comm] using (h.swap.add 1)
  have ht := ((hh.swap.scale (Binary.unit_two A)).add (-1)).swap
  rwa [show 2*x+ -1*(x+y) = x-y by ring] at ht

theorem cross {x y : A.carrier} (h : x*y = 0) (k : ℕ) : x^(k+1)*y = 0 := by
  rw [pow_succ,mul_assoc,h,mul_zero]

theorem split_power {x y : A.carrier} (h : x*y = 0) (k : ℕ) :
    (x+y)^(k+1) = x^(k+1)+y^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,add_mul,mul_add,mul_add,cross h,cross (mul_comm y x |>.trans h),
      add_zero,zero_add,← pow_succ,← pow_succ]

def Split (A : LocalModel) (n : ℕ) (b c l m : ℂ) : Prop :=
  ∃ x y z, Gen A x y z ∧ x*y = 0 ∧
    x*z = algebraMap ℂ A.carrier b*y^(n+3) ∧ y*z = algebraMap ℂ A.carrier c*x^(n+3) ∧
    z^2 = algebraMap ℂ A.carrier m*x^(n+3)+algebraMap ℂ A.carrier l*y^(n+3)

theorem start_split (hn : maximal A^(n+3+1) = ⊥) (h : Gen A x y z)
    (dir : Binary.Direction A x) (hx : x*z = 0) (hy : y^2 = x^2)
    (hm : y*z ∈ maximal A^(n+3)) (hw : z^2 ∈ maximal A^(n+3)) :
    ∃ b c l m, Split A n b c l m := by
  let X := x+y
  let Y := x-y
  have hg : Gen A X Y z := pair h
  have he : X*Y = 0 := by unfold X Y;linear_combination -hy
  have hs : X+Y = 2*x := by unfold X Y;ring
  have hd : Binary.Direction A (X+Y) := by
    rw [hs]
    unfold Binary.Direction
    rw [Ideal.span_singleton_mul_left_unit (Binary.unit_two A)]
    exact dir
  have top {v : A.carrier} (hv : v ∈ maximal A^(n+3)) :
      ∃ a b : ℂ, v = φ a*X^(n+3)+φ b*Y^(n+3) := by
    rw [hd.powers (n+2)] at hv
    obtain ⟨t,ht,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    obtain ⟨a,b,c,rfl⟩ := hg.write _ ht
    obtain ⟨p,hp⟩ := A.sub_scalar_mem a
    obtain ⟨q,hq⟩ := A.sub_scalar_mem b
    have h1 := top_zero hn (Ideal.pow_mem_pow hg.left _) hp
    have h2 := top_zero hn (Ideal.pow_mem_pow hg.mid _) hq
    have hz : (X+Y)^(n+2)*z = 0 := by rw [hs,mul_pow,mul_assoc,cross hx,mul_zero]
    refine ⟨p,q,?_⟩
    rw [split_power he (n+1)] at hz ⊢
    rw [pow_succ X (n+2)] at h1 ⊢
    rw [pow_succ Y (n+2)] at h2 ⊢
    linear_combination h1 + h2 + a*cross (by rw [mul_comm,he] : Y*X = 0) (n+1)
      + b*cross he (n+1) + c*hz
  obtain ⟨a,b,hab⟩ := top hm
  obtain ⟨m,l,hml⟩ := top hw
  let p := -φ a*X^(n+2)+φ b*Y^(n+2)
  have hp : p ∈ maximal A^(n+2) := Submodule.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hg.left _))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hg.mid _))
  have hp2 := Ideal.pow_le_pow_right (by omega : 2 ≤ n+2) hp
  have hz := silent dir hx hp2
  have hpp : p^2 = 0 := by
    rw [pow_two]
    have hh : p*p ∈ maximal A^(n+2+2) := by rw [pow_add];exact Ideal.mul_mem_mul hp hp2
    rw [show n+2+2 = n+3+1 by omega,hn] at hh
    exact hh
  have hu : X*z = y*z := by unfold X;linear_combination hx
  have hv : Y*z = -(y*z) := by unfold Y;linear_combination hx
  refine ⟨b,-a,l,m,_,_,_,(perturb hn hg.flip.swap hp2).swap.flip,he,?_,?_,?_⟩
  · unfold p
    rw [pow_succ X (n+2)] at hab
    linear_combination hu + hab + φ b*cross (by rw [mul_comm,he] : Y*X = 0) (n+1)
  · unfold p
    rw [map_neg,pow_succ X (n+2)]
    rw [pow_succ X (n+2),pow_succ Y (n+2)] at hab
    linear_combination hv - hab - φ a*cross he (n+1)
  · linear_combination hml + 2*hz + hpp

end HilbertModality.Ternary.Ten
