import HilbertModality.BinaryDirectDrop

/-! Ten equations for the possible obstructions in a direct scalar drop. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {a b d : ℂ}
local notation (name := phiCDKern) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}
variable {u v t p q : ℂ}

namespace Tail
variable {m : ℕ} {F G H : A.carrier →ₗ[ℂ] E} {T : A.carrier}

namespace Direct
variable (f : Direct A x y m s d a b t u q p v) (hk : Kernel x y m s d a b t u q p v F G H)
include f hk

theorem varyX :
    (-(↑s+1)*d) • G (x^(s+m+1)) +
      H ((cubic x y s a b t u q p v).apply x 0) = 0 := by
  have he : x^(m-1)*x = x^m := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := f.small;omega)]
  have h₁ : (first x y m).apply x 0 = 0 := by
    unfold Jac.apply first
    linear_combination (↑m+1)*f.cross
  have h₂ : (second x y m s d).apply x 0 = φ (-(↑s+1)*d)*x^(s+m+1) := by
    simp only [Jac.apply,second,map_mul,map_neg,map_natCast,map_add,map_one]
    linear_combination ↑m*y^2*he+↑m*f.top
  simpa only [h₁,h₂,push,map_zero,zero_add] using hk x 0 f.gen.left (zero_mem _)

theorem varyY :
    (2*d) • G (x^(s+m+1))+H ((cubic x y s a b t u q p v).apply 0 y) = 0 := by
  have h₁ : (first x y m).apply 0 y = 0 := by simp [first,Jac.apply,f.cross]
  have h₂ : (second x y m s d).apply 0 y = φ (2*d)*x^(s+m+1) := by
    simp only [Jac.apply,second,map_mul,map_ofNat];linear_combination 2*f.top
  simpa only [h₁,h₂,push,map_zero,zero_add] using hk 0 y (zero_mem _) f.gen.right

theorem varyG :
    (↑m*(a*d+q)) • G (x^(s+m+1)) +
      H ((cubic x y s a b t u q p v).apply y 0) -
      ((↑m+1)*d) • H ((cubic x y s a b t u q p v).apply 0 (x^s)) = 0 := by
  let c := (↑m+1)*d
  let T := -(φ c*x^s)
  have hl := f.long
  have ht : T ∈ maximal A := Submodule.neg_mem _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ f.gen.left s (by omega)))
  have h₁ : (first x y m).apply y T = 0 := by
    simp only [Jac.apply,first,T,c,map_mul,map_add,map_one,map_natCast]
    linear_combination (↑m+1)*f.top
  have h₂ : (second x y m s d).apply y T = φ (↑m*(a*d+q))*x^(s+m+1) := by
    simp only [Jac.apply,second,T,map_mul φ (↑m),map_natCast]
    linear_combination ↑m*f.prev-((↑s+↑m+1)*φ d+2*φ c)*f.toDrop.xy (by omega : m < s+m)
  have hh (j : Jac A) : j.apply y T = j.apply y 0-φ c*j.apply 0 (x^s) := by
    unfold Jac.apply T;ring
  have h := hk y T f.gen.right ht
  rw [h₁,h₂,hh,map_zero,zero_add,push,map_sub,push,← add_sub_assoc] at h
  exact h

theorem higherX (U : A.carrier) :
    H ((cubic x y s a b t u q p v).apply (x^2*U) 0) = 0 := by
  have he : x^(m-1)*x^2 = x^(m+1) := by
    rw [← pow_add,show m-1+2 = m+1 by have := f.small;omega]
  have h₁ : (first x y m).apply (x^2*U) 0 = 0 := by
    simp only [Jac.apply,first]
    linear_combination (↑m+1)*x*U*f.cross
  have h₂ : (second x y m s d).apply (x^2*U) 0 = 0 := by
    simp only [Jac.apply,second]
    linear_combination ↑m*y^2*U*he+↑m*y*U*f.cross-
      (↑s+↑m+1)*φ d*U*f.toDrop.stop
  simpa only [h₁,h₂,map_zero,zero_add] using hk (x^2*U) 0
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ f.gen.left _ (by decide))) (zero_mem _)

omit f in
theorem higherY {T : A.carrier} (ht : T ∈ maximal A) (hx : x^(m+1)*T = 0)
    (hy : x^m*y*T = 0) : H ((cubic x y s a b t u q p v).apply 0 T) = 0 := by
  have h₁ : (first x y m).apply 0 T = 0 := by simp [Jac.apply,first,hx]
  have h₂ : (second x y m s d).apply 0 T = 0 := by
    simp only [Jac.apply,second];linear_combination 2*hy
  simpa only [h₁,h₂,map_zero,zero_add] using hk 0 T (zero_mem _) ht

theorem higherXY (U : A.carrier) :
    H ((cubic x y s a b t u q p v).apply 0 (x*y*U)) = 0 := by
  apply higherY hk (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ f.gen.right))
  · linear_combination x*U*f.cross
  linear_combination y*U*f.cross

theorem higherSq (U : A.carrier) :
    H ((cubic x y s a b t u q p v).apply 0 (y^2*U)) = 0 := by
  apply higherY hk (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ f.gen.right _ (by decide)))
  · linear_combination y*U*f.cross
  linear_combination U*f.endThird

theorem higherTop (U : A.carrier) :
    H ((cubic x y s a b t u q p v).apply 0 (x^(s+1)*U)) = 0 := by
  apply higherY hk (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ f.gen.left _ (by omega)))
  · linear_combination U*f.toDrop.stop
  linear_combination U*f.toDrop.xy (by omega : m < s+m+1)
end Direct

structure Laws (m s : ℕ) (d a b t u q p v : ℂ) (J K L M U Q R Z : E) : Prop where
  X : ((↑s+1)*d) • J+a • K+(2*b) • L+(2*t) • M+(3*u) • U+
    ((↑s+2)*q) • Q+((↑s+3)*p) • R+((↑s+4)*v) • Z = 0
  Y : (2*d) • J+a • K+(2*b) • L+t • M+(2*u) • U+(3*q) • Q+(3*p) • R+(3*v) • Z = 0
  G : (↑m*(a*d+q)) • J-(a^2+2*b) • K-(a*b) • L-(3*a*t+3*u) • M-
    (a*u+2*b*t+(↑s+2)*q*eta s) • U-(a*q) • Q-(a*p+2*t*q) • R-
    (a*v+2*t*(t*d+p)) • Z-
    ((↑m+1)*d) • ((3*eta s) • M-(2*a*eta s) • U-b • Q-u • R+(3*theta s*d) • Z) = 0
  X₁ : a • M+(2*b) • U+((↑s+2)*q) • R+((↑s+3)*p+2*d*t) • Z = 0
  Y₁ : a • M+(2*b) • U+(3*q) • R+(3*p+d*t) • Z = 0
  X₂ : ((↑s+2)*q+d*a) • Z = 0
  Y₂ : (3*q+d*a) • Z = 0
  W : (a^2+2*b) • M+(a*b) • U+(a*q) • R+(2*a*t*d+a*p+t*q+2*u*d) • Z = 0
  T₁ : b • R+(u-3*d*eta s) • Z = 0
  T₂ : b • Z = 0

set_option maxHeartbeats 1900000 in
theorem Direct.laws (f : Direct A x y m s d a b t u q p v)
    (hk : Kernel x y m s d a b t u q p v F G H) :
    Laws m s d a b t u q p v (G (x^(s+m+1))) (H (x*y^2)) (H (x^2*y)) (H (x^2*y^2))
      (H (x^3*y)) (H (x^(s+2))) (H (x^(s+3))) (H (x^(s+4))) := by
  have hX := f.varyX hk
  have hY := f.varyY hk
  have hG := f.varyG hk
  have h₁ := f.higherX hk 1
  have k₁ := f.higherXY hk 1
  have h₂ := f.higherX hk x
  have k₂ := f.higherXY hk x
  have hw := f.higherSq hk 1
  have ht := f.higherTop hk 1
  have hu := f.higherTop hk x
  rw [mul_right_comm,← sq] at k₂
  rw [← pow_succ] at h₂ hu
  simp only [mul_one,dilateX,f.band.dilateY,f.band.tilt,f.band.trans,
    f.band.dxOne,f.band.dyOne,f.band.dxTwo,f.band.dyTwo,f.band.quad,
    f.band.transOne,f.band.transTwo,poly,map_add H,push,zero_smul,zero_add,add_zero]
    at hX hY hG h₁ k₁ h₂ k₂ hw ht hu
  constructor
  · linear_combination (norm := module) -hX
  · linear_combination (norm := module) hY
  · linear_combination (norm := module) hG
  · linear_combination (norm := module) -h₁
  · linear_combination (norm := module) k₁
  · linear_combination (norm := module) -h₂
  · linear_combination (norm := module) k₂
  · linear_combination (norm := module) hw
  · linear_combination (norm := module) -ht
  linear_combination (norm := module) -hu
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
