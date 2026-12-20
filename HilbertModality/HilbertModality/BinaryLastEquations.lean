import HilbertModality.BinaryLastProducts

/-! The shear, translation, remainder and diagonal relations in the cokernel. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n : ℕ} {a : ℂ}
local notation (name := phiCLShear) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {w : A.carrier} {r : ℂ} {N : ℕ} {F G H : A.carrier →ₗ[ℂ] E}

namespace Main
variable (f : Main A x y w N n v a p u q r)
include f

theorem shearLeft :
    (second x y w n v).apply y (move x N n v p) = φ (2*q)*x^(N+2) := by
  rw [Jac.apply,second,map_mul,map_ofNat]
  linear_combination x^2*y*moveDouble (A := A) (x := x) (v := v) (p := p) (n := n) (N := N)+
    2*f.xprod-2*φ p*x*y*f.sqShift

set_option maxHeartbeats 1200000 in
theorem shearRight :
    (third x y w N n v a p u q r).apply y (move x N n v p) =
    φ (quad n v-a^2)*(x*w)+φ (a*p-(↑N+1)*q)*(x^N*y)+
    φ (-a*u-(↑N+2)*r)*(x^(N+1)*y)+φ (-(↑N+3)*quad n v*p-a*q)*x^(N+1)+
    φ (-(↑N+7/2)*cube n v*p-(↑N+2)*u*quad n v-a*r+small N*p^2)*x^(N+2) := by
  let t := move x N n v p
  have hm : 2*t = ↑n*φ v*x^n.pred-2*φ p*x^N.pred := moveDouble
  have hp := f.prod
  have hx := f.moveX
  rw [show (7:ℂ)/2 = 2+3/2 by norm_num]
  simp only [Jac.apply,third,rhs,map_mul,map_add,map_sub,map_pow,map_natCast,map_neg,
    map_one,map_ofNat] at hp hx ⊢
  unfold t at hm
  linear_combination (y-φ a*x)*y*hm+f.moveW-φ a*hp-φ p*hx-φ u*f.moveNext-
    (↑N+2)*φ p*f.beforeSq-(↑N+1)*φ u*f.lastSq+2*φ a*φ p*y*f.sqShift

theorem shear (hk : Core x y w N n v a p u q r F G H) :
    (quad n v-a^2) • H (x*w)+(2*q) • shift x y a G H N+
    (a*p-(↑N+3)*q) • H (x^N*y)+(-a*u-(↑N+2)*r) • H (x^(N+1)*y)+
    (-(↑N+3)*quad n v*p+a*q) • H (x^(N+1))+
    (-(↑N+7/2)*cube n v*p-(↑N+2)*u*quad n v-a*r+small N*p^2) • H (x^(N+2)) = 0 := by
  have h := evaluate hk f.gen.right f.moveMem f.shearLeft f.shearRight
  simp only [map_add H,push] at h
  rw [shift,show (y-φ a*x)*x^N = x^N*y-φ a*x^(N+1) by ring,map_sub,push]
  linear_combination (norm := module) h

theorem inPow (k : ℕ) (hk : 0 < k) : x^k ∈ maximal A :=
  Ideal.pow_mem_of_mem _ f.gen.left k hk

theorem translate (hk : Core x y w N n v a p u q r F G H) :
    quad n v • H (x^(N+2)) = a • H (x^(N+1)*y) := by
  have hs := f.big
  have h₁ : (second x y w n v).apply 0 (x^N) = 0 := by
    rw [Jac.apply,second];linear_combination 2*f.cross
  have h₂ : (third x y w N n v a p u q r).apply 0 (x^N) =
      φ 2*(φ (quad n v)*x^(N+2)-φ a*(x^(N+1)*y)) := by
    have hx := f.pure (by omega : N+3 ≤ N+N)
    rw [pow_add] at hx
    rw [Jac.apply,third,map_ofNat]
    linear_combination f.out (k := N) (by omega)+2*f.lastSq-(φ p+x*φ u)*hx
  have he := evaluate hk (zero_mem _) (f.inPow _ (by omega)) h₁ h₂
  rw [map_zero,zero_add,push,map_sub,push,push] at he
  exact sub_eq_zero.mp (vanish two_ne_zero he)

theorem remainder (hk : Core x y w N n v a p u q r F G H) :
    (a*p+3*q) • H (x^(N+1)*y)+(a*q+3*quad n v*p) • H (x^(N+2)) = 0 := by
  have hs := f.big
  have h₁ : (second x y w n v).apply 0 w = 0 := by
    rw [Jac.apply,second];linear_combination 2*y*f.kill
  have h₂ : (third x y w N n v a p u q r).apply 0 w =
      φ (a*p+3*q)*(x^(N+1)*y)+φ (a*q+3*quad n v*p)*x^(N+2) := by
    have hw := f.wSquare
    have hy := f.yprod
    simp only [Jac.apply,third,map_mul,map_add,map_ofNat] at hw hy ⊢
    linear_combination hw+2*hy-2*φ a*f.xprod-(φ p+x*φ u)*f.out (k := N) (by omega)
  have he := evaluate hk (zero_mem _) f.inIdeal h₁ h₂
  rwa [map_zero,zero_add,map_add,push,push] at he
end Main

/-- A diagonal generator change, with an arbitrary common multiplier. -/
def diagonal (x y w : A.carrier) (N n : ℕ) (a b c d l t : ℂ) :=
  φ b*((y-φ a*x)*x^n)+φ a*(x*w)+φ c*(x^N*y)+φ d*(x^(N+1)*y)+
    φ l*x^(N+1)+φ t*x^(N+2)

namespace Main
variable (f : Main A x y w N n v a p u q r)
include f

theorem dx (hk : Core x y w N n v a p u q r F G H) (S : A.carrier) :
    G (S*(φ (↑n*v)*x^(n+2)))+H (S*diagonal x y w N n a (↑n*v) (↑N*p)
      ((↑N+1)*u) ((↑N+1)*q) ((↑N+2)*r)) = 0 := by
  apply evaluate hk (Ideal.mul_mem_left _ (-S) f.gen.left) (zero_mem _)
  · simp only [Jac.apply,second,map_mul,map_natCast]
    linear_combination -2*S*f.kill+S*x^2*↑n*φ v*f.nShift
  simp only [Jac.apply,third,diagonal,map_mul,map_add,map_natCast,map_ofNat,map_one]
  linear_combination S*(y-φ a*x)*↑n*φ v*f.nShift+S*↑N*φ p*y*f.sqShift

theorem dy (hk : Core x y w N n v a p u q r F G H) (S : A.carrier) :
    G (S*(φ (2*v)*x^(n+2)))+H (S*diagonal x y w N n a (2*v) (2*p)
      (2*u) (3*q) (3*r)) = 0 := by
  apply evaluate hk (zero_mem _) (Ideal.mul_mem_left _ S f.gen.right)
  · simp only [Jac.apply,second,map_mul,map_ofNat]
    linear_combination 2*S*x^2*f.rel+2*S*f.kill
  have hp := f.prod
  simp only [Jac.apply,third,rhs,diagonal,map_mul,map_ofNat] at hp ⊢
  linear_combination 2*S*(y-φ a*x)*f.rel+3*S*hp

end Main
end Last
end Obstruction
end HilbertModality.Binary.Lifting
