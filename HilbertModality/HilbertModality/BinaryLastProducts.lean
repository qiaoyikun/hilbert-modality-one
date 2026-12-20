import HilbertModality.BinaryLastLift

/-! Multiplication in the last two layers and a shear of the generators. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n k : ℕ} {a : ℂ}
local notation (name := phiCLPowers) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {w : A.carrier} {r : ℂ} {N : ℕ}

namespace Main
variable (f : Main A x y w N n v a p u q r)
include f

theorem stop : x^(N+3) = 0 := (f.gen.vanish (e := N+2) f.cut).1

theorem cross : x^(N+2)*y = 0 := (f.gen.vanish (e := N+2) f.cut).2

theorem pure (hi : N+3 ≤ k) : x^k = 0 := pow_eq_zero_of_le hi f.stop

theorem mixed (hi : N+2 ≤ k) : x^k*y = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add,mul_assoc,f.cross,mul_zero]

theorem out (hi : 2 ≤ k) : x^k*w = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add,mul_assoc,f.kill,mul_zero]

theorem inIdeal : w ∈ maximal A := by
  have h₂ := f.lo
  rw [show w = y^2-φ v*x^n by rw [f.rel];ring]
  exact Submodule.sub_mem _ (Ideal.pow_mem_of_mem _ f.gen.right _ (by decide))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ f.gen.left _ (by omega)))

theorem ySquare (hi : 2 ≤ k) : x^k*y^2 = φ v*x^(k+n) := by
  rw [f.rel,mul_add,f.out hi,zero_add,pow_add,mul_left_comm]

theorem topSq : x^(N+1)*y^2 = 0 := by
  have hn := f.lo
  have hs := f.big
  rw [f.ySquare (by omega),f.pure (by omega),mul_zero]

theorem lastSq : x^N*y^2 = φ (quad n v)*x^(N+2) := by
  have hn := f.lo
  have hs := f.big
  rw [f.ySquare (by omega)]
  unfold quad
  split
  · subst n;rfl
  rw [map_zero,f.pure (by omega),zero_mul,mul_zero]

theorem beforeSq :
    x^N.pred*y^2 = φ (quad n v)*x^(N+1)+φ (cube n v)*x^(N+2) := by
  have hn := f.lo
  have hs := f.big
  have hp : N.pred = N-1 := Nat.pred_eq_sub_one
  rw [f.ySquare (by omega)]
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl|rfl|h
  · rw [show N.pred+2 = N+1 by omega];simp [quad,cube]
  · rw [show N.pred+3 = N+2 by omega];simp [quad,cube]
  rw [f.pure (by omega),leadZero (by omega),show cube n v = 0 from if_neg (by omega)]
  simp

theorem xprod : x*y*w = φ p*(x^(N+1)*y)+φ q*x^(N+2) := by
  have h := f.prod
  unfold rhs at h
  linear_combination x*h+φ a*f.kill+φ u*f.cross+φ r*f.stop

theorem yprod : y^2*w = φ (a*p+q)*(x^(N+1)*y)+φ (a*q+quad n v*p)*x^(N+2) := by
  have h := f.prod
  unfold rhs at h
  simp only [map_add,map_mul]
  linear_combination y*h+φ a*f.xprod+φ p*f.lastSq+φ u*f.topSq+φ r*f.cross

theorem wSquare : w^2 = φ (a*p+q)*(x^(N+1)*y)+φ (a*q+quad n v*p)*x^(N+2) := by
  linear_combination f.yprod-w*f.rel-φ v*f.out f.lo

theorem sqShift : x^N.pred*x = x^N := by
  have hs := f.big
  rw [← pow_succ,show N.pred+1 = N by rw [Nat.pred_eq_sub_one];omega]

theorem nShift : x^n.pred*x = x^n := by
  have hl := f.lo
  rw [← pow_succ,show n.pred+1 = n by rw [Nat.pred_eq_sub_one];omega]

theorem corner : x^N*x^N.pred = φ (small N)*x^(N+2) := by
  have hs := f.big
  rw [← pow_add,Nat.pred_eq_sub_one]
  by_cases he : N = 3
  · subst N;simp [small]
  rw [f.pure (by omega),show small N = 0 from if_neg he,map_zero,zero_mul]
end Main

def move (x : A.carrier) (N n : ℕ) (v p : ℂ) :=
  φ (↑n/2*v)*x^n.pred-φ p*x^N.pred

theorem moveDouble :
    2*move x N n v p = ↑n*φ v*x^n.pred-2*φ p*x^N.pred := by
  have he : 2*φ (↑n/2*v) = ↑n*φ v := by
    rw [← map_ofNat φ 2,← map_mul,show (2:ℂ)*(↑n/2*v) = ↑n*v by ring,map_mul,map_natCast]
  unfold move
  linear_combination x^n.pred*he

namespace Main
variable (f : Main A x y w N n v a p u q r)
include f

theorem moveMem : move x N n v p ∈ maximal A := by
  have hs := f.big
  have hn := f.lo
  unfold move
  rw [Nat.pred_eq_sub_one,Nat.pred_eq_sub_one]
  exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _
    (Ideal.pow_mem_of_mem _ f.gen.left _ (by omega))) (Ideal.mul_mem_left _ _
    (Ideal.pow_mem_of_mem _ f.gen.left _ (by omega)))

theorem moveW : move x N n v p*w = φ (quad n v)*(x*w) := by
  have hs := f.big
  have hn := f.lo
  rw [move,sub_mul,mul_assoc (φ p),f.out (by rw [Nat.pred_eq_sub_one];omega),mul_zero,
    sub_zero,mul_assoc]
  by_cases h : n = 2
  · subst n;norm_num [quad]
  rw [f.out (by rw [Nat.pred_eq_sub_one];omega),leadZero (by omega),map_zero,mul_zero,zero_mul]

theorem moveX : x^N*move x N n v p =
    φ (quad n v)*x^(N+1)+φ (3/2*cube n v-small N*p)*x^(N+2) := by
  have hn := f.lo
  rw [move,mul_sub,mul_left_comm (x^N) (φ p),f.corner,
    mul_left_comm (x^N),← pow_add]
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl|rfl|h
  · norm_num [quad,cube];ring
  · norm_num only [Nat.cast_ofNat,Nat.pred_succ,quad,cube,if_true,if_false,
      show (3:ℕ) ≠ 2 by decide]
    rw [map_sub,map_mul φ (small N),map_zero];ring
  rw [f.pure (by rw [Nat.pred_eq_sub_one];omega),leadZero (by omega),
    show cube n v = 0 from if_neg (by omega),mul_zero,mul_zero,map_sub,map_mul φ (small N),map_zero]
  ring

theorem moveNext : x^(N+1)*move x N n v p = φ (quad n v)*x^(N+2) := by
  linear_combination x*f.moveX+φ (3/2*cube n v-small N*p)*f.stop

end Main
end Last
end Obstruction
end HilbertModality.Binary.Lifting
