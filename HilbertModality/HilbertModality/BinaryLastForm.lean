import HilbertModality.BinaryLastRank

/-! Two terminal strings. Completion of the square and normalization of the unit. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n k : ℕ} {a c : ℂ}
local notation (name := phiCLFrame) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {w T : A.carrier} {r : ℂ} {N : ℕ}

/-- A unit change of the second generator preserves the last two-dimensional layer. -/
theorem change (f : Frame A x y k k) (ht : T ∈ series A x) (hu : IsUnit T) :
    Frame A x (T*y) k k := by
  refine ⟨f.gen.scale hu,f.cut,f.last,?_,f.ready,by rw [mul_left_comm,f.cross,mul_zero],
    f.pos,le_rfl⟩
  obtain ⟨t,ht,_,he⟩ := inverse ht hu
  obtain ⟨b,t,_,rfl⟩ := split_series ht
  intro a ha
  apply f.axis (a*b)
  rw [f.cut,Ideal.mem_bot] at ha ⊢
  rw [map_mul]
  have hh := f.stop
  rw [pow_succ] at hh
  linear_combination (φ b+x*t)*ha-x^(k-1)*y*he+φ a*t*hh

theorem square (f : Frame A x y (N+2) (N+2)) (hs : 3 ≤ N) (hr : layerRank A 4 = 2) :
    ∃ z V, Frame A x z (N+2) (N+2) ∧ V ∈ series A x ∧ x^2*(z^2-x^2*V) = 0 := by
  obtain ⟨C,hc,V,hv,he⟩ := f.quadratic (m := 2) (by omega) hr
  let t := φ (1/2)*C
  have ht : t ∈ series A x := mul_mem ((series A x).algebraMap_mem _) hc
  have hh : 2*t = C := by
    unfold t
    rw [← mul_assoc,← map_ofNat φ 2,← map_mul,show (2:ℂ)*(1/2) = 1 by norm_num,
      map_one,one_mul]
  refine ⟨y-t*x,V+t^2,⟨f.gen.shear t,f.cut,f.last,f.axis.shear f.gen f.pos t,
    f.ready,(Gen.vanish (f.gen.shear t) f.cut).2,f.pos,f.bound⟩,add_mem hv (pow_mem ht 2),?_⟩
  linear_combination he-x^3*y*hh

theorem monomial (f : Frame A x y (N+2) (N+2)) (hs : 3 ≤ N)
    (hr : layerRank A 4 = 2) :
    ∃ z n v, Frame A x z (N+2) (N+2) ∧ 2 ≤ n ∧ n ≤ N ∧ (n < N → v ≠ 0) ∧
      (n = 2 → v = 1) ∧ x^2*(z^2-φ v*x^n) = 0 := by
  obtain ⟨z,V,g,hv,hz⟩ := square f hs hr
  obtain ⟨i,t,hu,ht,rfl⟩ := series_term g.gen.left g.stop hv
  by_cases hn : 2+i ≤ N
  · obtain ⟨Q,hq,hu',hh⟩ := inverse ht hu
    obtain ⟨T,hT,hT',he⟩ := series_root g.cut hq hu' (by decide : 0 < 2)
    refine ⟨T*z,2+i,1,change g hT hT',by omega,hn,fun _ ↦ one_ne_zero,fun _ ↦ rfl,?_⟩
    rw [map_one,pow_add,mul_pow,he]
    linear_combination Q*hz+x^4*x^i*hh
  refine ⟨z,N,0,g,by omega,le_rfl,by omega,by omega,?_⟩
  have hh := g.pure (by omega : N+2 < 4+i)
  rw [pow_add] at hh
  rw [map_zero]
  linear_combination hz+t*hh

def rhs {B : Type} [CommRing B] (ψ : ℂ →+* B) (X Y Z : B)
    (N : ℕ) (a p u q r : ℂ) : B :=
  ψ a*(X*Z)+ψ p*(X^N*Y)+ψ u*(X^(N+1)*Y)+ψ q*X^(N+1)+ψ r*X^(N+2)

/-- The three strings start with 1, y, and the remainder of the quadratic. -/
structure Main (A : LocalModel) (x y w : A.carrier) (N n : ℕ) (v a p u q r : ℂ) : Prop where
  gen : Gen A x y
  cut : maximal A^(N+3) = ⊥
  dim : finrank ℂ A.carrier = (N+3)+(N+2)+2
  big : 3 ≤ N
  lo : 2 ≤ n
  hi : n ≤ N
  nz : n < N → v ≠ 0
  rel : y^2 = w+algebraMap ℂ A.carrier v*x^n
  kill : x^2*w = 0
  prod : y*w = rhs (algebraMap ℂ A.carrier) x y w N a p u q r

theorem make (f : Frame A x y (N+2) (N+2)) (hs : 3 ≤ N) (hr : layerRank A 4 = 2)
    (hd : finrank ℂ A.carrier = (N+3)+(N+2)+2) :
    ∃ z w n v a p u q r, Main A x z w N n v a p u q r ∧ (n = 2 → v = 1) := by
  obtain ⟨z,n,v,g,hn,hl,hv,h₂,hz⟩ := monomial f hs hr
  let w := z^2-φ v*x^n
  let t := x^(n-2)*φ v
  have ht : t ∈ series A x :=
    mul_mem (pow_mem (series_x _ _) _) ((series A x).algebraMap_mem _)
  have hw : w = z^2-x*0*z-x^2*t := by
    unfold w t
    rw [← mul_assoc (x^2),← pow_add,Nat.add_sub_of_le hn];ring
  obtain ⟨C,hc,B,hb,D,hd',he⟩ := g.third (zero_mem _) ht hw hz
    (i := N) le_rfl (j := N+1) le_rfl
  obtain ⟨a,C,_,rfl⟩ := split_series hc
  obtain ⟨p,B,hB,rfl⟩ := split_series hb
  obtain ⟨u,B,_,rfl⟩ := split_series hB
  obtain ⟨q,D,hD,rfl⟩ := split_series hd'
  obtain ⟨r,D,_,rfl⟩ := split_series hD
  refine ⟨z,w,n,v,a,p,u,q,r,⟨g.gen,g.cut,hd,hs,hn,hl,hv,by unfold w;ring,hz,?_⟩,h₂⟩
  change x^2*w = 0 at hz
  unfold rhs
  linear_combination he+C*hz+B*g.cross+D*g.stop

theorem Main.scale (f : Main A x y w N n v a p u q r) (hc : c ≠ 0) :
    Main A x (φ c*y) ((φ c)^2*w) N n (c^2*v) (c*a) (c^2*p) (c^2*u) (c^3*q) (c^3*r) := by
  refine ⟨f.gen.scale ((isUnit_iff_ne_zero.mpr hc).map φ),f.cut,f.dim,f.big,f.lo,f.hi,
    fun hl ↦ mul_ne_zero (pow_ne_zero _ hc) (f.nz hl),?_,?_,?_⟩
  · rw [map_mul,map_pow,mul_pow,f.rel];ring
  · linear_combination (φ c)^2*f.kill
  have he := f.prod
  simp only [rhs,map_mul,map_pow] at he ⊢
  linear_combination (φ c)^3*he
end Last
end Obstruction
end HilbertModality.Binary.Lifting
