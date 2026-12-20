import HilbertModality.BinaryObstruction

/-! Common cubic and its Jacobian for a drop to scalar layers. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {D : ℂ →+ ℂ} {a b d : ℂ}
local notation (name := phiCTForm) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}
variable {u v t p q j : ℂ}

namespace Tail
variable {m : ℕ} {S T : A.carrier}

def poly {B : Type} [CommRing B] (ψ : ℂ →+* B) (x y : B) (s : ℕ)
    (a b t u q p v : ℂ) : B :=
  ψ a*(x*y^2)+ψ b*(x^2*y)+ψ t*(x^2*y^2)+ψ u*(x^3*y)+
    ψ q*x^(s+2)+ψ p*x^(s+3)+ψ v*x^(s+4)

def cubic (x y : A.carrier) (s : ℕ) (a b t u q p v : ℂ) : Jac A where
  left := -((φ a+2*φ t*x)*y^2+(2*φ b*x+3*φ u*x^2)*y+
    (↑s+2)*φ q*x^(s+1)+(↑s+3)*φ p*x^(s+2)+(↑s+4)*φ v*x^(s+3))
  right := 3*y^2-2*(φ a*x+φ t*x^2)*y-(φ b*x^2+φ u*x^3)

def along (x y : A.carrier) (s : ℕ) (a b t u q p v : ℂ) : Flux A :=
  atWord a (x*y^2)+atWord b (x^2*y)+atWord t (x^2*y^2)+atWord u (x^3*y)+
    atWord q (x^(s+2))+atWord p (x^(s+3))+atWord v (x^(s+4))

def first (x y : A.carrier) (m : ℕ) : Jac A := ⟨(↑m+1)*x^m*y,x^(m+1)⟩

theorem first_eq (h : x^(m+1)*y = 0) (ht : (first x y m).apply S T = 0) :
    tau A x S^(m+1)*tau A y T = 0 := by
  rw [tau_vel,vel_next]
  refine TrivSqZeroExt.ext h ?_
  change x^(m+1)*T+(↑m+1)*x^m*S*y = 0
  simp only [first,Jac.apply] at ht
  linear_combination ht

set_option maxHeartbeats 950000 in
theorem cubic_eq (hD : Leibniz D)
    (hy : y^3 = poly φ x y s a b t u q p v)
    (he : (cubic x y s a b t u q p v).apply S T = along x y s a b t u q p v D) :
    tau A y T^3 = poly (twisted A hD) (tau A x S) (tau A y T) s a b t u q p v := by
  refine TrivSqZeroExt.ext hy ?_
  simp only [poly,tau_vel,fst_mul,snd_mul,tau_fst,tau_snd,smul_eq_mul,snd_add,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,twF,twS,
    vel,Nat.pred_succ,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  simp only [cubic,Jac.apply,along,LinearMap.add_apply,atWord_apply] at he
  linear_combination he

/-- Relations shared by a direct drop and a single intervening two. -/
structure Band (A : LocalModel) (x y : A.carrier) (s : ℕ) (d a b t u q p v : ℂ) : Prop where
  gen : Gen A x y
  long : 2 ≤ s
  cut : x^(s+5) = 0
  xy : x^4*y = 0
  top : x^3*y^2 = algebraMap ℂ A.carrier d*x^(s+4)
  eq : y^3 = poly (algebraMap ℂ A.carrier) x y s a b t u q p v

def eta (s : ℕ) : ℂ := if s = 2 then 1 else 0

def theta (s : ℕ) : ℂ := if s = 3 then 1 else 0

namespace Band

theorem erase (f : Band A x y s d a b t u q p v) {j : ℕ} (hj : 4 ≤ j) : x^j*y = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [pow_add,mul_assoc,f.xy,mul_zero]

theorem sy (f : Band A x y s d a b t u q p v) : x^(s+1)*y = φ (eta s)*(x^3*y) := by
  have hs := f.long
  unfold eta
  split
  · subst s;simp
  rw [f.erase (by omega),map_zero,zero_mul]

theorem syy (f : Band A x y s d a b t u q p v) :
    x^s*y^2 = φ (eta s)*(x^2*y^2)+φ (theta s*d)*x^(s+4) := by
  have hs := f.long
  unfold eta theta
  split_ifs with h h' h'
  · omega
  · subst s;simp
  · subst s;simpa using f.top
  simp only [map_zero,zero_mul,add_zero]
  linear_combination y*f.erase (by omega : 4 ≤ s)

theorem syy' (f : Band A x y s d a b t u q p v) :
    x^(s+1)*y^2 = φ (eta s*d)*x^(s+4) := by
  rw [map_mul];linear_combination y*f.sy+φ (eta s)*f.top

theorem one (f : Band A x y s d a b t u q p v) :
    x*y^3 = φ a*(x^2*y^2)+φ b*(x^3*y)+φ q*x^(s+3)+φ (t*d+p)*x^(s+4) := by
  have he := f.eq
  unfold poly at he
  rw [map_add,map_mul]
  linear_combination x*he+φ t*f.top+φ u*f.xy+φ v*f.cut

theorem two (f : Band A x y s d a b t u q p v) :
    x^2*y^3 = φ (a*d+q)*x^(s+4) := by
  have he := f.one
  simp only [map_add,map_mul] at he ⊢
  linear_combination x*he+φ a*f.top+φ b*f.xy+(φ t*φ d+φ p)*f.cut

theorem three (f : Band A x y s d a b t u q p v) : x^3*y^3 = 0 := by
  linear_combination x*f.two+φ (a*d+q)*f.cut

theorem four (f : Band A x y s d a b t u q p v) :
    y^4 = φ (a^2+b)*(x^2*y^2)+φ (a*b)*(x^3*y)+φ (a*q)*x^(s+3)+
      φ (2*a*t*d+a*p+t*q+u*d)*x^(s+4) := by
  have hs := f.long
  have he := f.eq
  unfold poly at he
  have h₁ := f.one
  have h₂ := f.two
  simp only [map_add,map_mul,map_pow,map_ofNat] at h₁ h₂ ⊢
  linear_combination y*he+φ a*h₁+φ t*h₂+φ u*f.top+φ q*f.erase (by omega : 4 ≤ s+2)+
    φ p*f.erase (by omega : 4 ≤ s+3)+φ v*f.erase (by omega : 4 ≤ s+4)

end Band

theorem Jac_shift (j : Jac A) (S T x : A.carrier) :
    j.apply (x*S) (x*T) = x*j.apply S T := by unfold Jac.apply;ring

theorem Band.shift (f : Band A x y s d a b t u q p v) (A₁ B₁ T₁ U₁ Q₁ P₁ V₁ : ℂ) :
    x*poly φ x y s A₁ B₁ T₁ U₁ Q₁ P₁ V₁ =
      poly φ x y s 0 0 A₁ B₁ 0 Q₁ (P₁+d*T₁) := by
  simp only [poly,map_zero,map_add,map_mul]
  linear_combination φ T₁*f.top+φ U₁*f.xy+φ V₁*f.cut

theorem dilateX (x y : A.carrier) (s : ℕ) (a b t u q p v : ℂ) :
    (cubic x y s a b t u q p v).apply x 0 =
      poly φ x y s (-a) (-2*b) (-2*t) (-3*u)
        (-(↑s+2)*q) (-(↑s+3)*p) (-(↑s+4)*v) := by
  simp only [Jac.apply,cubic,poly,map_neg,map_mul,map_ofNat,map_natCast,map_add]
  ring

theorem Band.dilateY (f : Band A x y s d a b t u q p v) :
    (cubic x y s a b t u q p v).apply 0 y =
      poly φ x y s a (2*b) t (2*u) (3*q) (3*p) (3*v) := by
  have he := f.eq
  unfold poly at he
  simp only [Jac.apply,cubic,poly,map_mul,map_ofNat]
  linear_combination 3*he

theorem Band.tilt (f : Band A x y s d a b t u q p v) :
    (cubic x y s a b t u q p v).apply y 0 =
      poly φ x y s (-(a^2+2*b)) (-a*b) (-3*a*t-3*u)
        (-a*u-2*b*t-(↑s+2)*q*eta s) (-a*q) (-a*p-2*t*q) (-a*v-2*t*(t*d+p)) := by
  have he := f.eq
  have hs := f.long
  unfold poly at he
  have hh := f.one
  simp only [Jac.apply,cubic,poly,map_neg,map_mul,map_ofNat,map_add,map_sub,map_natCast,
    map_pow] at hh ⊢
  linear_combination -φ a*he-2*φ t*hh-(↑s+2)*φ q*f.sy-
    (↑s+3)*φ p*f.erase (by omega : 4 ≤ s+2)-(↑s+4)*φ v*f.erase (by omega : 4 ≤ s+3)

namespace Band
variable (f : Band A x y s d a b t u q p v)
include f

theorem quad :
    (cubic x y s a b t u q p v).apply 0 (y^2) =
      poly φ x y s 0 0 (a^2+2*b) (a*b) 0 (a*q) (2*a*t*d+a*p+t*q+2*u*d) := by
  have h₁ := f.one
  have h₂ := f.two
  have h₄ := f.four
  simp only [Jac.apply,cubic,poly,map_zero,map_add,map_mul,map_pow,map_ofNat] at h₁ h₂ h₄ ⊢
  linear_combination 3*h₄-2*φ a*h₁-2*φ t*h₂-φ u*f.top

theorem trans :
    (cubic x y s a b t u q p v).apply 0 (x^s) =
      poly φ x y s 0 0 (3*eta s) (-2*a*eta s) (-b) (-u) (3*theta s*d) := by
  have h₁ := f.syy
  have hs := f.long
  simp only [Jac.apply,cubic,poly,map_neg,map_mul,map_zero,map_ofNat] at h₁ ⊢
  linear_combination 3*h₁-2*φ a*f.sy-2*φ t*f.erase (by omega : 4 ≤ s+2)

theorem transOne :
    (cubic x y s a b t u q p v).apply 0 (x^(s+1)) =
      poly φ x y s 0 0 0 0 0 (-b) (3*d*eta s-u) := by
  rw [pow_succ',← mul_zero x,Jac_shift,f.trans,f.shift]
  congr 1;ring

theorem transTwo :
    (cubic x y s a b t u q p v).apply 0 (x^(s+2)) =
      poly φ x y s 0 0 0 0 0 0 (-b) := by
  rw [pow_succ' x (s+1),← mul_zero x,Jac_shift,f.transOne,f.shift,mul_zero,add_zero]

theorem dxOne :
    (cubic x y s a b t u q p v).apply (x^2) 0 =
      poly φ x y s 0 0 (-a) (-2*b) 0 (-(↑s+2)*q) (-(↑s+3)*p-2*d*t) := by
  rw [pow_succ',pow_one,← mul_zero x,Jac_shift,dilateX,f.shift]
  congr 1
  ring

theorem dyOne :
    (cubic x y s a b t u q p v).apply 0 (x*y) =
      poly φ x y s 0 0 a (2*b) 0 (3*q) (3*p+d*t) := by
  rw [← mul_zero x,Jac_shift,f.dilateY,f.shift]

theorem dxTwo :
    (cubic x y s a b t u q p v).apply (x^3) 0 =
      poly φ x y s 0 0 0 0 0 0 (-(↑s+2)*q-d*a) := by
  rw [pow_succ',← mul_zero x,Jac_shift,f.dxOne,f.shift]
  congr 1
  ring

theorem dyTwo :
    (cubic x y s a b t u q p v).apply 0 (x^2*y) =
      poly φ x y s 0 0 0 0 0 0 (3*q+d*a) := by
  rw [pow_succ',pow_one,mul_assoc,← mul_zero x,Jac_shift,f.dyOne,f.shift]

theorem quadOne :
    (cubic x y s a b t u q p v).apply 0 (x*y^2) =
      poly φ x y s 0 0 0 0 0 0 (a*q+d*(a^2+2*b)) := by
  rw [← mul_zero x,Jac_shift,f.quad,f.shift]

theorem tiltOne :
    (cubic x y s a b t u q p v).apply (x*y) 0 =
      poly φ x y s 0 0 (-(a^2+2*b)) (-a*b) 0 (-a*q) (-a*p-2*t*q-d*(3*a*t+3*u)) := by
  rw [← mul_zero x,Jac_shift,f.tilt,f.shift]
  congr 1
  ring
end Band
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
