import HilbertModality.Triple

/-! The seven coefficients of the cubic multiplication table. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
variable {a b c d u v w : ℂ}

structure Table (A : LocalModel) (e : ℕ) (x y z : A.carrier) (a b c d u v w : ℂ) : Prop where
  gen : Gen A x y z
  xy : x^2*y = 0
  xz : x^2*z = 0
  yyy : y^3 = algebraMap ℂ A.carrier a * x^e
  yyz : y^2*z = algebraMap ℂ A.carrier b * x^e
  yzz : y*z^2 = algebraMap ℂ A.carrier c * x^e
  zzz : z^3 = algebraMap ℂ A.carrier d * x^e
  xyy : x*y^2 = algebraMap ℂ A.carrier u * x^e
  xyz : x*y*z = algebraMap ℂ A.carrier v * x^e
  xzz : x*z^2 = algebraMap ℂ A.carrier w * x^e

def Has (A : LocalModel) (e : ℕ) (a b c d u v w : ℂ) : Prop :=
  ∃ x y z, Table A e x y z a b c d u v w

theorem Has.flip (h : Has A e a b c d u v w) : Has A e d c b a w v u := by
  obtain ⟨x,y,z,h⟩ := h
  exact ⟨x,z,y,h.gen.flip,h.xz,h.xy,h.zzz,(mul_comm _ _).trans h.yzz,
    (mul_comm _ _).trans h.yyz,h.yyy,h.xzz,(mul_right_comm _ _ _).trans h.xyz,h.xyy⟩

theorem Has.mix (h : Has A e a b c d u v w) (t : ℂ) :
    Has A e (a+3*t*b+3*t^2*c+t^3*d) (b+2*t*c+t^2*d) (c+t*d) d
      (u+2*t*v+t^2*w) (v+t*w) w := by
  obtain ⟨x,y,z,h⟩ := h
  let φ := algebraMap ℂ A.carrier
  refine ⟨_,_,_,h.gen.mix (φ t),?_,h.xz,?_,?_,?_,h.zzz,?_,?_,h.xzz⟩
  all_goals simp only [φ,map_add,map_mul,map_pow,map_ofNat]
  · linear_combination h.xy + algebraMap ℂ A.carrier t*h.xz
  · linear_combination h.yyy + 3*algebraMap ℂ A.carrier t*h.yyz +
      3*(algebraMap ℂ A.carrier t)^2*h.yzz + (algebraMap ℂ A.carrier t)^3*h.zzz
  · linear_combination h.yyz + 2*algebraMap ℂ A.carrier t*h.yzz +
      (algebraMap ℂ A.carrier t)^2*h.zzz
  · linear_combination h.yzz + algebraMap ℂ A.carrier t*h.zzz
  · linear_combination h.xyy + 2*algebraMap ℂ A.carrier t*h.xyz +
      (algebraMap ℂ A.carrier t)^2*h.xzz
  · linear_combination h.xyz + algebraMap ℂ A.carrier t*h.xzz

theorem Has.scale (h : Has A e a b c d u v w) {t : ℂ} (ht : t ≠ 0) :
    Has A e (t^3*a) (t^2*b) (t*c) d (t^2*u) (t*v) w := by
  obtain ⟨x,y,z,h⟩ := h
  have hu := (isUnit_iff_ne_zero.mpr ht).map (algebraMap ℂ A.carrier)
  refine ⟨_,_,_,(h.gen.swap.scale hu).swap,?_,h.xz,?_,?_,?_,h.zzz,?_,?_,h.xzz⟩
  · linear_combination algebraMap ℂ A.carrier t*h.xy
  all_goals simp only [map_mul,map_pow,mul_pow]
  · linear_combination (algebraMap ℂ A.carrier t)^3*h.yyy
  · linear_combination (algebraMap ℂ A.carrier t)^2*h.yyz
  · linear_combination algebraMap ℂ A.carrier t*h.yzz
  · linear_combination (algebraMap ℂ A.carrier t)^2*h.xyy
  · linear_combination algebraMap ℂ A.carrier t*h.xyz

end HilbertModality.Ternary
