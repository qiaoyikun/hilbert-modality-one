import HilbertModality.QuarticLength

/-! Infinitesimal obstructions at a quadruple tangent through the seventh power. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Infinitesimal
variable {a b c f g h i j k A B C F G H I J K R S : ℂ} {D : ℂ →+ ℂ}

/-- Equations on a linear functional killing the infinitesimal coordinate changes.
The letters in the second block are its nine values, in order of total degree.
The last two are the values on the auxiliary monomials $x^2y^3,x^3y^3$. -/
structure Polar (a b c f g h i j k A B C F G H I J K R S : ℂ) : Prop where
  e : a*A+b*B+c*C+2*(f*F+g*G+h*H)+3*(i*I+j*J+k*K) = 0
  w : 2*a*A+3*b*B+4*c*C+2*f*F+3*g*G+4*h*H+2*i*I+3*j*J+4*k*K = 0
  ex : a*F+b*G+c*H+2*(f*I+g*J+h*K) = 0
  wx : 2*a*F+3*b*G+4*c*H+2*f*I+3*g*J+4*h*K = 0
  ey : a*S+b*F+c*G+2*(g*I+h*J) = 0
  xx : a*I+b*J+c*K = 0
  xy : b*I+c*J = 0
  yy : c*I = 0
  t : 3*a*R+4*b*A+5*c*B+4*f*S+5*g*F+6*h*G+6*j*I+7*k*J = 0
  tx : 3*a*S+4*b*F+5*c*G+5*g*I+6*h*J = 0
  ty : 4*b*S+5*c*F+6*h*I = 0
  r : 4*R = 2*a*G+2*f*J+b*H+g*K
  s : 4*S = 2*a*J+b*K

def Test (a b c f g h i j k A B C F G H I J K : ℂ) (D : ℂ →+ ℂ) : Prop :=
  D a*A+D b*B+D c*C+D f*F+D g*G+D h*H+D i*I+D j*J+D k*K = 0

theorem Polar.c5 (o : Polar a b c f g h i j k A B C F G H I J K R S)
    (hc : c ≠ 0) (hA : A = 0) : Test a b c f g h i j k A B C F G H I J K D := by
  obtain ⟨he,_,ex,_,_,xx,xy,yy,t,tx,ty,hr,hs⟩ := o
  have hI := (mul_eq_zero.mp yy).resolve_left hc
  simp [hI,hc] at xy
  simp [hI,xy,hc] at xx
  simp [xy,xx] at hs
  simp [hI,hs,hc] at ty
  simp [hI,xy,hs,ty,hc] at tx
  simp [hI,xy,xx,ty,tx,hc] at ex
  simp [tx,xy,xx,ex] at hr
  simp [hr,hA,hs,ty,tx,hI,xy,hc] at t
  simp [hA,t,ty,tx,ex,hI,xy,xx,hc] at he
  simp [Test,hA,t,he,ty,tx,ex,hI,xy,xx]

theorem Polar.b4 (o : Polar a b 0 f g h i j k A B C F G H I J K R S)
    (hb : b ≠ 0) (hH : H = 0) : Test a b 0 f g h i j k A B C F G H I J K D := by
  obtain ⟨he,_,ex,_,ey,xx,xy,_,t,_,ty,hr,hs⟩ := o
  simp [hb] at xy
  simp [xy,hb] at xx
  simp [xy,hb] at ty
  simp [ty,xx,hb] at hs
  simp [ty,xy,xx,hb] at ey
  simp [ey,xy,xx,hs,hb] at ex
  simp [ex,xx,hH,hs] at hr
  simp [hr,ty,ey,ex,xy,xx,hb] at t
  simp [t,ey,ex,hH,xy,xx,hs,hb] at he
  simp [Test,t,he,ey,ex,hH,xy,xx,hs]

theorem Polar.c6 (o : Polar 0 0 0 f g h i j k A B C F G H I J K R S)
    (hh : h ≠ 0) (hF : F = 0) : Test 0 0 0 f g h i j k A B C F G H I J K D := by
  obtain ⟨he,_,ex,_,_,_,_,_,t,tx,ty,_,hs⟩ := o
  simp [hh] at ty
  simp [ty,hh] at tx
  simp [ty,tx,hh] at ex
  simp at hs
  simp [ty,tx,hs,hF,hh] at t
  simp [ty,tx,ex,hF,t,hh] at he
  simp [Test,hF,t,he,ty,tx,ex]

theorem Polar.b5 (o : Polar 0 0 0 f g 0 i j k A B C F G H I J K R S)
    (hg : g ≠ 0) (hK : K = 0) : Test 0 0 0 f g 0 i j k A B C F G H I J K D := by
  obtain ⟨he,_,ex,_,_,_,_,_,t,tx,_,_,hs⟩ := o
  simp [hg] at tx
  simp [tx,hg] at ex
  simp at hs
  simp [tx,ex,hs,hg] at t
  simp [tx,ex,t,hK,hg] at he
  simp [Test,t,he,tx,ex,hK]

theorem Polar.a4 (o : Polar 0 0 0 f 0 0 i j k A B C F G H I J K R S)
    (hf : f ≠ 0) (hJ : J = 0) : Test 0 0 0 f 0 0 i j k A B C F G H I J K D := by
  have hI : I = 0 := by simpa [hf] using o.ex
  have hK : k*K = 0 := by linear_combination o.w-o.e+i*hI
  have hF : F = 0 := by simpa [hI,hJ,hK,hf] using o.e
  rcases mul_eq_zero.mp hK with hk|hK <;> simp [Test,hF,hI,hJ, *]

theorem Polar.last (o : Polar 0 0 0 0 0 0 i j k A B C F G H I J K R S)
    (hI : I = 0) : Test 0 0 0 0 0 0 i j k A B C F G H I J K D := by
  have hK : k*K = 0 := by linear_combination o.w-o.e+i*hI
  have hJ : j*J = 0 := by simpa [hI,hK] using o.e
  rcases mul_eq_zero.mp hJ with hj|hJ <;>
    rcases mul_eq_zero.mp hK with hk|hK <;> simp [Test,hI, *]

theorem leib_nat (hD : Leibniz D) (n : ℕ) : D n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,map_add,ih,hD.one,zero_add]

theorem Polar.a3 (o : Polar a 0 0 f g h i j k A B C F G H I J K R S)
    (ha : a ≠ 0) (hr : a*a+4*h = 0) (hK : K = 0) (hD : Leibniz D) :
    Test a 0 0 f g h i j k A B C F G H I J K D := by
  have hI : I = 0 := by simpa [ha] using o.xx
  have hj : g*J = 0 := by linear_combination 2*o.ex-o.wx-2*f*hI
  have hF : F = 0 := by simpa [hj,hK,hI,ha] using o.ex
  have ht : g*G+3*j*J = 0 := by
    linear_combination 2*o.e-o.w-4*i*hI-2*f*hF-2*k*hK
  have hG : g*G = 0 := by
    rcases mul_eq_zero.mp hj with hg|hJ
    · rw [hg,zero_mul]
    simpa [hJ] using ht
  have hJ : j*J = 0 := by simpa [hG] using ht
  have deriv (b c : ℂ) (he : b*c = 0) : D b*c = 0 := by
    rcases mul_eq_zero.mp he with rfl|rfl <;> simp
  have hs := congrArg D hr
  have hd : D 4 = 0 := leib_nat hD 4
  rw [map_add,hD a a,hD 4 h,hd,map_zero] at hs
  have he : a*A+2*h*H = 0 := by
    linear_combination o.e-2*f*hF-2*hG-3*i*hI-3*hJ-3*k*hK
  simp only [Test,hF,hI,hK,deriv _ _ hG,deriv _ _ hJ,map_zero,mul_zero,zero_mul,
    add_zero,zero_add]
  apply mul_left_cancel₀ ha
  rw [mul_zero]
  linear_combination D a*he+a*H*hs/4-D a*H*hr/2

theorem coupled {d t r : ℂ} (hD : Leibniz D) (ha : a ≠ 0) (hr : a*a+4*h ≠ 0)
    (da : D a = d*a) (dh : D h = 2*d*h) (ht : a*t+2*h = 0)
    (hs : 6*(a*a+4*h)*r+3*a+20*t = 0) :
    D t = d*t ∧ D r = -d*r := by
  have d2 : D 2 = 0 := leib_nat hD 2
  have d3 : D 3 = 0 := leib_nat hD 3
  have d4 : D 4 = 0 := leib_nat hD 4
  have d6 : D 6 = 0 := leib_nat hD 6
  have d20 : D 20 = 0 := leib_nat hD 20
  have hh := congrArg D ht
  rw [map_add,hD a t,hD 2 h,d2,map_zero,da,dh] at hh
  have dt : D t = d*t := by
    apply mul_left_cancel₀ ha
    linear_combination hh-2*d*ht
  refine ⟨dt,?_⟩
  have hd := congrArg D hs
  simp only [map_add,hD _ _,d3,d6,d4,d20,map_zero,da,dh,dt] at hd
  apply mul_left_cancel₀ hr
  linear_combination (hd-d*hs)/6

theorem Polar.nonresonant {d : ℂ} (o : Polar a 0 0 f g h i j k A B C F G H I J K R S)
    (ha : a ≠ 0) (hr : a*a+4*h ≠ 0) (hD : Leibniz D)
    (da : D a = d*a) (dh : D h = 2*d*h) :
    Test a 0 0 f g h i j k A B C F G H I J K D := by
  let t := -(2*h)/a
  have ht : a*t+2*h = 0 := by unfold t;field_simp;ring
  let r := -(3*a+20*t)/(6*(a*a+4*h))
  have hs : 6*(a*a+4*h)*r+3*a+20*t = 0 := by
    rw [show 6*(a*a+4*h)*r = -(3*a+20*t) from
      mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hr)]
    ring
  have hI : I = 0 := by simpa [ha] using o.xx
  have hJ : J = 0 := by
    apply mul_left_cancel₀ hr
    rw [mul_zero]
    linear_combination 2*o.ey-a*o.s/2-4*g*hI
  have hS : S = 0 := by simpa [hJ] using o.s
  have hF : F = t*K := by
    apply mul_left_cancel₀ ha
    linear_combination o.ex-K*ht-2*f*hI-2*g*hJ
  have hG : G = r*g*K := by
    apply mul_left_cancel₀ hr
    linear_combination (4*o.t-3*a*o.r-16*f*hS-20*g*hF-24*j*hI-
      (28*k+6*a*f)*hJ-g*K*hs)/6
  have hK : (2*f*t+g*r*g+2*k)*K = 0 := by
    linear_combination 2*o.e-o.w-4*i*hI-3*j*hJ-2*f*hF-g*hG
  have hd : (2*D f*t+2*f*(d*t)+D g*r*g+g*(-d*r)*g+g*r*D g+2*D k)*K = 0 := by
    rcases mul_eq_zero.mp hK with hh|hh
    · obtain ⟨dt,dr⟩ := coupled hD ha hr da dh ht hs
      have d2 : D 2 = 0 := leib_nat hD 2
      have he := congrArg D hh
      simp only [map_add,hD _ _,d2,map_zero,dt,dr] at he
      linear_combination K*he
    rw [hh,mul_zero]
  simp only [Test,map_zero,da,dh,hI,hJ,hF,hG]
  linear_combination d*o.e-2*d*f*hF-2*d*g*hG-3*d*i*hI-3*d*j*hJ+hd/2-3*d*hK/2
end HilbertModality.Binary.Four
