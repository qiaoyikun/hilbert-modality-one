import HilbertModality.FourScalarLift

/-! Equations for the active case and the case of a zero transverse quadratic form. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUFReduced) "φ" => algebraMap ℂ A.carrier
variable {p a c d i j l m r : ℂ}

structure Reduced (A : LocalModel) (e : ℕ) (x y z v w : A.carrier)
    (p a c d i j l m r : ℂ) : Prop extends Frame A e x y z v w where
  kind : p = 1 ∨ p = 0 ∧ c = 0
  ww : w^2 = 0
  xy : x*y = algebraMap ℂ A.carrier a*w
  xz : x*z = 0
  xv : x*v = 0
  yw : y*w = algebraMap ℂ A.carrier p*x^e
  zw : z*w = 0
  vw : v*w = 0
  yy : y^2 = algebraMap ℂ A.carrier c*w + algebraMap ℂ A.carrier d*x^e +
    algebraMap ℂ A.carrier (p*a)*x^(e-1)
  yz : y*z = algebraMap ℂ A.carrier i*x^e
  yv : y*v = algebraMap ℂ A.carrier j*x^e
  zz : z^2 = algebraMap ℂ A.carrier l*x^e
  zv : z*v = algebraMap ℂ A.carrier m*x^e
  vv : v^2 = algebraMap ℂ A.carrier r*x^e

def Small (A : LocalModel) (e : ℕ) (p a c l m r : ℂ) : Prop :=
  ∃ x y z v w d i j, Reduced A e x y z v w p a c d i j l m r

theorem Reduced.rev (h : Reduced A e x y z v w p a c d i j l m r) :
    Reduced A e x y v z w p a c d j i r m l :=
  ⟨⟨h.gen.rev,h.dim,h.cut,h.len,h.xw⟩,h.kind,h.ww,h.xy,h.xv,h.xz,h.yw,h.vw,h.zw,
    h.yy,h.yv,h.yz,h.vv,by rw [mul_comm,h.zv],h.zz⟩

theorem Reduced.plus (h : Reduced A e x y z v w p a c d i j l m r) (t : ℂ) :
    Reduced A e x y (z+φ t*v) v w p a c d (i+t*j) j (l+2*t*m+t^2*r) (m+t*r) r := by
  refine ⟨⟨h.gen.plus (φ t),h.dim,h.cut,h.len,h.xw⟩,h.kind,h.ww,h.xy,?_,h.xv,h.yw,?_,
    h.vw,h.yy,?_,h.yv,?_,?_,h.vv⟩
  · linear_combination h.xz+φ t*h.xv
  · linear_combination h.zw+φ t*h.vw
  · rw [map_add,map_mul];linear_combination h.yz+φ t*h.yv
  · simp only [map_add,map_mul,map_ofNat,map_pow]
    linear_combination h.zz+2*φ t*h.zv+(φ t)^2*h.vv
  rw [map_add,map_mul];linear_combination h.zv+φ t*h.vv

theorem tau_static (x : A.carrier) (e : ℕ) : (tau A x 0)^e = tau A (x^e) 0 :=
  tau_pow (mul_zero _)

theorem tau_zero {u t : A.carrier} (h : y*z = 0) (hd : y*t+u*z = 0) :
    tau A y u*tau A z t = 0 := by rw [tau_mul,h,hd];rfl

theorem tau_coeff {u t : A.carrier} (hD : Leibniz D) (h : y*z = φ c*w)
    (hd : y*t+u*z = φ c*v+φ (D c)*w) :
    tau A y u*tau A z t = twisted A hD c*tau A w v := by
  rw [tau_mul,h,hd];rfl

theorem tau_top {u t s : A.carrier} (hD : Leibniz D) (h : y*z = φ c*x^e)
    (hd : y*t+u*z = φ (D c)*x^e) :
    Inside (twisted A hD) (tau A x 0) (tau A w s) (tau A y u*tau A z t) := by
  rw [tau_coeff (v := 0) hD h (by rw [hd,mul_zero,zero_add]),← tau_static]
  exact .mul c (.pow _)

theorem tau_scale {b f : ℂ} {s : A.carrier} (hD : Leibniz D) (h : y*z = φ c*x^e)
    (hd : D c = (b+f)*c) :
    Inside (twisted A hD) (tau A x 0) (tau A w s) (tau A y (φ b*y)*tau A z (φ f*z)) := by
  apply tau_top hD h
  rw [hd,map_mul,map_add]
  linear_combination (φ b+φ f)*h

theorem tau_shift {b f g : ℂ} {s : A.carrier} (hD : Leibniz D) (h : y*z = φ c*x^e)
    (hw : w*z = 0) (hd : D c = (b+f)*c) :
    Inside (twisted A hD) (tau A x 0) (tau A w s)
      (tau A y (φ b*y+φ g*w)*tau A z (φ f*z)) := by
  apply tau_top hD h
  rw [hd,map_mul,map_add]
  linear_combination (φ b+φ f)*h+φ g*hw

namespace Reduced
variable (h : Reduced A e x y z v w p a c d i j l m r)
include h

theorem liftSmall (hD : Leibniz D) (B E G f g k : ℂ)
    (hp : (B+G)*p = 0) (ha : D a = (B-G)*a) (hc : D c = (2*B-G)*c)
    (hd : D d = 2*B*d+2*f*p) (hi : D i = (B+E)*i+g*p) (hj : D j = (B+E)*j+k*p)
    (hl : D l = (E+E)*l) (hm : D m = (E+E)*m) (hr : D r = (E+E)*r) :
    Lifts A D := by
  have h₀ : D p = 0 := by rcases h.kind with he|⟨he,_⟩ <;> simp [he,hD.one]
  have h₁ : D (p*a) = 2*B*(p*a) := by
    rw [hD p a,h₀,ha]
    linear_combination -a*hp
  apply h.toFrame.lift hD 0 (φ B*y+φ f*w) (φ E*z+φ g*w) (φ E*v+φ k*w) (φ G*w)
    (mul_zero _) (by linear_combination φ G*h.xw)
  refine ⟨⟨a,tau_coeff hD h.xy ?_⟩,⟨0,?_⟩,⟨0,?_⟩,tau_top hD h.yw ?_,?_,?_,?_,
    tau_top hD h.yz ?_,tau_top hD h.yv ?_,tau_top hD (show z*z = _ by rw [← sq,h.zz]) ?_,
    tau_top hD h.zv ?_,tau_top hD (show v*v = _ by rw [← sq,h.vv]) ?_⟩
  · rw [ha,map_mul,map_sub];linear_combination φ B*h.xy+φ f*h.xw
  · rw [map_zero,zero_mul];apply tau_zero h.xz;linear_combination φ E*h.xz+φ g*h.xw
  · rw [map_zero,zero_mul];apply tau_zero h.xv;linear_combination φ E*h.xv+φ k*h.xw
  · have he := congrArg φ hp
    rw [map_mul,map_add,map_zero] at he
    rw [h₀,map_zero,zero_mul]
    linear_combination (φ B+φ G)*h.yw + φ f*h.ww + x^e*he
  · rw [tau_zero h.zw (by linear_combination (φ E+φ G)*h.zw + φ g*h.ww)]
    exact .zero
  · rw [tau_zero h.vw (by linear_combination (φ E+φ G)*h.vw + φ k*h.ww)]
    exact .zero
  · let ψ := twisted A hD
    have he : tau A y (φ B*y+φ f*w)*tau A y (φ B*y+φ f*w) =
        ψ c*tau A w (φ G*w) + ψ d*(tau A x 0)^e + ψ (p*a)*(tau A x 0)^(e-1) := by
      rw [tau_static,tau_static]
      apply TrivSqZeroExt.ext
      · exact (sq y).symm.trans h.yy
      change y*(φ B*y+φ f*w)+(φ B*y+φ f*w)*y =
        φ c*(φ G*w)+φ (D c)*w+(φ d*0+φ (D d)*x^e)+(φ (p*a)*0+φ (D (p*a))*x^(e-1))
      rw [hc,hd,h₁]
      have h₂ := h.yy
      simp only [map_mul,map_sub,map_ofNat,map_add] at h₂ ⊢
      linear_combination 2*φ B*h₂+2*φ f*h.yw
    rw [he]
    exact .add (.add (.mul c .out) (.mul d (.pow _))) (.mul _ (.pow _))
  · simp only [hi,map_add,map_mul]
    linear_combination (φ B+φ E)*h.yz + φ g*h.yw + φ f*h.zw
  · simp only [hj,map_add,map_mul]
    linear_combination (φ B+φ E)*h.yv + φ k*h.yw + φ f*h.vw
  · rw [hl,map_mul,map_add]
    linear_combination 2*φ E*h.zz + 2*φ g*h.zw
  · rw [hm,map_mul,map_add]
    linear_combination 2*φ E*h.zv + φ k*h.zw + φ g*h.vw
  rw [hr,map_mul,map_add]
  linear_combination 2*φ E*h.vv + 2*φ k*h.vw

end Reduced
end HilbertModality.Quartet.Tail
