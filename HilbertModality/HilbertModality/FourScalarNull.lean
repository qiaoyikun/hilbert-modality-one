import HilbertModality.FourScalarPassive

/-! The zero first form and the effect of a transverse change of the distinguished axis. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {e : ℕ}
local notation (name := phiUFEmpty) "φ" => algebraMap ℂ A.carrier

section
variable {a c : ℂ}

structure EmptyForm (A : LocalModel) (e : ℕ) (x y z v w : A.carrier) (a b c : ℂ) : Prop
    extends Frame A e x y z v w where
  ww : w^2 = 0
  xy : x*y = algebraMap ℂ A.carrier a*w
  xz : x*z = algebraMap ℂ A.carrier b*w
  xv : x*v = algebraMap ℂ A.carrier c*w
  yw : y*w = 0
  zw : z*w = 0
  vw : v*w = 0
  top : ∃ d i j l m r : ℂ, y*y = algebraMap ℂ A.carrier d*x^e ∧
    y*z = algebraMap ℂ A.carrier i*x^e ∧ y*v = algebraMap ℂ A.carrier j*x^e ∧
    z*z = algebraMap ℂ A.carrier l*x^e ∧ z*v = algebraMap ℂ A.carrier m*x^e ∧
    v*v = algebraMap ℂ A.carrier r*x^e

namespace EmptyForm
variable {b : ℂ} (h : EmptyForm A e x y z v w a b c)
include h

theorem flip : EmptyForm A e x z y v w b a c := by
  obtain ⟨d,i,j,l,m,r,hd,hi,hj,hl,hm,hr⟩ := h.top
  exact ⟨⟨h.gen.flip,h.dim,h.cut,h.len,h.xw⟩,h.ww,h.xz,h.xy,h.xv,h.zw,h.yw,h.vw,
    l,i,m,d,j,r,hl,by rwa [mul_comm],hm,hd,hj,hr⟩

theorem rev : EmptyForm A e x y v z w a c b := by
  obtain ⟨d,i,j,l,m,r,hd,hi,hj,hl,hm,hr⟩ := h.top
  exact ⟨⟨h.gen.rev,h.dim,h.cut,h.len,h.xw⟩,h.ww,h.xy,h.xv,h.xz,h.yw,h.vw,h.zw,
    d,j,i,r,m,l,hd,hj,hi,hr,by rwa [mul_comm],hl⟩

theorem add (t : ℂ) : EmptyForm A e x y (z+φ t*y) v w a (b+t*a) c := by
  obtain ⟨d,i,j,l,m,r,hd,hi,hj,hl,hm,hr⟩ := h.top
  refine ⟨⟨(h.gen.flip.mix (φ t)).flip,h.dim,h.cut,h.len,h.xw⟩,
    h.ww,h.xy,?_,h.xv,h.yw,?_,h.vw,
    d,i+t*d,j,l+2*t*i+t^2*d,m+t*j,r,hd,?_,hj,?_,?_,hr⟩
  · rw [map_add,map_mul];linear_combination h.xz+φ t*h.xy
  · linear_combination h.zw+φ t*h.yw
  · rw [map_add,map_mul];linear_combination hi+φ t*hd
  · simp only [map_add,map_mul,map_ofNat,map_pow]
    linear_combination hl+2*φ t*hi+(φ t)^2*hd
  rw [map_add,map_mul];linear_combination hm+φ t*hj

theorem finish : OneDirection A := by
  have done {y z v a} (H : EmptyForm A e x y z v w a 0 0) : OneDirection A := by
    obtain ⟨d,i,j,l,m,r,hd,hi,hj,hl,hm,hr⟩ := H.top
    exact Small.finish (p := 0) (c := 0) (a := a) (e := e) (l := l) (m := m) (r := r)
      ⟨x,y,z,v,w,d,i,j,H.toFrame,.inr ⟨rfl,rfl⟩,H.ww,H.xy,by simpa using H.xz,
        by simpa using H.xv,by simp [H.yw],H.zw,H.vw,by simp [sq,hd],hi,hj,
        by rw [sq,hl],hm,by rw [sq,hr]⟩
  have aux {y z v a b c} (H : EmptyForm A e x y z v w a b c) (ha : a ≠ 0) :
      OneDirection A := by
    have h' := ((H.add (-b/a)).rev.add (-c/a)).rev
    rw [cancel ha,cancel ha] at h'
    exact done h'
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · subst b c;exact done h
      exact aux h.rev.flip hc
    exact aux h.flip hb
  exact aux h ha

end EmptyForm

end

variable {Q T : Mat} {a : Vec 3}

namespace Passive
variable {Y : Fin 3 → A.carrier}
open TrivSqZeroExt

def shear (Y : Fin 3 → A.carrier) (u : Vec 3) := ∑ i, φ (u i)*Y i

variable (h : Passive A e x Y w a Q T)
include h

theorem zero (hQ : Q = 0) : OneDirection A := by
  subst Q
  have hh (i j) : Y i*Y j = φ (T i j)*x^e := by simpa using h.yy i j
  exact EmptyForm.finish (show EmptyForm A e x (Y 0) (Y 1) (Y 2) w (a 0) (a 1) (a 2) from
    ⟨h.toFrame,h.ww,h.xy _,h.xy _,h.xy _,h.yw _,h.yw _,h.yw _,_,_,_,_,_,_,
      hh _ _,hh _ _,hh _ _,hh _ _,hh _ _,hh _ _⟩)

theorem nil : x*x^e = 0 := by
  rw [← pow_succ']
  have he := Ideal.pow_mem_pow h.gen.left (e+1)
  rwa [h.cut,Ideal.mem_bot] at he

theorem lower (i) : x^(e-1)*Y i = 0 := by
  have hh : x^2*Y i = 0 := by rw [sq,mul_assoc,h.xy,mul_left_comm,h.xw,mul_zero]
  exact Narrow.Drop.product_shift hh (by have := h.len;omega)

theorem top (i) : x^e*Y i = 0 := Narrow.Drop.product_shift (h.lower i) (by omega)

theorem shear_w (u) : shear Y u*w = 0 := by
  simp [shear,Finset.sum_mul,mul_assoc,h.yw]

theorem shear_y (u : Vec 3) (j) :
    shear Y u*Y j = φ (Q.mulVecLin u j)*w+φ (T.transpose.mulVecLin u j)*x^e := by
  simp only [shear,Finset.sum_mul,mul_assoc,h.yy _ j]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,map_sum,Finset.sum_mul,map_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.symm i j,Matrix.transpose_apply]
  ring

theorem shear_high (u) : x^(e-1)*shear Y u = 0 := by
  simp only [shear,Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_left_comm,h.lower,mul_zero]

end Passive
end HilbertModality.Quartet.Tail
