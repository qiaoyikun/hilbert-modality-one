import HilbertModality.BinaryCubicVelocity

/-! The penultimate mixed term when the final exponent is three times its order plus two. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n s : ℕ} {a b d l : ℂ}
local notation (name := phiBTPen) "φ" => algebraMap ℂ A.carrier

namespace Strip
open Adapt
variable {w U P : A.carrier} {r : ℕ}

structure Pen (A : LocalModel) (x y w : A.carrier) (n s r : ℕ) (a b d l : ℂ) : Prop
    extends Base A x y w n s a b where
  branch : Branch n s r
  hn : n = r+2
  hs : s+1 = 2*r
  hr : 3 ≤ r
  hd : d ≠ 0
  hy : y^2 = w+x^r*y+algebraMap ℂ A.carrier d*x^(2*r)+
    algebraMap ℂ A.carrier l*x^(2*r+1)

namespace Pen
theorem prev (f : Pen A x y w n s r a b d l) :
    x^(r+1)*y^2 = φ d*x^(n+s)+φ l*x^(n+s+1) := by
  have hn := f.hn
  have hs := f.hs
  have hr := f.hr
  have hh := f.toBase.mix (by omega : n < r+1+r)
  rw [pow_add] at hh
  rw [show n+s = r+1+2*r by omega,pow_add x (r+1) (2*r),pow_succ x (r+1+2*r),
    pow_add x (r+1) (2*r)]
  have he := f.hy
  rw [pow_succ x (2*r)] at he
  linear_combination x^(r+1)*he+f.toBase.out (i := r+1) (by omega)+hh

theorem endSq (f : Pen A x y w n s r a b d l) :
    x^n*y^2 = φ d*x^(n+s+1) := by
  have hh := f.prev
  have hz := f.toBase.vanish
  rw [pow_succ x (n+s+1)] at hz
  rw [pow_succ x (n+s)] at hh hz ⊢
  rw [show x^n = x^(r+1)*x by rw [f.hn];exact pow_succ x (r+1)]
  linear_combination x*hh+φ l*hz

theorem endCoeff (f : Pen A x y w n s r a b d l) (U : A.carrier) :
    ∃ u, U*x^(n+s+1) = φ u*x^(n+s+1) := by
  obtain ⟨u,hu⟩ := A.sub_scalar_mem U
  have hh := Ideal.mul_mem_mul hu (Ideal.pow_mem_pow f.gen.left (n+s+1))
  rw [← pow_succ',f.cut,Ideal.mem_bot,sub_mul,sub_eq_zero] at hh
  exact ⟨u,hh⟩

theorem baseMotion (f : Pen A x y w n s r a b d l) :
    Motion A x y w n s r a d l (3*a*d) 0 0 w (2*y*w) := by
  have hh : y*(y*w) = φ a*φ d*x^(n+s+1) := by
    linear_combination y*f.prod+φ a*f.endSq+φ b*f.toBase.mix (i := n+s+1) (by omega)
  have hw : w^2 = φ a*φ d*x^(n+s+1) := by
    have hr := f.hr
    linear_combination hh-w*f.hy-y*f.toBase.out (by omega : 0 < r)-
      φ d*f.toBase.out (by omega : 0 < 2*r)-φ l*f.toBase.out (by omega : 0 < 2*r+1)
  refine ⟨by simp,by simp [f.toBase.out],by linear_combination 2*y*f.kill,?_,?_⟩
  · simp only [map_mul,map_ofNat,vel_zero]
    linear_combination 2*hh+hw-φ a*f.toBase.out (by have := f.big;omega : 0 < n)
  simp only [vel_zero,map_zero]
  linear_combination -f.toBase.out f.branch.pos

theorem solve (f : Pen A x y w n s r a b d l) :
    ∃ Z, let L := -φ a*x+x^2*Z
         let Q := φ d*x^(2*r)+φ l*x^(2*r+1)
         2*Q*L-x^r*(-(↑n+1)*φ d*x^s)-↑r*x^(r-1)*Q-φ (-2*a*d)*x^(2*r+1) = -φ b*x^(n+s) := by
  let U := φ d+x*φ l
  have hu : IsUnit U := by
    apply unit_of_close (A := A) ((isUnit_iff_ne_zero.mpr f.hd).map φ)
    unfold U
    rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ f.gen.left)
  obtain ⟨Z,hZ⟩ := Narrow.Drop.solve ((unit_two A).mul hu)
    (2*φ a*φ l - (↑n+1)*φ d*x^(r-3)+↑r*U*x^(r-3)-φ b*x^(r-1))
  refine ⟨Z,?_⟩
  have hr := f.hr
  have hs := f.hs
  have hn := f.hn
  have he : x^r*x^s = x^(2*r)*x^2*x^(r-3) := by
    simp only [← pow_add];congr 1;omega
  have hh : x^(r-1) = x^2*x^(r-3) := by rw [← pow_add];congr 1;omega
  have ht : x^(n+s) = x^(2*r)*x^2*x^(r-1) := by
    simp only [← pow_add];congr 1;omega
  unfold U at hZ
  simp only [map_mul,map_neg,map_ofNat,pow_succ x (2*r)]
  linear_combination x^(2*r)*x^2*hZ + (↑n+1)*φ d*he -
    ↑r*x^(2*r)*(φ d+x*φ l)*hh+φ b*ht

theorem linear (f : Pen A x y w n s r a b d l) (Z : A.carrier) :
    ∃ J, let L := -φ a*x+x^2*Z
         2*(-(↑n+1)*φ d*x^s)+x^r*L-↑r*x^(r-1)*x^r-
           φ d*↑(2*r)*x^s-φ l*↑(2*r+1)*x^(2*r) =
             -φ a*x^(r+1)+x^n*J := by
  have hn := f.hn
  have hs := f.hs
  have hr := f.hr
  refine ⟨Z+x^(s-n)*(-2*(↑n+1)*φ d-↑r-φ d*↑(2*r)-φ l*↑(2*r+1)*x),?_⟩
  have hh : x^(r-1)*x^r = x^s := by rw [← pow_add];congr 1;omega
  have ht : x^n*x^(s-n) = x^s := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have he : x^(2*r) = x^s*x := by rw [← hs,pow_succ]
  have h₂ : x^r*x^2 = x^n := by rw [← pow_add,hn]
  simp only [he,pow_succ x r]
  linear_combination Z*h₂-↑r*hh+(2*(↑n+1)*φ d+↑r+φ d*↑(2*r)+φ l*↑(2*r+1)*x)*ht

set_option maxHeartbeats 1300000 in
theorem correction (f : Pen A x y w n s r a b d l) :
    ∃ L J, L*w = 0 ∧ L*x^n*y = 0 ∧
      let T := -(↑n+1)*φ d*x^s+L*y
      let W := -φ a*x^(r+1)*y-φ b*x^(n+s)+x^n*J*y
      2*y*T = W+(x^r*T+vel x y r*y)+φ d*vel x y (2*r)+
        φ l*vel x y (2*r+1)+φ (-2*a*d)*x^(2*r+1) := by
  obtain ⟨Z,hz⟩ := f.solve
  obtain ⟨J,hj⟩ := f.linear Z
  let L := -φ a*x+x^2*Z
  have hw : L*w = 0 := by
    unfold L;linear_combination (-φ a+x*Z)*f.kill
  have hc := f.cross
  rw [pow_succ] at hc
  refine ⟨L,J,hw,by unfold L;linear_combination (-φ a+x*Z)*hc,?_⟩
  rw [show vel x y r = ↑r*x^(r-1)*y by rw [vel,Nat.pred_eq_sub_one],
    show vel x y (2*r) = ↑(2*r)*x^s*y by
      rw [vel,Nat.pred_eq_sub_one,show 2*r-1 = s by have := f.hs;omega],vel,Nat.pred_succ]
  have ht := f.toBase.out (by have := f.hr;omega : 0 < r-1)
  linear_combination (2*L-↑r*x^(r-1))*f.hy + 2*hw - ↑r*ht + y*hj+hz

theorem mixMotion (f : Pen A x y w n s r a b d l) :
    ∃ B T W, Motion A x y w n s r a d l B (-2*a*d) y T W := by
  obtain ⟨L,J,hw,hxy,he⟩ := f.correction
  obtain ⟨j,hj⟩ := f.endCoeff J
  have hn := f.hn
  have hr := f.hr
  have hs := f.hs
  let T := -(↑n+1)*φ d*x^s+L*y
  let W := -φ a*x^(r+1)*y-φ b*x^(n+s)+x^n*J*y
  have ht : x^n*T = -(↑n+1)*φ d*x^(n+s) := by
    unfold T;rw [pow_add];linear_combination hxy
  have h₁ : T*w = 0 := by
    unfold T
    linear_combination -(↑n+1)*φ d*f.toBase.out (by omega : 0 < s)+y*hw
  refine ⟨-(↑n+1)*a*l+d*j,T,W,f.toBase.mix (by omega),?_,?_,?_,he⟩
  · rw [pow_succ',mul_assoc x,ht]
    have hh := f.endSq
    rw [pow_succ x (n+s)] at hh
    linear_combination (↑n+1)*hh
  · unfold W
    have hh : x^(r+1)*x = x^n := by rw [← pow_succ,hn]
    have hh' := f.cross
    rw [pow_succ] at hh'
    linear_combination f.prod-φ a*y*hh+J*hh'
  rw [ht,h₁,vel,Nat.pred_eq_sub_one,show n-1 = r+1 by omega]
  simp only [map_add,map_mul,map_neg,map_natCast,map_one]
  unfold W
  linear_combination -φ a*(↑n+1)*f.prev+J*f.endSq+φ d*hj-
    φ b*f.toBase.mix (by omega : n < n+s)

theorem zeroMotion (f : Pen A x y w n s r 0 b d l) (hl : l ≠ 0) :
    ∃ S T W, Motion A x y w n s r 0 d l d 0 S T W := by
  have hn := f.hn
  have hr := f.hr
  have hs := f.hs
  obtain ⟨F,hF⟩ := Narrow.Drop.solve ((isUnit_iff_ne_zero.mpr hl).map φ)
    (2*(φ d+x*φ l))
  let H := x*F
  let L := ↑r*H+x^2
  have hw : L*w = 0 := by
    unfold L H
    linear_combination (↑r*F+x)*f.kill
  refine ⟨H*x,L*y,x^n*y,?_,?_,?_,?_,?_⟩
  · unfold H
    have he := f.toBase.vanish
    rw [pow_succ x (n+s+1),pow_succ x (n+s)] at he
    linear_combination F*he
  · have hh := f.cross
    rw [pow_succ] at hh
    linear_combination (L+(↑n+1)*H)*hh
  · have hh := f.cross
    rw [pow_succ] at hh
    linear_combination hh+H*f.kill
  · rw [map_zero]
    linear_combination f.endSq+y*hw
  rw [vel_self,vel_self,vel_self,map_zero,show x^n = x^r*x^2 by rw [← pow_add,hn]]
  have he := f.hy
  rw [pow_succ x (2*r)] at he ⊢
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  unfold L H
  linear_combination 2*(↑r*x*F+x^2)*he+2*hw-x^(2*r)*x^2*hF

theorem finishZero (f : Pen A x y w n s r 0 b d l) : OneDirection A := by
  by_cases hl : l = 0
  · subst l
    apply tip f.toBase f.branch _ f.hs f.hd
    simpa using f.hy
  obtain ⟨S,T,W,h⟩ := f.zeroMotion hl
  apply oneParameter d
  intro D hD hd
  let F := -rate l D
  let B := D b-(3*↑r-(↑n+s+1))*F*b
  apply (h.mul (B/d)).lift f.toBase f.hy hD F (by simp) _ hd
  · rw [zero_mul,add_zero,neg_neg,recover]
  rw [mul_div_cancel₀ _ f.hd]
  unfold B;ring

theorem finish (f : Pen A x y w n s r a b d l) : OneDirection A := by
  by_cases ha : a = 0
  · subst a
    exact f.finishZero
  obtain ⟨B,T,W,h⟩ := f.mixMotion
  apply oneParameter d
  intro D hD hd
  let F := rate a D/(2*↑r-↑n)
  have he : D a = (2*↑r-↑n)*F*a := by
    unfold F
    rw [mul_div_cancel₀ _ f.branch.first,recover]
  let t := (D l+F*l)/(-2*a*d)
  let u := (D b-(3*↑r-(↑n+s+1))*F*b-B*t)/(3*a*d)
  apply ((h.mul t).add (f.baseMotion.mul u)).lift f.toBase f.hy hD F he _ hd
  · rw [zero_mul,add_zero,show -2*a*d*t = D l+F*l from mul_div_cancel₀ _ (by simp [ha,f.hd])]
    ring
  unfold u
  rw [mul_div_cancel₀ _ (by simp [ha,f.hd] : 3*a*d ≠ 0)]
  ring

theorem normal (f : Base A x y w n s a b) (h : Branch n s r) (hn : n = r+2)
    (hs : s+1 = 2*r) (hr : 3 ≤ r) (hd : d ≠ 0) (hu : U ∈ series A x)
    (hy : y^2 = w+x^r*y+x^(2*r)*(φ d+x*U)) : OneDirection A := by
  obtain ⟨l,V,hv,rfl⟩ := split_series hu
  let L := φ d+x*φ l
  have hL : L ∈ series A x := add_mem ((series A x).algebraMap_mem _)
    (mul_mem (series_x _ _) ((series A x).algebraMap_mem _))
  have hl : IsUnit L := by
    apply unit_of_close (A := A) ((isUnit_iff_ne_zero.mpr hd).map φ)
    unfold L
    rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ f.gen.left)
  obtain ⟨Z,hz,_,he⟩ := inverse hL hl
  obtain ⟨P,hp,hh⟩ := flatten f.cut f.gen.left one_ne_zero (by decide : 0 < 2)
    (mul_mem hz hv)
  obtain ⟨v,T,_,ht⟩ := split_series hp
  have hp' : Res A x P v := by intro z h;rw [ht];linear_combination T*h
  have ht : x^n*y^2 = φ d*x^(n+s+1) := by
    let W := φ d+x*(φ l+x*V)
    have hh := f.squareEnd (U := 1) (V := W) h.pos (by rw [hs,mul_one];exact hy)
    exact hh.trans (f.top ((Res.const d).sum (by
      intro z hz;rw [map_zero];linear_combination (φ l+x*V)*hz)))
  obtain ⟨W,g,hw⟩ := discard f h hp' ht hy
  apply finish (a := a) (b := b+v*d) (x := x) (d := d) (l := l)
    ⟨g,h,hn,hs,hr,hd,?_⟩
  rw [show n-r = 2 by omega] at hw ⊢
  rw [map_one] at hh
  unfold L at he
  rw [pow_succ x (2*r)]
  linear_combination hw+x^(2*r)*(φ d+x*φ l)*hh-x^(2*r)*x^2*V*(1+x^2*P)^2*he
end Pen
end Strip
end HilbertModality.Binary.Lifting
