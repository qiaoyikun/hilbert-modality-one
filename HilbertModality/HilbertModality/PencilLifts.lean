import HilbertModality.PencilCorrections
import HilbertModality.PencilFactor

/-! Spanning sets for lifted relations and the exterior changes of generators. -/
noncomputable section
namespace HilbertModality.Ternary.Pencil
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {s n : ℕ} {D : ℂ →+ ℂ} {a b c d l g : ℂ}
local notation (name := phiUGShear) "φ" => algebraMap ℂ A.carrier

theorem shear (x y : A.carrier) (t a b c d : ℂ) :
    cubic φ (a-t*b+t^2*c-t^3*d) (b-2*t*c+3*t^2*d) (c-3*t*d) d x (y+φ t*x) =
      cubic φ a b c d x y := by
  simp only [cubic,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem Outer.slide (h : Outer A a b c d) (t : ℂ) :
    Outer A (a-t*b+t^2*c-t^3*d) (b-2*t*c+3*t^2*d) (c-3*t*d) d := by
  obtain ⟨x,y,z,h,hx,hy⟩ := h
  refine ⟨_,_,_,(h.swap.add (φ t)).swap,hx,?_⟩
  rw [shear,add_mul,mul_assoc,hx,mul_zero,add_zero,hy]

theorem links (hn : maximal A^4 = ⊥) (h : Gen A x y z) (hx : x*z = φ g*y^3) :
    z*x^2 = 0 ∧ z*x*y = 0 := by
  have hm : x*z ∈ maximal A^3 := by
    rw [hx];exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid 3)
  exact ⟨by linear_combination vanish hn h.left hm,by linear_combination vanish hn h.mid hm⟩

theorem Inner.slide (hn : maximal A^4 = ⊥) (h : Inner A a b c d l g) (t : ℂ) :
    Inner A (a-t*b+t^2*c-t^3*d) (b-2*t*c+3*t^2*d) (c-3*t*d) d (l+6*g*t) g := by
  obtain ⟨x,y,z,h,hx,hz⟩ := h
  let q := -adjust (A := A) (g*t^3) (3*g*t^2) (3*g*t) x y
  have hq : q ∈ maximal A^2 := Submodule.neg_mem _ (adjust_mem h _ _ _)
  have hs := (h.swap.add (φ t)).swap
  obtain ⟨ha,hb⟩ := links hn h hx
  refine ⟨_,_,_,(Defect.perturb hn hs.flip.swap hq).swap.flip,?_,?_⟩
  · simp only [q,adjust,map_mul,map_pow,map_ofNat]
    linear_combination hx
  rw [shear]
  have hv : q*(y+φ t*x)^2 = 0 := Defect.vanish hn hq (Ideal.pow_mem_pow hs.mid 2)
  have hw := Defect.vanish hn hq hq
  rw [add_mul z q ((y+φ t*x)^2),hv,add_zero,add_mul z q, mul_add, mul_add q, hw]
  simp only [q,adjust,map_mul,map_add,map_pow,map_ofNat]
  linear_combination hz+(2*φ g*φ t^3-(φ l+6*φ g*φ t)*φ t^2)*ha +
    (6*φ g*φ t^2-2*(φ l+6*φ g*φ t)*φ t)*hb

section
open TrivSqZeroExt

def Deep (A : LocalModel) (n : ℕ) (u : Thick A) :=
  u.fst ∈ maximal A^n ∧ u.snd ∈ maximal A^n

namespace Deep
variable {u v : Thick A} {m : ℕ}

theorem start (hx : x ∈ maximal A) (hy : y ∈ maximal A) : Deep A 1 (tau A x y) := by
  simpa [Deep] using And.intro hx hy

theorem add (hu : Deep A m u) (hv : Deep A m v) : Deep A m (u+v) :=
  ⟨Ideal.add_mem _ hu.1 hv.1,Ideal.add_mem _ hu.2 hv.2⟩

theorem mul (hu : Deep A m u) (hv : Deep A n v) : Deep A (m+n) (u*v) := by
  rw [Deep,pow_add,fst_mul,snd_mul,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  exact ⟨Ideal.mul_mem_mul hu.1 hv.1,Ideal.add_mem _ (Ideal.mul_mem_mul hu.1 hv.2)
    (Ideal.mul_mem_mul hu.2 hv.1)⟩

theorem any (u : Thick A) : Deep A 0 u := by simp [Deep,Ideal.one_eq_top]

theorem times (u : Thick A) (hv : Deep A n v) : Deep A n (u*v) := by
  simpa only [zero_add] using (any u).mul hv

theorem pow (hu : Deep A 1 u) (n : ℕ) : Deep A n (u^n) := by
  induction n with
  | zero => exact any _
  | succ n ih => rw [pow_succ];exact ih.mul hu

theorem zero (hn : maximal A^(n+1) = ⊥) (h : Deep A (n+1) u) : u = 0 := by
  rw [Deep,hn,Ideal.mem_bot,Ideal.mem_bot] at h
  exact TrivSqZeroExt.ext h.1 h.2

theorem form (hx : Deep A 1 u) (hy : Deep A 1 v) (ψ : ℂ →+* Thick A) (a b c d : ℂ) :
    Deep A 3 (cubic ψ a b c d u v) :=
  (((times _ (hx.pow 3)).add ((times _ (hx.pow 2)).mul hy)).add
    ((times _ hx).mul (hy.pow 2))).add (times _ (hy.pow 3))

end Deep

end

section
variable {X Y Z W R : Thick A}

set_option maxHeartbeats 800000 in
theorem bound (ψ : ℂ →+* Thick A) (hn : maximal A^4 = ⊥)
    (hx : Deep A 1 X) (hy : Deep A 1 Y) (hz : Deep A 1 Z)
    (hw : (W = Y ∧ R = Z) ∨ (W = Z ∧ R = Y))
    (hxz : X*Z = ψ g*Y^3) (hrz : R*Z = cubic ψ a b c d X Y + ψ l*(Z*W^2)) :
    BoundSize ψ {X,Y,Z} 13 := by
  letI : Algebra ℂ (Thick A) := ψ.toAlgebra
  letI : Module ℂ (Thick A) := Algebra.toModule
  let f : Fin 13 → Thick A :=
    ![1,X,Y,Z,X^2,X*Y,Y^2,Z*W,X^3,X^2*Y,X*Y^2,Y^3,Z*W^2]
  let S := Submodule.span ℂ (Set.range f)
  have bas (i : Fin 13) : f i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have cf {v} (a : ℂ) (h : v ∈ S) : ψ a*v ∈ S := S.smul_mem a h
  have h₁ : X*Z ∈ S := by rw [hxz];exact cf _ (bas 11)
  have h₂ : R*Z ∈ S := by
    rw [hrz,cubic,mul_assoc (ψ b),mul_assoc (ψ c)]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (cf _ (bas 8)) (cf _ (bas 9)))
      (cf _ (bas 10))) (cf _ (bas 11))) (cf _ (bas 12))
  have h₃ : Deep A 1 W := hw.elim (fun h ↦ h.1.symm ▸ hy) fun h ↦ h.1.symm ▸ hz
  have h₄ : Deep A 3 (X*Z) := by rw [hxz];exact .times _ (hy.pow 3)
  have h₅ : Deep A 3 (R*Z) := by
    rw [hrz]
    exact (hx.form hy _ _ _ _ _).add (.times _ (hz.mul (h₃.pow 2)))
  have kill {u v : Thick A} (hu : Deep A 1 u) (hv : Deep A 3 v) : u*v ∈ S := by
    rw [Deep.zero hn (hu.mul hv)]
    exact S.zero_mem
  have h₆ : Y*Z ∈ S ∧ Z*Z ∈ S ∧ Y^2*Z ∈ S ∧ Y*(Z*W) ∈ S ∧ Z*(Z*W) ∈ S := by
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨?_,h₂,?_,?_,?_⟩
      · rw [mul_comm];exact bas 7
      · rw [mul_comm];exact bas 12
      · rw [mul_left_comm,← sq];exact bas 12
      rw [← mul_assoc,mul_comm];exact kill hy h₅
    refine ⟨h₂,bas 7,?_,?_,?_⟩
    · rw [sq,mul_assoc];exact kill hy h₅
    · rw [← mul_assoc,mul_comm];exact kill hz h₅
    rw [← sq];exact bas 12
  obtain ⟨hyz,hzz,hyz',hyw,hzw⟩ := h₆
  have h₇ : X*(Z*W) ∈ S := by rw [← mul_assoc,mul_comm];exact kill h₃ h₄
  have h₈ : Z*(X*Y) ∈ S := by
    rw [mul_comm, mul_right_comm, mul_comm]
    exact kill hy h₄
  apply size f (by simp) (bas 0)
  rintro u (hu|hu|hu) i <;> subst u <;> fin_cases i
  · change X*(1) ∈ S
    rw [mul_one];exact bas 1
  · change X*(X) ∈ S
    rw [← sq];exact bas 4
  · change X*(Y) ∈ S
    exact bas 5
  · change X*(Z) ∈ S
    exact h₁
  · change X*(X^2) ∈ S
    rw [← pow_succ'];exact bas 8
  · change X*(X*Y) ∈ S
    rw [← mul_assoc,← sq];exact bas 9
  · change X*(Y^2) ∈ S
    exact bas 10
  · change X*(Z*W) ∈ S
    exact h₇
  · change X*(X^3) ∈ S
    exact kill hx (hx.pow 3)
  · change X*(X^2*Y) ∈ S
    exact kill hx ((hx.pow 2).mul hy)
  · change X*(X*Y^2) ∈ S
    exact kill hx (hx.mul (hy.pow 2))
  · change X*(Y^3) ∈ S
    exact kill hx (hy.pow 3)
  · change X*(Z*W^2) ∈ S
    exact kill hx (hz.mul (h₃.pow 2))
  · change Y*(1) ∈ S
    rw [mul_one];exact bas 2
  · change Y*(X) ∈ S
    rw [mul_comm];exact bas 5
  · change Y*(Y) ∈ S
    rw [← sq];exact bas 6
  · change Y*(Z) ∈ S
    exact hyz
  · change Y*(X^2) ∈ S
    rw [mul_comm];exact bas 9
  · change Y*(X*Y) ∈ S
    rw [mul_left_comm,← sq];exact bas 10
  · change Y*(Y^2) ∈ S
    rw [← pow_succ'];exact bas 11
  · change Y*(Z*W) ∈ S
    exact hyw
  · change Y*(X^3) ∈ S
    exact kill hy (hx.pow 3)
  · change Y*(X^2*Y) ∈ S
    exact kill hy ((hx.pow 2).mul hy)
  · change Y*(X*Y^2) ∈ S
    exact kill hy (hx.mul (hy.pow 2))
  · change Y*(Y^3) ∈ S
    exact kill hy (hy.pow 3)
  · change Y*(Z*W^2) ∈ S
    exact kill hy (hz.mul (h₃.pow 2))
  · change Z*(1) ∈ S
    rw [mul_one];exact bas 3
  · change Z*(X) ∈ S
    rw [mul_comm];exact h₁
  · change Z*(Y) ∈ S
    rw [mul_comm];exact hyz
  · change Z*(Z) ∈ S
    exact hzz
  · change Z*(X^2) ∈ S
    rw [sq,mul_left_comm,mul_comm Z X];exact kill hx h₄
  · change Z*(X*Y) ∈ S
    exact h₈
  · change Z*(Y^2) ∈ S
    rw [mul_comm];exact hyz'
  · change Z*(Z*W) ∈ S
    exact hzw
  · change Z*(X^3) ∈ S
    exact kill hz (hx.pow 3)
  · change Z*(X^2*Y) ∈ S
    exact kill hz ((hx.pow 2).mul hy)
  · change Z*(X*Y^2) ∈ S
    exact kill hz (hx.mul (hy.pow 2))
  · change Z*(Y^3) ∈ S
    exact kill hz (hy.pow 3)
  · change Z*(Z*W^2) ∈ S
    exact kill hz (hz.mul (h₃.pow 2))

end

variable {X Y Z : A.carrier}
open TrivSqZeroExt

theorem lift (h : Gen A x y z) (ha : HasHilbert A Syzygy.H) (hD : Leibniz D)
    (hx : X ∈ maximal A) (hy : Y ∈ maximal A) (hz : Z ∈ maximal A)
    {W R : Thick A}
    (hw : (W = tau A y Y ∧ R = tau A z Z) ∨ (W = tau A z Z ∧ R = tau A y Y))
    (hxz : tau A x X*tau A z Z = twisted A hD g*(tau A y Y)^3)
    (hrz : R*tau A z Z = cubic (twisted A hD) a b c d (tau A x X) (tau A y Y) +
      twisted A hD l*(tau A z Z*W^2)) : Lifts A D := by
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  apply lifts hD (s := {tau A x X,tau A y Y,tau A z Z})
    (show finrank ℂ A.carrier = 13 from ha.finrank_sum) (gen_three h hn)
  · rintro v (hv|hv|hv)
    · exact ⟨tau A x X,by simp,hv.symm⟩
    · exact ⟨tau A y Y,by simp,hv.symm⟩
    exact ⟨tau A z Z,by simp,hv.symm⟩
  exact bound _ hn (.start h.left hx) (.start h.mid hy) (.start h.right hz) hw hxz hrz

theorem Outer.move (ha : HasHilbert A Syzygy.H) (h : Outer A a b c d)
    (hD : Leibniz D) {s t w : ℂ}
    (h₁ : D a = (t+w-3*s)*a) (h₂ : D b = (w-2*s)*b)
    (h₃ : D c = (w-s-t)*c) (h₄ : D d = (w-2*t)*d) :
    Lifts A D := by
  obtain ⟨x,y,z,h,hx,hy⟩ := h
  refine lift (a := a) (b := b) (c := c) (d := d) (g := 0) (l := 0) h ha hD
    (Ideal.mul_mem_left _ (φ s) h.left) (Ideal.mul_mem_left _ (φ t) h.mid)
    (Ideal.mul_mem_left _ (φ w) h.right) (.inr ⟨rfl,rfl⟩) ?_ ?_
  · rw [map_zero,zero_mul]
    exact Quartet.Tail.tau_zero hx (by linear_combination (φ s+φ w)*hx)
  rw [map_zero,zero_mul,add_zero]
  refine TrivSqZeroExt.ext hy ?_
  simp only [cubic,twisted,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    fst_add,fst_mul,fst_pow,snd_add,snd_mul,snd_pow,tau_fst,tau_snd,
    smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,
    h₁,h₂,h₃,h₄,map_add,map_sub,map_mul,map_ofNat]
  unfold cubic at hy
  norm_num
  linear_combination (φ t+φ w)*hy
end HilbertModality.Ternary.Pencil
