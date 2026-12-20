import HilbertModality.NetGenerator

/-! Lifting the scalar-tail presentation via a spanning set and linearized products. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGSize) "φ" => algebraMap ℂ A.carrier

inductive Part {R : Type} [CommRing R] (ψ : ℂ →+* R) (X W V : R) : R → Prop
| zero : Part ψ X W V 0
| left : Part ψ X W V W
| right : Part ψ X W V V
| pow (n : ℕ) : Part ψ X W V (X^n)
| add {u v} : Part ψ X W V u → Part ψ X W V v → Part ψ X W V (u+v)
| mul (a : ℂ) {u} : Part ψ X W V u → Part ψ X W V (ψ a*u)

theorem Part.next {R : Type} [CommRing R] {ψ : ℂ →+* R} {X W V t : R} (h : Part ψ X W V t)
    (hw : X*W = 0) (hv : X*V = 0) : Part ψ X W V (X*t) := by
  induction h with
  | zero => rw [mul_zero];exact .zero
  | left => rw [hw];exact .zero
  | right => rw [hv];exact .zero
  | pow n => rw [← pow_succ'];exact .pow _
  | add _ _ a b => rw [mul_add];exact .add a b
  | mul a _ h => rw [mul_left_comm];exact .mul a h

theorem bound {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y Z W V : R}
    (hx : X^(e+1) = 0) (hw : X*W = 0) (hv : X*V = 0)
    (h₁ : Part ψ X W V (X*Y)) (h₂ : Part ψ X W V (X*Z))
    (h₃ : Part ψ X W V (Y*W)) (h₄ : Part ψ X W V (Y*V))
    (h₅ : Part ψ X W V (Z*W)) (h₆ : Part ψ X W V (Z*V))
    (h₇ : Part ψ X W V (Y*Y)) (h₈ : Part ψ X W V (Y*Z))
    (h₉ : Part ψ X W V (Z*Z)) :
    BoundSize ψ {X,Y,Z} (e+5) := by
  letI := ψ.toAlgebra
  let f : Fin (e+1) ⊕ Fin 4 → R := Sum.elim (fun i ↦ X^i.val) ![Y,Z,W,V]
  let S := Submodule.span ℂ (Set.range f)
  have pure (i : ℕ) : X^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (not_lt.mp hi) hx]
    exact S.zero_mem
  have bas (i : Fin 4) : ![Y,Z,W,V] i ∈ S := Submodule.subset_span ⟨.inr i,rfl⟩
  have mem {u} (h : Part ψ X W V u) : u ∈ S := by
    induction h with
    | zero => exact S.zero_mem
    | left => exact bas 2
    | right => exact bas 3
    | pow => exact pure _
    | add _ _ a b => exact S.add_mem a b
    | mul a _ h => exact S.smul_mem a h
  have mid {T} (ht : T ∈ S) (hh : Part ψ X W V (X*T)) (i : ℕ) : T*X^i ∈ S := by
    cases i with
    | zero => rwa [pow_zero,mul_one]
    | succ i =>
      rw [mul_comm]
      apply mem
      induction i with
      | zero => rw [pow_one];exact hh
      | succ i ih => rw [pow_succ',mul_assoc];exact ih.next hw hv
  apply size f (by simp) (by simpa using pure 0)
  rintro u (hu|hu|hu) (i|i) <;> subst u
  · change X*X^i.val ∈ S
    rw [← pow_succ'];exact pure _
  · fin_cases i
    · exact mem h₁
    · exact mem h₂
    · exact hw.symm ▸ S.zero_mem
    exact hv.symm ▸ S.zero_mem
  · exact mid (bas 0) h₁ i.val
  · fin_cases i
    · exact mem h₇
    · exact mem h₈
    · exact mem h₃
    exact mem h₄
  · exact mid (bas 1) h₂ i.val
  fin_cases i
  · exact mem (mul_comm Y Z ▸ h₈)
  · exact mem h₉
  · exact mem h₅
  exact mem h₆

namespace Base
variable (h : Base A e x y z)
include h

open TrivSqZeroExt Quartet.Tail

theorem lift (hD : Leibniz D) {u p q r t : A.carrier} (k : Ends A e x w v)
    (hx : x^e*u = 0) (hw : x*r+u*w = 0) (hv : x*t+u*v = 0)
    (h₀ : let X := tau A x u
          let Y := tau A y p
          let Z := tau A z q
          let W := tau A w r
          let V := tau A v t
          let ψ := twisted A hD
          Part ψ X W V (X*Y) ∧ Part ψ X W V (X*Z) ∧
          Part ψ X W V (Y*W) ∧ Part ψ X W V (Y*V) ∧
          Part ψ X W V (Z*W) ∧ Part ψ X W V (Z*V) ∧
          Part ψ X W V (Y*Y) ∧ Part ψ X W V (Y*Z) ∧ Part ψ X W V (Z*Z)) :
    Lifts A D := by
  apply lifts hD (s := {tau A x u,tau A y p,tau A z q}) h.dim (gen_three h.gen h.cut)
  · rintro a (ha|ha|ha)
    · exact ⟨tau A x u,by simp,ha.symm⟩
    · exact ⟨tau A y p,by simp,ha.symm⟩
    exact ⟨tau A z q,by simp,ha.symm⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h₀
  refine bound _ ?_ (tau_zero k.xw hw) (tau_zero k.xv hv) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  apply TrivSqZeroExt.ext
  · rw [fst_pow,tau_fst,pow_succ',h.nil,fst_zero]
  rw [snd_pow,tau_fst,tau_snd,Nat.pred_succ,smul_eq_mul,hx,smul_zero,snd_zero]

theorem high {u : A.carrier} {d : ℂ} (hx : x^(e-1)*u = 0) :
    (tau A x (φ d*x+u))^e = tau A (x^e) (φ (e*d)*x^e) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by have := h.len;omega : 1 ≤ e)
  let e := i+1
  apply TrivSqZeroExt.ext
  · rw [fst_pow,tau_fst,tau_fst]
  have he := Narrow.Drop.radial (A := A) x d e
  rw [Narrow.Drop.Power,snd_pow,tau_fst,tau_snd,smul_eq_mul] at he
  rw [snd_pow,tau_fst,tau_snd,smul_eq_mul,mul_add,Nat.pred_eq_sub_one,hx,add_zero,tau_snd]
  exact he

end Base

open TrivSqZeroExt

abbrev Ok (hD : Leibniz D) (x w v X W V : A.carrier) :=
  Part (twisted A hD) (tau A x X) (tau A w W) (tau A v V)

variable {X Y Z W V P T : A.carrier} {a b c d : ℂ}

theorem zero (hD : Leibniz D) (hy : y*z = 0) (hz : y*Z+Y*z = 0) :
    Ok hD x w v X W V (tau A y Y*tau A z Z) := by
  rw [Quartet.Tail.tau_zero hy hz]
  exact .zero

theorem top (hD : Leibniz D) (ht : (tau A x X)^e = tau A (x^e) T)
    (hy : y*z = x^e) (hz : y*Z+Y*z = T) :
    Ok hD x w v X W V (tau A y Y*tau A z Z) := by
  rw [Quartet.Tail.tau_mul,hy,hz,← ht]
  exact .pow _

theorem pair (hD : Leibniz D) (ht : (tau A x X)^e = tau A (x^e) T)
    (hy : y*z = φ a*w+φ b*v+φ c*x^e)
    (hz : y*Z+Y*z = φ a*W+φ (D a)*w+(φ b*V+φ (D b)*v)+(φ c*T+φ (D c)*x^e)) :
    Ok hD x w v X W V (tau A y Y*tau A z Z) := by
  let ψ := twisted A hD
  have hu : tau A y Y*tau A z Z = ψ a*tau A w W+ψ b*tau A v V+ψ c*(tau A x X)^e := by
    rw [ht];exact TrivSqZeroExt.ext hy hz
  rw [hu]
  exact .add (.add (.mul _ .left) (.mul _ .right)) (.mul _ (.pow _))

theorem full (hD : Leibniz D) (ht : (tau A x X)^e = tau A (x^e) T)
    (hp : (tau A x X)^(e-1) = tau A (x^(e-1)) P)
    (hy : y*z = φ a*w+φ b*v+φ c*x^e+φ d*x^(e-1))
    (hz : y*Z+Y*z = φ a*W+φ (D a)*w+(φ b*V+φ (D b)*v)+(φ c*T+φ (D c)*x^e)+
      (φ d*P+φ (D d)*x^(e-1))) :
    Ok hD x w v X W V (tau A y Y*tau A z Z) := by
  let ψ := twisted A hD
  have hu : tau A y Y*tau A z Z =
      ψ a*tau A w W+ψ b*tau A v V+ψ c*(tau A x X)^e+ψ d*(tau A x X)^(e-1) := by
    rw [ht,hp];exact TrivSqZeroExt.ext hy hz
  rw [hu]
  exact .add (.add (.add (.mul _ .left) (.mul _ .right)) (.mul _ (.pow _))) (.mul _ (.pow _))
end HilbertModality.Ternary.Net
