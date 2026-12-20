import HilbertModality.OneRelation
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.LinearCombination

/-! Simultaneous changes of coordinates for two ternary quadrics. -/
noncomputable section
namespace HilbertModality.Conics
open Module

abbrev W := ℂ × ℂ
abbrev V := ℂ × W
abbrev Form := V →ₗ[ℂ] V →ₗ[ℂ] ℂ
abbrev Pair := V → W

def InvertibleMap {U : Type} [AddCommGroup U] [Module ℂ U] (f : U → U) : Prop :=
  ∃ e : U ≃ₗ[ℂ] U, ∀ v, e v = f v

theorem gl {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (f : U → U) (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ (a : ℂ) x, f (a • x) = a • f x)
    (hz : ∀ x, f x = 0 → x = 0) : InvertibleMap f := by
  let F : U →ₗ[ℂ] U := ⟨⟨f,ha⟩,hs⟩
  have hi : Function.Injective F := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hz)
  exact ⟨LinearEquiv.ofInjectiveEndo F hi,fun _ ↦ rfl⟩

theorem lower {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) :
    InvertibleMap (fun u : W ↦ (a*u.1,b*u.2+c*u.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y⟩ h
    simp [Prod.ext_iff,ha,hb] at h
    obtain ⟨rfl,h⟩ := h
    simp [hb] at h
    simp [Prod.ext_iff,h]

theorem triangular {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (d e : ℂ) :
    InvertibleMap (fun v : V ↦ (a*v.1,b*v.2.1,c*v.2.2+d*v.1+e*v.2.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff,ha,hb,hc] at h
    obtain ⟨rfl,rfl,h⟩ := h
    simp [hc] at h
    simp [Prod.ext_iff,h]

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def bit (b : Bool) : ℂ := if b then 1 else 0

def model : Code → Pair
  | (s,t,a,b,c,d,e,f), (x,y,z) =>
    (bit s * x^2 + bit t * x*y,
      bit a*x^2 + bit b*y^2 + bit c*z^2 + bit d*x*y + bit e*x*z + bit f*y*z)

def Done (P : Pair) : Prop :=
  ∃ (i : Code) (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W), ∀ v, P (g v) = h (model i v)

theorem finish (i : Code) : Done (model i) :=
  ⟨i,LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _ ↦ rfl⟩

theorem move {P Q : Pair} {f : V → V} {k : W → W} (hf : InvertibleMap f) (hk : InvertibleMap k)
    (hd : Done Q) (h : ∀ x y z : ℂ, P (f (x,y,z)) = k (Q (x,y,z))) : Done P := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hk
  obtain ⟨i,g,t,ht⟩ := hd
  refine ⟨i,g.trans a,t.trans b,fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,ha,hb,← ht]
  exact h _ _ _

theorem gl_id {U : Type} [AddCommGroup U] [Module ℂ U] : InvertibleMap (id : U → U) :=
  ⟨LinearEquiv.refl _ _,fun _ ↦ rfl⟩

theorem scaled (x : ℂ) : ∃ (a : ℂ) (s : Bool), a ≠ 0 ∧ x * a^2 = bit s := by
  by_cases h : x = 0
  · exact ⟨1,false,one_ne_zero,by simp [h,bit]⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ (by decide : 0 < 2)
  refine ⟨a,true,?_,by rw [ha,mul_inv_cancel₀ h];rfl⟩
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at ha
  exact inv_ne_zero h ha.symm

end HilbertModality.Conics
