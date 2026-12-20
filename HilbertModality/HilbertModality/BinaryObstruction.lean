import HilbertModality.BinaryStringChanges
import HilbertModality.BinaryShortCubic

/-! Infinitesimal obstructions modulo changes of the two generators. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {D : ℂ →+ ℂ} {a b : ℂ}
local notation (name := phiCOThin) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}

/-- All velocities land in one fixed line, allowing the line to be zero. -/
def Thin (B : (ℂ →+ ℂ) → E) : Prop :=
  ∃ Z : E, ∀ D : ℂ →+ ℂ, Leibniz D → ∃ c : ℂ, B D = c • Z

theorem Thin.congr {B C : (ℂ →+ ℂ) → E} (hb : Thin B)
    (he : ∀ D, Leibniz D → B D = C D) : Thin C := by
  obtain ⟨Z,h⟩ := hb
  exact ⟨Z,fun D hD ↦ (he D hD) ▸ h D hD⟩

theorem line (P : E) (c : (ℂ →+ ℂ) → ℂ) : Thin fun D ↦ c D • P :=
  ⟨P,fun _ _ ↦ ⟨_,rfl⟩⟩

theorem Thin.combo {B : (ℂ →+ ℂ) → E} (hb : Thin B) {D F : ℂ →+ ℂ}
    (hd : Leibniz D) (hf : Leibniz F) :
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ u • B D+v • B F = 0 := by
  obtain ⟨Z,h⟩ := hb
  obtain ⟨a,ha⟩ := h D hd
  obtain ⟨b,hb⟩ := h F hf
  by_cases hz : a = 0
  · exact ⟨1,0,.inl one_ne_zero,by simp [ha,hz]⟩
  exact ⟨-b,a,.inr hz,by rw [ha,hb];module⟩

theorem cancel (ha : a ≠ 0) (he : a • P = a • Q) : P = Q := by
  simpa [ha] using congrArg (fun z ↦ a⁻¹ • z) he

theorem vanish (ha : a ≠ 0) (he : a • P = 0) : P = 0 :=
  (smul_eq_zero.mp he).resolve_left ha

theorem pair (h : a ≠ 0 ∨ b ≠ 0) (he : a • P+b • Q = 0)
    (p q : (ℂ →+ ℂ) → ℂ) : Thin fun D ↦ p D • P+q D • Q := by
  rcases h with ha|hb
  · refine ⟨Q,fun D _ ↦ ⟨(a*q D-b*p D)/a,?_⟩⟩
    apply cancel ha
    linear_combination (norm := module) p D • he +
      (show a*q D-b*p D = a*((a*q D-b*p D)/a) from (mul_div_cancel₀ _ ha).symm) • Q
  refine ⟨P,fun D _ ↦ ⟨(b*p D-a*q D)/b,?_⟩⟩
  apply cancel hb
  linear_combination (norm := module) q D • he +
    (show b*p D-a*q D = b*((b*p D-a*q D)/b) from (mul_div_cancel₀ _ hb).symm) • P

/-- A row of the Jacobian with respect to the two generators. -/
structure Jac (A : LocalModel) where
  left : A.carrier
  right : A.carrier

def Jac.apply (j : Jac A) (S T : A.carrier) := j.left*S+j.right*T

abbrev Flux (A : LocalModel) := (ℂ →+ ℂ) →ₗ[ℂ] A.carrier

def atWord (c : ℂ) (z : A.carrier) : Flux A := (atRate c).smulRight z

theorem atWord_apply (c : ℂ) (z : A.carrier) (D : ℂ →+ ℂ) :
    atWord c z D = φ (D c)*z := (Algebra.smul_def _ _)

theorem push (F : A.carrier →ₗ[ℂ] E) (c : ℂ) (z : A.carrier) :
    F (φ c*z) = c • F z := by rw [← Algebra.smul_def,map_smul]

def Null (j k l : Jac A) (F G H : A.carrier →ₗ[ℂ] E) : Prop :=
  ∀ S T : A.carrier, S ∈ maximal A → T ∈ maximal A →
    F (j.apply S T)+G (k.apply S T)+H (l.apply S T) = 0

theorem test (j k l : Jac A) (p q r : Flux A)
    (lift : ∀ D, Leibniz D → ∀ S T : A.carrier, S ∈ maximal A → T ∈ maximal A →
      j.apply S T = p D → k.apply S T = q D → l.apply S T = r D → Lifts A D)
    (bound : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (F G H : A.carrier →ₗ[ℂ] E),
      Null j k l F G H → Thin (fun D ↦ F (p D)+G (q D)+H (r D))) :
    OneDirection A := by
  let I := (maximal A).restrictScalars ℂ
  let L : (I × I) →ₗ[ℂ] A.carrier × A.carrier × A.carrier :=
    { toFun := fun t ↦
        (j.apply t.1 t.2,k.apply t.1 t.2,l.apply t.1 t.2)
      map_add' := by
        intro u v
        simp [Jac.apply,mul_add]
        exact ⟨by abel,by abel,by abel⟩
      map_smul' := by
        intro c v
        simp [Jac.apply,mul_smul_comm,smul_add] }
  let π := (LinearMap.range L).mkQ
  let F := π.comp (LinearMap.inl ℂ A.carrier (A.carrier × A.carrier))
  let G := π.comp ((LinearMap.inr ℂ _ _).comp (LinearMap.inl ℂ A.carrier A.carrier))
  let H := π.comp ((LinearMap.inr ℂ _ _).comp (LinearMap.inr ℂ A.carrier A.carrier))
  have he (u v w : A.carrier) : F u+G v+H w = π (u,v,w) := by
    simp [F,G,H,← map_add]
  have hh : Null j k l F G H := by
    intro S T hs ht
    rw [he]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(⟨S,hs⟩,⟨T,ht⟩),rfl⟩
  intro D D' hD hD'
  obtain ⟨a,b,hab,h⟩ := (bound F G H hh).combo hD hD'
  simp only [he,← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,← p.map_smul,
    ← q.map_smul,← r.map_smul,← p.map_add,← q.map_add,← r.map_add] at h
  obtain ⟨⟨S,T⟩,h⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  exact ⟨a,b,hab,lift _ (hD.linear hD' a b) _ _ S.property T.property
    (congrArg Prod.fst h) (congrArg (fun z ↦ z.2.1) h) (congrArg (fun z ↦ z.2.2) h)⟩
end Obstruction
end HilbertModality.Binary.Lifting
