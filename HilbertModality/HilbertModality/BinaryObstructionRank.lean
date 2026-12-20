import HilbertModality.BinaryObstruction
import HilbertModality.BinaryShortRates

/-! Linear equations that force the image of the variations into a line. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {e : ℕ} {a b c d : ℂ}
local notation (name := phiCORank) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}

section
variable {u v t : ℂ}

theorem zeroPair (h : a*d-b*c ≠ 0)
    (hp : a • P+b • Q = 0) (hq : c • P+d • Q = 0) : P = 0 ∧ Q = 0 := by
  constructor
  · apply vanish h
    linear_combination (norm := module) d • hp-b • hq
  apply vanish h
  linear_combination (norm := module) a • hq-c • hp

theorem single (h : a ≠ 0 ∨ b ≠ 0) (he : a • P+b • Q = 0) :
    ∃ Z, ∀ p q : ℂ, ∃ t : ℂ, p • P+q • Q = t • Z := by
  rcases h with ha|hb
  · refine ⟨Q,fun p q ↦ ⟨(a*q-b*p)/a,?_⟩⟩
    apply cancel ha
    linear_combination (norm := module) p • he +
      (show a*q-b*p = a*((a*q-b*p)/a) from (mul_div_cancel₀ _ ha).symm) • Q
  refine ⟨P,fun p q ↦ ⟨(b*p-a*q)/b,?_⟩⟩
  apply cancel hb
  linear_combination (norm := module) q • he +
    (show b*p-a*q = b*((b*p-a*q)/b) from (mul_div_cancel₀ _ hb).symm) • P

theorem span3 (h : a*d-b*c ≠ 0)
    (hp : a • P+b • Q+u • R = 0) (hq : c • P+d • Q+v • R = 0) (p q t : ℂ) :
    ∃ w : ℂ, p • P+q • Q+t • R = w • R := by
  obtain ⟨x,y,hx,hy⟩ := ShortPair.cramer
    (a := a) (b := c) (c := b) (d := d) (by rwa [mul_comm c b]) p q
  refine ⟨t-x*u-y*v,?_⟩
  linear_combination (norm := module) x • hp+y • hq-hx • P-hy • Q

theorem triple (h : a*d-b*c ≠ 0)
    (hp : a • P+b • Q+u • R = 0) (hq : c • P+d • Q+v • R = 0)
    (p q t : (ℂ →+ ℂ) → ℂ) : Thin fun D ↦ p D • P+q D • Q+t D • R :=
  ⟨R,fun _ _ ↦ span3 h hp hq _ _ _⟩

theorem weighted (ha : a ≠ 0) (hb : b ≠ 0) (he : (a*u) • P+(b*v) • Q = 0) :
    Thin fun D ↦ D u • P+D v • Q := by
  by_cases h : u = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨P,fun D _ ↦ ⟨0,by simp⟩⟩
  exact pair (by simp [ha,hb];tauto) he _ _

end

variable {u v t : ℂ}

def On (Z P : E) : Prop := ∃ c : ℂ, P = c • Z

namespace On

theorem self (Z : E) : On Z Z := ⟨1,(one_smul ℂ _).symm⟩

theorem zero (Z : E) : On Z 0 := ⟨0,(zero_smul ℂ _).symm⟩

theorem add (hp : On Z P) (hq : On Z Q) : On Z (P+Q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact ⟨a+b,(add_smul _ _ _).symm⟩

theorem sub (hp : On Z P) (hq : On Z Q) : On Z (P-Q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact ⟨a-b,(sub_smul _ _ _).symm⟩

theorem smul (hp : On Z P) (a : ℂ) : On Z (a • P) := by
  obtain ⟨b,rfl⟩ := hp
  exact ⟨a*b,(mul_smul _ _ _).symm⟩

theorem solve (hq : On Z Q) (ha : a ≠ 0) (he : a • P = Q) : On Z P := by
  have h := hq.smul a⁻¹
  rwa [← he,inv_smul_smul₀ ha] at h

theorem of_pair (h : a ≠ 0 ∨ b ≠ 0) (he : a • P+b • Q = 0) :
    ∃ Z, On Z P ∧ On Z Q := by
  obtain ⟨Z,hZ⟩ := single h he
  exact ⟨Z,by simpa [On] using hZ 1 0,by simpa [On] using hZ 0 1⟩

end On

theorem triWeight {e f : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hn : a*d-b*c ≠ 0)
    (hx : (a*u) • P+(b*v) • Q+(e*t) • R = 0)
    (hy : (c*u) • P+(d*v) • Q+(f*t) • R = 0) :
    Thin (fun D ↦ D u • P+D v • Q+D t • R) := by
  by_cases hu : u = 0
  · subst u
    simpa using weighted hd hf (by simpa using hy : (d*v) • Q+(f*t) • R = 0)
  by_cases hv : v = 0
  · subst v
    simpa using weighted hc hf (by simpa using hy : (c*u) • P+(f*t) • R = 0)
  apply triple _ hx hy
  convert mul_ne_zero (mul_ne_zero hu hv) hn using 1
  ring
end Obstruction
end HilbertModality.Binary.Lifting
