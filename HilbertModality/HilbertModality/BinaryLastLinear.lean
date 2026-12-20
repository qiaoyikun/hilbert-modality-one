import HilbertModality.BinaryLastQuadratic

/-! The rank bound for a nonzero linear factor transverse to the repeated tangent. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {n : ℕ}
local notation (name := phiCLLinear) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {r : ℂ} {N : ℕ}

theorem leadZero (hn : 3 ≤ n) (v : ℂ) : quad n v = 0 :=
  if_neg (by omega)

theorem noU (hn : 3 ≤ n) (h : Rules N n v 1 p u q r V J P U Q R L K) :
    U = 0 := by simpa [leadZero hn] using h.T.symm

theorem nonzeroQ (hn : 3 ≤ n) (hl : n ≤ N) (hv : n < N → v ≠ 0) (hq : q ≠ 0)
    (h : Rules N n v 1 p u q r V J P U Q R L K) :
    Thin (read v 1 p u q r V J P U Q R) := by
  have hs := hn.trans hl
  have hu := noU hn h
  have hr : R = 0 := vanish hq (by simpa [hu,leadZero hn] using h.W)
  have he := h.euler
  simp only [hu,hr,smul_zero,add_zero] at he
  by_cases hp : p+(↑N+3)*q = 0
  · have hp' := eq_neg_of_add_eq_zero_left hp
    have he' : ((↑n-2)*v) • V+((↑N-2)*q) • (Q-(↑N+3 : ℂ) • P) = 0 := by
      rw [hp'] at he
      linear_combination (norm := module) he
    apply (weighted (dTwo hn) (dTwo hs) he').congr
    intro D hD
    have hh : D (↑N+3) = 0 := by simpa using ShortPair.natZero hD (N+3)
    unfold read
    rw [hp',map_neg,hD (↑N+3) q,hh,hD.one,hu,hr];module
  obtain ⟨b,hb⟩ : ∃ b : ℂ, K = b • V := by
    rcases eq_or_lt_of_le hl with hh|hh
    · exact ⟨1,by rw [h.K₀ hh,one_smul]⟩
    exact ⟨0,by rw [h.mid hh (hv hh) hu hr,zero_smul]⟩
  have hg := h.G
  have hy := h.Y
  simp only [hu,hr,smul_zero,add_zero,hb,leadZero hn] at hg hy
  have hx : ((↑N-2)*p) • P+((↑N-2)*q) • Q+((↑n-2)*v) • V = 0 := by
    linear_combination (norm := module) he
  have hh : (3*p-(↑N+3)*q) • P+(4*q) • Q+(2*v+2*q*b) • V = 0 := by
    linear_combination (norm := module) hg+hy
  refine ⟨V,fun D hD ↦ ?_⟩
  obtain ⟨t,ht⟩ := span3 (by
    convert mul_ne_zero (mul_ne_zero (dTwo hs) hq) hp using 1;ring) hx hh (D p) (D q) (D v)
  refine ⟨t,?_⟩
  unfold read
  rw [hu,hr,hD.one]
  linear_combination (norm := module) ht

theorem resonance (hn : 3 ≤ n) (he : 3*((↑n:ℂ)-2)-2*(↑N-2) = 0) :
    4 ≤ n ∧ 5 ≤ N ∧ n < N ∧ 3*n = 2*N+2 := by
  have hh : (3*(↑n:ℂ) = 2*↑N+2) := by linear_combination he
  have ht : 3*n = 2*N+2 := by exact_mod_cast hh
  omega

theorem zeroQ (hn : 3 ≤ n) (hl : n ≤ N)
    (h : Rules N n v 1 p u 0 r V J P U Q R L K) :
    Thin (read v 1 p u 0 r V J P U Q R) := by
  suffices Thin (fun D ↦ D v • V+D p • P+D r • R) by
    apply this.congr
    intro D hD
    simp [read,hD.one,noU hn h]
  have hs := hn.trans hl
  have he := h.euler
  have hg := h.G
  have hy := h.Y
  simp only [leadZero hn,noU hn h,smul_zero,mul_zero,zero_smul,add_zero] at he hg hy
  by_cases ht : 3*((↑n:ℂ)-2)-2*(↑N-2) = 0
  · obtain ⟨hn',hs',hl',_⟩ := resonance hn ht
    have hc : cube n v = 0 := if_neg (by omega)
    have hd : small N = 0 := if_neg (by omega)
    rw [hc,hd] at hg
    have h₁ : (2*v) • V+(2*r) • R+(3*p) • P = 0 := by
      linear_combination (norm := module) hg+hy
    have h₂ : ((↑n-2)*v) • V+((↑N-1)*r) • R+((↑N-2)*p) • P = 0 := by
      linear_combination (norm := module) he
    apply (triWeight (dTwo hn) (dOne hs) (dTwo hs) _ h₁ h₂).congr
    · intro D _;module
    convert mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (sub_ne_zero.mpr (by exact_mod_cast (show N+1 ≠ n by omega) :
        (↑N+1:ℂ) ≠ ↑n)) using 1
    ring
  by_cases hv : v = 0
  · subst v
    simp only [mul_zero,zero_smul,zero_add] at he
    simpa using weighted (dTwo hs) (dOne hs) he
  by_cases hp : p = 0
  · subst p
    simp only [mul_zero,zero_smul,add_zero] at he
    simpa using weighted (dTwo hn) (dOne hs) he
  have hh : (2*v) • V+(3*p) • P+
      (2*r-(↑N+7/2)*cube n v*p+small N*p^2) • R = 0 := by
    linear_combination (norm := module) hg+hy
  apply triple _ he hh
  convert mul_ne_zero (mul_ne_zero hv hp) ht using 1
  ring
end Last
end Obstruction
end HilbertModality.Binary.Lifting
