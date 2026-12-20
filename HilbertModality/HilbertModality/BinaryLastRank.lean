import HilbertModality.BinaryLastLinear

/-! Coincident tangents in row C, including the resonant weights. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {n : ℕ}
local notation (name := phiCLFlat) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {r : ℂ} {N : ℕ}

theorem linear (hn : 3 ≤ n) (hl : n ≤ N) (hv : n < N → v ≠ 0)
    (h : Rules N n v 1 p u q r V J P U Q R L K) :
    Thin (read v 1 p u q r V J P U Q R) := by
  by_cases hq : q = 0
  · subst q;exact zeroQ hn hl h
  exact nonzeroQ hn hl hv hq h

theorem topZero (_hs : 3 ≤ N) (hd : N ≠ 4) (h : Rules N N v 0 p u 0 r V J P U Q R L K) :
    Thin (read v 0 p u 0 r V J P U Q R) := by
  have hx := h.X
  have hy := h.Y
  simp only [zero_smul,mul_zero,add_zero] at hx hy
  by_cases hp : p+v = 0
  · have hh := eq_neg_of_add_eq_zero_left hp
    rw [hh] at hx hy
    have h₁ : (↑N*v) • (V-P)+((↑N+1)*u) • U+((↑N+2)*r) • R = 0 := by
      linear_combination (norm := module) hx
    have h₂ : (2*v) • (V-P)+(2*u) • U+(3*r) • R = 0 := by
      linear_combination (norm := module) hy
    apply (triWeight two_ne_zero two_ne_zero (by norm_num) _ h₁ h₂).congr
    · intro D _
      unfold read
      rw [hh,map_neg,map_zero];module
    ring_nf;norm_num
  have he := h.Y₁
  rw [h.top rfl] at he
  have hu : U = 0 := vanish (mul_ne_zero two_ne_zero hp)
    (by linear_combination (norm := module) he)
  simp only [hu,smul_zero,add_zero] at hx hy
  have h₁ : (↑N*v) • V+((↑N+2)*r) • R+(↑N*p) • P = 0 := by
    linear_combination (norm := module) hx
  have h₂ : (2*v) • V+(3*r) • R+(2*p) • P = 0 := by
    linear_combination (norm := module) hy
  apply (triWeight two_ne_zero (by norm_num) two_ne_zero _ h₁ h₂).congr
  · intro D _
    unfold read
    rw [hu,map_zero];module
  convert sub_ne_zero.mpr (by exact_mod_cast hd : (↑N:ℂ) ≠ 4) using 1
  ring

theorem flatZero (hl : n ≤ N) (hd : N ≠ 4) (hv : n < N → v ≠ 0)
    (h : Rules N n v 0 p u 0 r V J P U Q R L K) (hs : 3 ≤ N) :
    Thin (read v 0 p u 0 r V J P U Q R) := by
  rcases eq_or_lt_of_le hl with rfl|hl
  · exact topZero hs hd h
  have hu : U = 0 := by simpa [hv hl] using h.high hl
  have hx := h.X
  have hy := h.Y
  simp only [hu,smul_zero,zero_smul,mul_zero,add_zero] at hx hy
  apply (triWeight two_ne_zero two_ne_zero (by norm_num) _ hx hy).congr
  · intro D _;simp [read,hu]
  convert mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (sub_ne_zero.mpr (by exact_mod_cast hl.ne : (↑n:ℂ) ≠ ↑N)) using 1
  ring

/-- At the exceptional pair (N,n) = (5,4), the lowest mixed coefficient and the
last scalar coefficient can move together. Differentiate the resulting identity. -/
theorem exceptional (hv : v ≠ 0) (hq : q ≠ 0) (hr : R ≠ 0)
    (hy : (2*v) • V+(2*p) • P+(3*q) • Q+(3*r) • R = 0)
    (hh : p • P+r • R = 0) (hg : (8*v) • P+(3*q) • R = 0) :
    Thin (fun D ↦ D v • V+D p • P+D q • Q+D r • R) := by
  have he : 8*v*r-3*q*p = 0 := by
    apply (smul_eq_zero.mp (show (8*v*r-3*q*p) • R = 0 by
      linear_combination (norm := module) (8*v) • hh-p • hg)).resolve_right hr
  let A' := v • V-r • R
  let B' := q • Q+r • R
  have ha : (2:ℂ) • A'+(3:ℂ) • B' = 0 := by
    unfold A' B'
    linear_combination (norm := module) hy-(2:ℂ) • hh
  obtain ⟨Z,hA,hB⟩ := On.of_pair (.inl two_ne_zero) ha
  refine ⟨Z,fun D hD ↦ ?_⟩
  have hd := congrArg D he
  rw [map_sub,hD,hD,hD (3*q) p,hD 3 q,map_zero,show D 8 = 0 from ShortPair.natZero hD 8,
    show D 3 = 0 from ShortPair.natZero hD 3] at hd
  apply ((hA.smul (8*q*D v)).add (hB.smul (8*v*D q))).solve
    (mul_ne_zero (mul_ne_zero (by norm_num : (8:ℂ) ≠ 0) hv) hq)
  unfold A' B'
  linear_combination (norm := module) (q*D p) • hg+(q*hd-D q*he) • R

theorem flatResonance (hn : 3 ≤ n) (hv : n < N → v ≠ 0) (hq : q ≠ 0)
    (h : Rules N n v 0 p u q r V J P U Q R L K) (hu : U = 0) (hr : R ≠ 0) :
    Thin (fun D ↦ D v • V+D p • P+D q • Q+D r • R) := by
  have hx := h.X
  have hy := h.Y
  have h₁ := h.X₁
  have h₂ := h.Y₁
  simp only [zero_smul,hu,smul_zero,add_zero] at hx hy h₁ h₂
  have he : 3*((↑n:ℂ)-2)-2*(↑N-2) = 0 := by
    apply (mul_eq_zero.mp (show (3*((↑n:ℂ)-2)-2*(↑N-2))*q = 0 by
      apply (smul_eq_zero.mp (show ((3*((↑n:ℂ)-2)-2*(↑N-2))*q) • R = 0 by
        linear_combination (norm := module) (↑n:ℂ) • h₂-(2:ℂ) • h₁)).resolve_right hr
      )).resolve_right hq
  obtain ⟨hn',hs',hl,ht⟩ := resonance hn he
  have hV := hv hl
  have hg : (2*q) • K-((↑N+3)*q) • P = 0 := by
    have hh := h.G
    have hc : cube n v = 0 := if_neg (by omega)
    have hd : small N = 0 := if_neg (by omega)
    rw [hc,hd,hu,leadZero hn] at hh
    linear_combination (norm := module) hh
  have hh : ((↑N-↑n)*p) • P+r • R = 0 := by
    apply vanish (by norm_num : (2:ℂ) ≠ 0)
    linear_combination (norm := module) (2:ℂ) • hx-(↑n:ℂ) • hy+(q*he) • Q+(r*he) • R
  rcases eq_or_lt_of_le (show n+1 ≤ N from hl) with ht'|ht'
  · obtain ⟨rfl,rfl⟩ : n = 4 ∧ N = 5 := by omega
    rw [h.K₁ rfl] at hg
    norm_num only [Nat.cast_ofNat] at hg hh
    apply exceptional hV hq hr hy (by linear_combination (norm := module) hh)
    apply vanish hq
    linear_combination (norm := module) q • h₂-v • hg
  have hk := vanish hV (h.K₂ ht')
  have hc : (↑N+3:ℂ) ≠ 0 := by exact_mod_cast (show N+3 ≠ 0 by omega)
  have hp : P = 0 := vanish (mul_ne_zero hc hq) (by
    rw [hk] at hg
    linear_combination (norm := module) -hg)
  have ht : r • R = 0 := by simpa [hp] using hh
  have hy' : (2*v) • V+(3*q) • Q = 0 := by
    rw [hp] at hy
    linear_combination (norm := module) hy-(3:ℂ) • ht
  apply (weighted two_ne_zero (by norm_num) hy').congr
  intro D _
  simp [hp,vanRate ht]

theorem flat (hn : 3 ≤ n) (hl : n ≤ N) (hd : N ≠ 4) (hv : n < N → v ≠ 0)
    (h : Rules N n v 0 p u q r V J P U Q R L K) :
    Thin (read v 0 p u q r V J P U Q R) := by
  have hs := hn.trans hl
  by_cases hq : q = 0
  · subst q;exact flatZero hl hd hv h hs
  have hu : U = 0 := by
    have hw := h.W
    rw [leadZero hn] at hw
    exact vanish (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hq)
      (by linear_combination (norm := module) hw)
  by_cases hr : R = 0
  · have hx := h.X
    have hy := h.Y
    rw [hu,hr] at hx hy
    have h₁ : (↑N*p) • P+((↑N+1)*q) • Q+(↑n*v) • V = 0 := by
      linear_combination (norm := module) hx
    have h₂ : (2*p) • P+(3*q) • Q+(2*v) • V = 0 := by
      linear_combination (norm := module) hy
    apply (triWeight two_ne_zero (by norm_num) two_ne_zero _ h₁ h₂).congr
    · intro D _
      unfold read
      rw [hu,hr,map_zero];module
    convert dTwo hs using 1;ring
  apply (flatResonance hn hv hq h hu hr).congr
  intro D _;simp [read,hu]
end Last
end Obstruction
end HilbertModality.Binary.Lifting
