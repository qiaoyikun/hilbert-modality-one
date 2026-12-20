import HilbertModality.BinarySingleBounds

/-! Two terminal strings in row C. The obstruction relations and the split quadratic. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {n : ℕ} {D : ℂ →+ ℂ} {a : ℂ}
local notation (name := phiCLRules) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {r : ℂ} {N : ℕ}

def quad (n : ℕ) (v : ℂ) := if n = 2 then v else 0
def cube (n : ℕ) (v : ℂ) := if n = 3 then v else 0
def small (N : ℕ) : ℂ := if N = 3 then 1 else 0

def read (v a p u q r : ℂ) (V J P U Q R : E) (D : ℂ →+ ℂ) : E :=
  D v • V+D a • J+D p • P+D u • U+D q • Q+D r • R

/-- Relations in the cokernel of the Jacobian of the two defining equations.
`L` and `K` denote the shifts by one and by `N-n` of the quadratic variation. -/
structure Rules (N n : ℕ) (v a p u q r : ℂ) (V J P U Q R L K : E) : Prop where
  X : (↑n*v) • V+a • J+(↑N*p) • P+((↑N+1)*u) • U+
    ((↑N+1)*q) • Q+((↑N+2)*r) • R = 0
  Y : (2*v) • V+a • J+(2*p) • P+(2*u) • U+(3*q) • Q+(3*r) • R = 0
  X₁ : (↑n*v) • L+(↑N*p) • U+((↑N+1)*q) • R = 0
  Y₁ : (2*v) • L+(2*p) • U+(3*q) • R = 0
  W : (a*p+3*q) • U+(a*q+3*quad n v*p) • R = 0
  T : quad n v • R = a • U
  G : (quad n v-a^2) • J+(2*q) • K+(a*p-(↑N+3)*q) • P+
    (-a*u-(↑N+2)*r) • U+(-(↑N+3)*quad n v*p+a*q) • Q+
    (-(↑N+7/2)*cube n v*p-(↑N+2)*u*quad n v-a*r+small N*p^2) • R = 0
  K₀ : n = N → K = V
  K₁ : n+1 = N → K = L
  K₂ : n+1 < N → v • K = 0
  top : n = N → L = U-a • R
  high : n < N → v • (U-a • R) = 0

theorem Rules.euler (h : Rules N n v a p u q r V J P U Q R L K) :
    ((↑n-2)*v) • V+((↑N-2)*p) • P+((↑N-1)*u) • U+
      ((↑N-2)*q) • Q+((↑N-1)*r) • R = 0 := by
  linear_combination (norm := module) h.X-h.Y

theorem Rules.mid (h : Rules N n v a p u q r V J P U Q R L K) (hn : n < N)
    (hv : v ≠ 0) (hu : U = 0) (hr : R = 0) : K = 0 := by
  rcases eq_or_lt_of_le (show n+1 ≤ N from hn) with hh|hh
  · rw [h.K₁ hh]
    exact vanish (mul_ne_zero two_ne_zero hv) (by simpa [hu,hr] using h.Y₁)
  exact vanish hv (h.K₂ hh)

theorem dOne (hs : 3 ≤ N) : (↑N-1 : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (show N ≠ 1 by omega))

theorem dTwo (hs : 3 ≤ N) : (↑N-2 : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (show N ≠ 2 by omega))

theorem Rules.ray (h : Rules N 2 1 a p u q r V J P U Q R L K) :
    R = a • U := by simpa [quad] using h.T

theorem Rules.tied (hs : 3 ≤ N) (h : Rules N 2 1 a p u q r V J P U Q R L K) :
    (p+a*q) • U = 0 := by
  apply vanish (dTwo hs)
  have hx := h.X₁
  have hy := h.Y₁
  rw [h.ray] at hx hy
  norm_num only [Nat.cast_ofNat] at hx
  linear_combination (norm := module) hx-hy

theorem Rules.splitEuler (h : Rules N 2 1 a p u q r V J P U Q R L K) :
    ((↑N-2)*p) • P+((↑N-2)*q) • Q+((↑N-1)*(u+a*r)) • U = 0 := by
  have he := h.euler
  rw [h.ray] at he
  norm_num only [Nat.cast_ofNat] at he
  linear_combination (norm := module) he

theorem Rules.splitRead (h : Rules N 2 1 a p u q r V J P U Q R L K) (hD : Leibniz D) :
    read 1 a p u q r V J P U Q R D =
      D a • (J-r • U)+D p • P+D q • Q+D (u+a*r) • U := by
  unfold read
  rw [h.ray,hD.one,map_add D,hD];module

theorem splitAxis (hs : 3 ≤ N) (ha : a^2 = 1)
    (h : Rules N 2 1 a p u q r V J P U Q R L K) :
    Thin (read 1 a p u q r V J P U Q R) := by
  have hd (D : ℂ →+ ℂ) (hD : Leibniz D) : D a = 0 := by
    have hz := congrArg D ha
    rw [sq,hD,hD.one] at hz
    apply (mul_eq_zero.mp (show 2*a*D a = 0 by linear_combination hz)).resolve_left
    intro h0
    have ha' := (mul_eq_zero.mp h0).resolve_left two_ne_zero
    simp [ha'] at ha
  have he := h.splitEuler
  by_cases ht : p+a*q = 0
  · have hp : p = -(a*q) := eq_neg_of_add_eq_zero_left ht
    have hh : ((↑N-2)*q) • (Q-a • P)+((↑N-1)*(u+a*r)) • U = 0 := by
      rw [hp] at he
      linear_combination (norm := module) he
    apply (weighted (dTwo hs) (dOne hs) hh).congr
    intro D hD
    rw [h.splitRead hD,hp,map_neg,hD a q,hd D hD];module
  have hu := vanish ht (h.tied hs)
  rw [hu,smul_zero,add_zero] at he
  apply (weighted (dTwo hs) (dTwo hs) he).congr
  intro D hD
  rw [h.splitRead hD,hu,hd D hD];module

theorem splitQuad (hs : 3 ≤ N) (h : Rules N 2 1 a p u q r V J P U Q R L K) :
    Thin (read 1 a p u q r V J P U Q R) := by
  by_cases ha : a^2 = 1
  · exact splitAxis hs ha h
  have hn := sub_ne_zero.mpr (Ne.symm ha)
  have he := h.splitEuler
  by_cases hz : p = 0 ∧ q = 0
  · obtain ⟨rfl,rfl⟩ := hz
    simp only [mul_zero,zero_smul,zero_add] at he
    have hh : (u+a*r) • U = 0 := vanish (dOne hs) (by rwa [← mul_smul])
    apply (line (J-r • U) (fun D ↦ D a)).congr
    intro D hD
    rw [h.splitRead hD,vanRate hh];simp
  have hu : U = 0 := by
    by_contra hu
    have hp := (smul_eq_zero.mp (h.tied hs)).resolve_right hu
    have hw := h.W
    rw [h.ray,quad,if_pos rfl,← mul_smul,← add_smul] at hw
    have hw' := (smul_eq_zero.mp hw).resolve_right hu
    have hq : q = 0 := by
      apply (mul_eq_zero.mp (show 3*(1-a^2)*q = 0 by
        linear_combination hw'-4*a*hp)).resolve_left
      exact mul_ne_zero (by norm_num) hn
    exact hz ⟨by simpa [hq] using hp,hq⟩
  have hr : R = 0 := by rw [h.ray,hu,smul_zero]
  have hk := h.mid hs one_ne_zero hu hr
  rw [hu,smul_zero,add_zero] at he
  obtain ⟨Z,hP,hQ⟩ := On.of_pair (by simp [dTwo hs];tauto) he
  have hg := h.G
  simp only [quad,if_true,hu,hr,hk,smul_zero,add_zero] at hg
  have hJ : On Z J := ((hP.smul (-(a*p-(↑N+3)*q))).sub
    (hQ.smul (-(↑N+3)*1*p+a*q))).solve hn (by linear_combination (norm := module) hg)
  refine ⟨Z,fun D hD ↦ ?_⟩
  rw [h.splitRead hD,hu,smul_zero,sub_zero,smul_zero,add_zero]
  exact ((hJ.smul _).add (hP.smul _)).add (hQ.smul _)
end Last
end Obstruction
end HilbertModality.Binary.Lifting
