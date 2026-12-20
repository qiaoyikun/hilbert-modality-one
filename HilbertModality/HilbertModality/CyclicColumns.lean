import HilbertModality.InfinitesimalBounds

/-! Multiplication on a sum of cyclic modules over a one-variable polynomial algebra. -/
noncomputable section
namespace HilbertModality.Tower
open Module Infinitesimal
variable {ι : Type} {ℓ : ι → ℕ} {d n k : ℕ}

abbrev Idx (ℓ : ι → ℕ) := Σ i : ι, Fin (ℓ i)
abbrev Frame (ℓ : ι → ℕ) (d : ℕ) := Basis (Idx ℓ) ℂ (Vec d)

section
variable (B : Frame ℓ d)

def col (i : ι) (n : ℕ) : Vec d := if h : n < ℓ i then B ⟨i,n,h⟩ else 0
def shift (n : ℕ) : End ℂ (Vec d) :=
  B.constr ℂ (fun u ↦ col B u.1 (n + u.2.val))

theorem col_fin (i : ι) (a : Fin (ℓ i)) : col B i a.val = B ⟨i,a⟩ := dif_pos a.isLt

theorem col_out {i : ι} (h : ℓ i ≤ n) : col B i n = 0 := dif_neg (not_lt.mpr h)

theorem shift_basis (m : ℕ) (a : Idx ℓ) : shift B m (B a) = col B a.1 (m + a.2.val) :=
  Basis.constr_basis _ _ _ _

@[simp] theorem shift_col (m : ℕ) (i : ι) (a : ℕ) :
    shift B m (col B i a) = col B i (m + a) := by
  by_cases ha : a < ℓ i
  · rw [show col B i a = _ from col_fin B i ⟨a,ha⟩,shift_basis]
  rw [col_out B (not_lt.mp ha),map_zero,col_out B (by omega : ℓ i ≤ m+a)]

@[simp] theorem shift_zero (x : Vec d) : shift B 0 x = x := by
  have he : shift B 0 = 1 := by
    apply B.ext
    rintro ⟨i,a⟩
    rw [shift_basis,zero_add]
    exact col_fin B i a
  rw [he];rfl

theorem shift_add (m n : ℕ) (x : Vec d) :
    shift B (m+n) x = shift B m (shift B n x) := by
  suffices h : shift B (m+n) = shift B m * shift B n from DFunLike.congr_fun h x
  apply B.ext
  intro a
  rw [End.mul_apply,shift_basis,shift_basis,shift_col,add_assoc]

theorem shift_kill {x : Vec d} (he : shift B k x = 0) (hn : k ≤ n) : shift B n x = 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' hn
  rw [hr,shift_add,he,map_zero]

end

def law (B : Frame ℓ d) (C : ι → ι → Vec d) : Law d :=
  B.constr ℂ fun a ↦ B.constr ℂ fun b ↦ shift B (a.2.val+b.2.val) (C a.1 b.1)

structure Pairs (B : Frame ℓ d) (C : ι → ι → Vec d) : Prop where
  sym : ∀ i j, C i j = C j i
  kill : ∀ i j, shift B (ℓ i) (C i j) = 0

section
variable {B : Frame ℓ d} {C : ι → ι → Vec d}

theorem on_basis (B : Frame ℓ d) (C : ι → ι → Vec d) (a b : Idx ℓ) :
    law B C (B a) (B b) = shift B (a.2.val+b.2.val) (C a.1 b.1) := by
  simp only [law,Basis.constr_basis]

namespace Pairs
variable (h : Pairs B C)
include h

theorem comm (u v : Vec d) : law B C u v = law B C v u := by
  suffices he : law B C = (law B C).flip from DFunLike.congr_fun (DFunLike.congr_fun he u) v
  apply B.ext
  intro i
  apply B.ext
  intro j
  rw [LinearMap.flip_apply,on_basis,on_basis,h.sym i.1 j.1,add_comm]

theorem mul (i j : ι) (a b : ℕ) :
    law B C (col B i a) (col B j b) = shift B (a+b) (C i j) := by
  by_cases hi : a < ℓ i
  · by_cases hj : b < ℓ j
    · rw [show col B i a = _ from col_fin B i ⟨a,hi⟩,
        show col B j b = _ from col_fin B j ⟨b,hj⟩,on_basis]
    rw [col_out B (not_lt.mp hj),map_zero,h.sym i j,
      shift_kill B (h.kill j i) (by omega : ℓ j ≤ a+b)]
  rw [col_out B (not_lt.mp hi),map_zero,LinearMap.zero_apply,
    shift_kill B (h.kill i j) (by omega : ℓ i ≤ a+b)]

theorem base (i j : ι) : law B C (col B i 0) (col B j 0) = C i j := by
  rw [h.mul,Nat.zero_add,shift_zero]

theorem shift_right (u v : Vec d) (a : ℕ) : law B C u (shift B a v) = shift B a (law B C u v) := by
  suffices hv : (law B C u).comp (shift B a) = (shift B a).comp (law B C u) from
    DFunLike.congr_fun hv v
  apply B.ext
  intro b
  suffices hu : (law B C).flip (shift B a (B b)) =
      (shift B a).comp ((law B C).flip (B b)) from DFunLike.congr_fun hu u
  apply B.ext
  intro c
  rw [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.flip_apply,on_basis,
    shift_basis,← shift_add]
  rcases c with ⟨i,r⟩
  rw [← col_fin,h.mul,Nat.add_left_comm]

theorem shift_left (u v : Vec d) (a : ℕ) : law B C (shift B a u) v = shift B a (law B C u v) := by
  rw [h.comm,h.shift_right,h.comm v u]

end Pairs

end

variable {B : Frame ℓ d} {C : ι → ι → Vec d}

def Triple (B : Frame ℓ d) (C : ι → ι → Vec d) (i j k : ι) :=
  law B C (C i j) (col B k 0) = law B C (col B i 0) (C j k)

theorem Pairs.assoc (h : Pairs B C) (h₃ : ∀ i j k, Triple B C i j k) (u v w : Vec d) :
    law B C (law B C u v) w = law B C u (law B C v w) := by
  let m := law B C
  have hj (i j : Idx ℓ) : m (m (B i) (B j)) = (m (B i)).comp (m (B j)) := by
    apply B.ext
    intro k
    change law B C (law B C (B i) (B j)) (B k) = law B C (B i) (law B C (B j) (B k))
    have hs (i : Idx ℓ) : B i = shift B i.2.val (col B i.1 0) := by
      rw [shift_col,add_zero,col_fin]
    rw [hs i,hs j,hs k]
    simp only [h.shift_left,h.shift_right,h.base,← shift_add]
    unfold Triple at h₃
    rw [h₃]
    congr 2
    omega
  have hu (i : Idx ℓ) : (m.flip w).comp (m (B i)) = (m (B i)).comp (m.flip w) :=
    B.ext fun j ↦ DFunLike.congr_fun (hj i j) w
  have hv : (m.flip w).comp (m.flip v) = m.flip (m v w) :=
    B.ext fun i ↦ DFunLike.congr_fun (hu i) v
  exact DFunLike.congr_fun hv u

theorem Pairs.pure (h : Pairs B C) {p : ι} (hp : ∀ i, C p i = col B i 1)
    (x : Vec d) (a : ℕ) : law B C (col B p a) x = shift B (a+1) x := by
  suffices he : law B C (col B p a) = shift B (a+1) from DFunLike.congr_fun he x
  apply B.ext
  rintro ⟨i,b⟩
  rw [← col_fin,h.mul,hp,shift_col,shift_col]
  rw [Nat.add_right_comm a b.val 1]
end HilbertModality.Tower
