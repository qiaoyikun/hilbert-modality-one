import HilbertModality.MonomialLaw

/-! A family with two chains and homogeneous relations for weights 1,r.
The index of P i is shifted so P 0 denotes x and M 0 denotes z. -/
noncomputable section
namespace HilbertModality.Binary.Wt
open Module

structure Fits (e b r : ℕ) : Prop where
  lo : 2 ≤ r
  mid : r < b
  end_le : b+r ≤ e
  cut : e < b+2*r

variable {d e b : ℕ}
abbrev Words (e b : ℕ) := Fin e ⊕ Fin b
abbrev Frame (e b d : ℕ) := Basis (Words e b) ℂ (Vec d)
variable (B : Frame e b d) (r : ℕ) (c : ℂ)

def P (n : ℕ) : Vec d := if h : n < e then B (.inl ⟨n,h⟩) else 0
def M (n : ℕ) : Vec d := if h : n < b then B (.inr ⟨n,h⟩) else 0

@[simp] theorem P_fin (i : Fin e) : P B i.val = B (.inl i) := by simp [P]
@[simp] theorem M_fin (i : Fin b) : M B i.val = B (.inr i) := by simp [M]
theorem P_zero {i : ℕ} (hi : e ≤ i) : P B i = 0 := dif_neg (not_lt_of_ge hi)
theorem M_zero {i : ℕ} (hi : b ≤ i) : M B i = 0 := dif_neg (not_lt_of_ge hi)

def pair : Words e b → Words e b → Vec d
  | .inl i, .inl j => P B (i.val+j.val+1)
  | .inl i, .inr j => M B (i.val+j.val+1)
  | .inr i, .inl j => M B (i.val+j.val+1)
  | .inr i, .inr j => M B (i.val+j.val+r) + c • P B (i.val+j.val+(2*r-1))

def law : Law d := B.constr ℂ (fun i ↦ B.constr ℂ (pair B r c i))

theorem on_basis (i j : Words e b) : law B r c (B i) (B j) = pair B r c i j := by
  simp only [law,Basis.constr_basis]

theorem comm (u v : Vec d) : law B r c u v = law B r c v u := by
  have h : law B r c = LinearMap.flip (law B r c) := by
    apply B.ext
    intro i
    apply B.ext
    intro j
    change law B r c (B i) (B j) = law B r c (B j) (B i)
    rw [on_basis,on_basis]
    rcases i with i | i <;> rcases j with j | j <;> simp [pair,Nat.add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem pp (i j : ℕ) : law B r c (P B i) (P B j) = P B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show P B j = _ from P_fin B ⟨j,hj⟩,on_basis];rfl
    rw [P_zero B (le_of_not_gt hj),map_zero,P_zero B (by omega : e ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,P_zero B (by omega : e ≤ i+j+1)]

variable {r} (h : Fits e b r)
include h

theorem pm (i j : ℕ) : law B r c (P B i) (M B j) = M B (i+j+1) := by
  have := h.end_le
  by_cases hi : i < e
  · by_cases hj : j < b
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show M B j = _ from M_fin B ⟨j,hj⟩,on_basis];rfl
    rw [M_zero B (le_of_not_gt hj),map_zero,M_zero B (by omega : b ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,M_zero B (by omega : b ≤ i+j+1)]

theorem mp (i j : ℕ) : law B r c (M B i) (P B j) = M B (i+j+1) := by
  rw [comm,pm B c h,Nat.add_comm j i]

theorem mm (i j : ℕ) : law B r c (M B i) (M B j) =
    M B (i+j+r) + c • P B (i+j+(2*r-1)) := by
  have := h.cut
  by_cases hi : i < b
  · by_cases hj : j < b
    · rw [show M B i = _ from M_fin B ⟨i,hi⟩,show M B j = _ from M_fin B ⟨j,hj⟩,on_basis];rfl
    rw [M_zero B (le_of_not_gt hj),map_zero,M_zero B (by omega : b ≤ i+j+r),
      P_zero B (by omega : e ≤ i+j+(2*r-1)),smul_zero,zero_add]
  rw [M_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,M_zero B (by omega : b ≤ i+j+r),
    P_zero B (by omega : e ≤ i+j+(2*r-1)),smul_zero,zero_add]

end HilbertModality.Binary.Wt
