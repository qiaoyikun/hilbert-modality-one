import HilbertModality.MonomialLaw

/-! Two chains of lengths e and k, and an extra generator z. The three
products y², yz and z² are supported on the two terminal vectors. -/
noncomputable section
namespace HilbertModality.Drop
section
open Module

structure Fits (e k : ℕ) : Prop where
  lo : 3 ≤ k
  lt : k < e

variable {d e k : ℕ}
abbrev Words (e k : ℕ) := Fin e ⊕ Fin k ⊕ Unit
abbrev Frame (e k d : ℕ) := Basis (Words e k) ℂ (Vec d)
variable (B : Frame e k d) (c : ℂ)

def P (n : ℕ) : Vec d := if h : n < e then B (.inl ⟨n,h⟩) else 0
def M (n : ℕ) : Vec d := if h : n < k then B (.inr (.inl ⟨n,h⟩)) else 0
theorem P_fin (i : Fin e) : P B i.val = B (.inl i) := by simp [P]
theorem M_fin (i : Fin k) : M B i.val = B (.inr (.inl i)) := by simp [M]
theorem P_zero {i : ℕ} (hi : e ≤ i) : P B i = 0 := dif_neg (not_lt_of_ge hi)
theorem M_zero {i : ℕ} (hi : k ≤ i) : M B i = 0 := dif_neg (not_lt_of_ge hi)

def Z : Vec d := B (.inr (.inr ()))
theorem z_fin (u : Unit) : Z B = B (.inr (.inr u)) := rfl
abbrev Y := M B 0
abbrev Xtop := P B (e-1)
abbrev R := M B (k-1)
def yyVec := if 2*k ≤ e+1 then R B + Xtop B else Xtop B
def zzVec := if 2*k ≤ e+1 then R B else R B + Xtop B

def pair : Words e k → Words e k → Vec d
  | .inl i, .inl j => P B (i.val+j.val+1)
  | .inl i, .inr (.inl j) => M B (i.val+j.val+1)
  | .inr (.inl i), .inl j => M B (i.val+j.val+1)
  | .inr (.inl i), .inr (.inl j) => if i.val+j.val = 0 then yyVec B else 0
  | .inr (.inl i), .inr (.inr _) => if i.val = 0 then c • Xtop B else 0
  | .inr (.inr _), .inr (.inl j) => if j.val = 0 then c • Xtop B else 0
  | .inr (.inr _), .inr (.inr _) => zzVec B
  | _, _ => 0

def law : Law d := B.constr ℂ (fun i ↦ B.constr ℂ (pair B c i))

theorem on_basis (i j : Words e k) : law B c (B i) (B j) = pair B c i j := by
  simp only [law,Basis.constr_basis]

theorem comm (u v : Vec d) : law B c u v = law B c v u := by
  have h : law B c = LinearMap.flip (law B c) := by
    apply B.ext
    intro i
    apply B.ext
    intro j
    change law B c (B i) (B j) = law B c (B j) (B i)
    rw [on_basis,on_basis]
    rcases i with i | i | _ <;> rcases j with j | j | _ <;> simp [pair,Nat.add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem pp (i j : ℕ) : law B c (P B i) (P B j) = P B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show P B j = _ from P_fin B ⟨j,hj⟩,on_basis];rfl
    rw [P_zero B (le_of_not_gt hj),map_zero,P_zero B (by omega : e ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,P_zero B (by omega : e ≤ i+j+1)]

variable (h : Fits e k)
include h in
theorem pm (i j : ℕ) : law B c (P B i) (M B j) = M B (i+j+1) := by
  have := h.lt
  by_cases hi : i < e
  · by_cases hj : j < k
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show M B j = _ from M_fin B ⟨j,hj⟩,on_basis];rfl
    rw [M_zero B (le_of_not_gt hj),map_zero,M_zero B (by omega : k ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,M_zero B (by omega : k ≤ i+j+1)]

include h in
theorem mp (i j : ℕ) : law B c (M B i) (P B j) = M B (i+j+1) := by
  rw [comm,pm B c h,Nat.add_comm j i]

include h in
theorem mm (i j : ℕ) : law B c (M B i) (M B j) =
    if i+j = 0 then yyVec B else 0 := by
  have := h.lo
  by_cases hi : i < k
  · by_cases hj : j < k
    · rw [show M B i = _ from M_fin B ⟨i,hi⟩,show M B j = _ from M_fin B ⟨j,hj⟩,on_basis];rfl
    rw [M_zero B (le_of_not_gt hj),map_zero,if_neg (by omega)]
  rw [M_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,if_neg (by omega)]

theorem pz (i : ℕ) : law B c (P B i) (Z B) = 0 := by
  unfold P Z
  split
  · rw [on_basis];rfl
  · simp

theorem zp (i : ℕ) : law B c (Z B) (P B i) = 0 := by rw [comm,pz]

include h in
theorem mz (i : ℕ) : law B c (M B i) (Z B) = if i = 0 then c • Xtop B else 0 := by
  have := h.lo
  by_cases hi : i < k
  · rw [show M B i = _ from M_fin B ⟨i,hi⟩,Z,on_basis];rfl
  rw [M_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,if_neg (by omega)]

include h in
theorem zm (i : ℕ) : law B c (Z B) (M B i) = if i = 0 then c • Xtop B else 0 := by
  rw [comm,mz B c h]

theorem zz : law B c (Z B) (Z B) = zzVec B := by rw [Z,on_basis];rfl

end

variable {e d k : ℕ} (B : Frame e k d) (c : ℂ) (h : Fits e k)
include h

theorem killX (v : Vec d) : law B c (Xtop B) v = 0 := by
  suffices law B c (Xtop B) = 0 from by rw [this];rfl
  have := h.lt
  apply B.ext
  rintro (i|i|i)
  · rw [← P_fin,pp,P_zero B (by omega : e ≤ e-1+i.val+1)];rfl
  · rw [← M_fin,pm B c h,M_zero B (by omega : k ≤ e-1+i.val+1)];rfl
  · rw [← z_fin,pz];rfl

theorem killR (v : Vec d) : law B c (R B) v = 0 := by
  suffices law B c (R B) = 0 from by rw [this];rfl
  have := h.lo
  apply B.ext
  rintro (i|i|i)
  · rw [← P_fin,mp B c h,M_zero B (by omega : k ≤ k-1+i.val+1)];rfl
  · rw [← M_fin,mm B c h,if_neg (by omega)];rfl
  · rw [← z_fin,mz B c h,if_neg (by omega)];rfl

theorem killY2 (v : Vec d) : law B c (yyVec B) v = 0 := by
  unfold yyVec
  split <;> simp [killX B c h,killR B c h]

theorem killZ2 (v : Vec d) : law B c (zzVec B) v = 0 := by
  unfold zzVec
  split <;> simp [killX B c h,killR B c h]

theorem assoc (u v w : Vec d) :
    law B c (law B c u v) w = law B c u (law B c v w) := by
  let m := law B c
  have h₁ (i j : Words e k) : m (m (B i) (B j)) = (m (B i)).comp (m (B j)) := by
    apply B.ext
    intro l
    change law B c (law B c (B i) (B j)) (B l) =
      law B c (B i) (law B c (B j) (B l))
    have hx (a) : law B c a (Xtop B) = 0 := (comm _ _ _ _).trans (killX B c h a)
    have hy (a) : law B c a (yyVec B) = 0 := (comm _ _ _ _).trans (killY2 B c h a)
    have hz (a) : law B c a (zzVec B) = 0 := (comm _ _ _ _).trans (killZ2 B c h a)
    have kx : law B c (Xtop B) = 0 := LinearMap.ext (killX B c h)
    have ky : law B c (yyVec B) = 0 := LinearMap.ext (killY2 B c h)
    have far (a : ℕ) : M B (a+(e-1)+1) = 0 := M_zero B (by have := h.lt;omega)
    rcases i with i | i | _ <;> rcases j with j | j | _ <;> rcases l with l | l | _ <;>
      simp only [← P_fin,← M_fin,← z_fin,pp,pm B c h,mp B c h,mm B c h,pz,zp,mz B c h,
        zm B c h,zz,map_zero,LinearMap.zero_apply,map_smul,LinearMap.smul_apply,
        kx,ky,far,apply_ite,ite_apply,killX B c h,killY2 B c h,killZ2 B c h,hx,hy,hz,
        smul_zero,ite_self,Nat.add_eq_zero,Nat.succ_ne_zero,false_and,and_false,if_false]
    all_goals first | (apply congrArg (P B);omega) | (apply congrArg (M B);omega)
  have h₂ (i : Words e k) :
      (LinearMap.flip m w).comp (m (B i)) = (m (B i)).comp (LinearMap.flip m w) :=
    B.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : (LinearMap.flip m w).comp (LinearMap.flip m v) = LinearMap.flip m (m v w) :=
    B.ext fun i ↦ DFunLike.congr_fun (h₂ i) v
  exact DFunLike.congr_fun h₃ u
end HilbertModality.Drop
