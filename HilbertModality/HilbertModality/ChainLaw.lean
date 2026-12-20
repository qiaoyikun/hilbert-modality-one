import HilbertModality.Chain
import HilbertModality.Stretched

/-! The multiplication table on the long chain and its mixed products. -/
noncomputable section
namespace HilbertModality.Chain
open Module

variable {s d : ℕ} {β : Law d} {x : Vec d}

def unitVec (s i : ℕ) : Vec (s+1) :=
  if h : i ≤ s then (Pi.basisFun ℂ (Fin (s+1))) ⟨i, by omega⟩ else 0

def table (s : ℕ) : Law (s+1) :=
  let B := Pi.basisFun ℂ (Fin (s+1))
  B.constr ℂ (fun i ↦ B.constr ℂ (fun j ↦ unitVec s (i.val+j.val+1)))

theorem coords_unit (T : End ℂ (Vec d)) (hz : (T ^ (s+1)) x = 0) (i : ℕ) :
    coords T x s (unitVec s i) = (T ^ i) x := by
  unfold unitVec
  split
  · exact coords_basis _ _ _ _
  · rename_i h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (show s+1 ≤ i by omega)
    rw [hk, pow_add, End.mul_apply, hz, map_zero, map_zero]

private theorem mul_power (ha : ∀ u v w, β (β u v) w = β u (β v w)) (x y : Vec d) (i : ℕ) :
    β (((β x : End ℂ (Vec d)) ^ i) x) y = ((β x : End ℂ (Vec d)) ^ (i+1)) y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ' _ i, End.mul_apply, ha, ih, pow_succ' _ (i+1), End.mul_apply]

theorem coords_mul (ha : ∀ u v w, β (β u v) w = β u (β v w))
    (hz : ((β x : End ℂ (Vec d)) ^ (s+1)) x = 0) (u v : Vec (s+1)) :
    β (coords (β x) x s u) (coords (β x) x s v) = coords (β x) x s (table s u v) := by
  let f := coords (β x) x s
  let B := Pi.basisFun ℂ (Fin (s+1))
  suffices h : ∀ i, β (f (B i)) (f v) = f (table s (B i) v) from
    DFunLike.congr_fun (show ((β.flip (f v)).comp f) = f.comp ((table s).flip v) from
      B.ext h) u
  intro i
  suffices h : ∀ j, β (f (B i)) (f (B j)) = f (table s (B i) (B j)) from
    DFunLike.congr_fun (show (β (f (B i))).comp f = f.comp (table s (B i)) from B.ext h) v
  intro j
  unfold f B table
  simp only [coords_basis, Basis.constr_basis, mul_power ha, coords_unit _ hz,
    ← End.mul_apply, ← pow_add, show i.val+1+j.val = i.val+j.val+1 by omega]

theorem coords_mixed (ha : ∀ u v w, β (β u v) w = β u (β v w))
    {y : Vec d} (hy : β x y = 0) (u : Vec (s+1)) :
    β (coords (β x) x s u) y = 0 := by
  suffices h : (β.flip y).comp (coords (β x) x s) = 0 from DFunLike.congr_fun h u
  apply (Pi.basisFun ℂ (Fin (s+1))).ext
  intro i
  change β (coords (β x) x s _) y = 0
  rw [coords_basis, mul_power ha, pow_succ, End.mul_apply, hy, map_zero]

end HilbertModality.Chain
