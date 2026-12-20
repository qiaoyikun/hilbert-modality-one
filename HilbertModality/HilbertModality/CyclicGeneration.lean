import HilbertModality.CyclicIndices

/-! Generation of the shifted columns and closure of polynomial tables under subtraction. -/
noncomputable section
namespace HilbertModality.Tower
open Module Infinitesimal
variable {d : ℕ}

theorem Pairs.column_mem {ι : Type} {ℓ : ι → ℕ} {d : ℕ} {B : Frame ℓ d}
    {C : ι → ι → Vec d} {p : ι}
    (h : Pairs B C) (hp : ∀ i, C p i = col B i 1) (i : ι)
    {k u : ℕ} (ht : u ≤ k) : col B i k ∈ powerFromOne (law B C) u := by
  induction u generalizing k with
  | zero => exact Submodule.mem_top
  | succ u ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hv := product_mem _ (col B p 0) (ih (k := k) (by omega))
    rw [h.pure hp,shift_col,Nat.zero_add,Nat.add_comm 1] at hv
    exact hv

theorem PolyVec.sub {ι : Type} {u v : (ι → ℂ) → Vec d} (a : PolyVec u) (b : PolyVec v) :
    PolyVec (fun t ↦ u t-v t) := fun i ↦ (a i).sub (b i)

end HilbertModality.Tower
