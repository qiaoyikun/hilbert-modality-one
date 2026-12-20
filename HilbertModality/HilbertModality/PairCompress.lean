import HilbertModality.PairPlane

noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {n q : ℕ}

variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Subst 3}

namespace Tail
abbrev Scope (i : ℕ) := 1 ≤ i ∧ i ≤ 2

def get (x : Vec n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

def left (σ : Fin 3 → Bool) (x : Vec n) (i : ℕ) :=
  if i < n then get x i else if σ ⟨i%3,by omega⟩ then 0 else get x 0

def mat (σ : Fin 3 → Bool) (x : Vec n) : Subst 3 := fun i j ↦
  if j.val = 1 then left σ x i else get x 0 - left σ x i

theorem poly (σ) (i) (j : Fin 3) : PolyOn id (fun x : Vec n ↦ mat σ x i j) := by
  have hg (k) : PolyOn id (fun x : Vec n ↦ get x k) := by
    by_cases hk : k < n
    · simp only [get,dif_pos hk];exact PolyOn.coord id _
    simp only [get,dif_neg hk];exact PolyOn.const id _
  have hl : PolyOn id (fun x : Vec n ↦ left σ x i) := by
    by_cases hi : i < n
    · simp only [left,if_pos hi];exact hg _
    simp only [left,if_neg hi]
    by_cases hs : σ ⟨i%3,by omega⟩ = true
    · simp only [if_pos hs];exact PolyOn.const id _
    simp only [if_neg hs];exact hg _
  by_cases hj : j.val = 1
  · simp only [mat,if_pos hj];exact hl
  simp only [mat,if_neg hj];exact (hg _).sub hl

variable (h : Action u A)
include h

theorem equal : A 1 1 + A 1 2 = A 2 1 + A 2 2 := by
  rcases branches h with ⟨_,_,_,he⟩|⟨_,_,hx,hy⟩
  · unfold diff at he;linear_combination he
  unfold diff at hx hy;linear_combination hx + hy

theorem single (hm : Mark A q) (hu : q ≤ 3) {i} (hi : Scope i) (ht : 4-q ≤ i) :
    A i 1 = 0 ∨ A i 2 = 0 := by
  unfold Scope at hi
  rcases hu.eq_or_lt with rfl|hu
  · obtain ⟨l,_,hl⟩ := mono h hm ⟨i,by omega⟩
    by_cases hh : l = 1
    · exact .inr (hl 2 (by subst l;decide))
    exact .inl (hl 1 (Ne.symm hh))
  left
  have hj : (1 : Fin 3).val < q := by change 1 < q;omega
  exact not_ne_iff.mp fun hh ↦ by have := (hm.entries i i 1 hj hh hh).2;omega

theorem pack (hm : Mark A q) (hu : q ≤ 3) (c : ℂ) :
    ∃ σ, ∃ x : Vec (4-q), ∀ i, Scope i → ∀ j : Fin 3, Scope j.val →
      mat σ x i j = (c • A i) j := by
  classical
  let s := A 1 1 + A 1 2
  let x : Vec (4-q) := fun j ↦ c * if j.val = 0 then s else A j.val 1
  let σ := fun j : Fin 3 ↦ decide (A j.val 1 = 0)
  have hx : get x 0 = c*s := by simp [get,x,show 0 < 4-q by omega]
  refine ⟨σ,x,?_⟩
  intro i hi j hj
  have he : s = A i 1 + A i 2 := by
    obtain ⟨h₁,h₂⟩ := hi
    interval_cases i
    · rfl
    exact equal h
  have hl : left σ x i = c * A i 1 := by
    rw [left]
    split
    · rename_i ht
      simp [get,ht,x,show i ≠ 0 by unfold Scope at hi;omega]
    rename_i ht
    rw [hx]
    have hσ : σ ⟨i%3,by omega⟩ = true ↔ A i 1 = 0 := by
      simp [σ,Nat.mod_eq_of_lt (show i < 3 by unfold Scope at hi;omega)]
    split
    · rename_i hs
      rw [hσ.mp hs,mul_zero]
    rename_i hs
    rw [he,(single h hm hu hi (by omega)).resolve_left (mt hσ.mpr hs),add_zero]
  rw [mat,hl,hx,Pi.smul_apply,smul_eq_mul]
  unfold Scope at hj
  have : j = 1 ∨ j = 2 := by fin_cases j <;> simp at *
  rcases this with rfl|rfl
  · rfl
  rw [if_neg (by decide),he];ring

end Tail

end HilbertModality.Rows.Pair
