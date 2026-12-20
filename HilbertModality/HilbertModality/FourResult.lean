import HilbertModality.RowInverse
import HilbertModality.GapBlocks
import HilbertModality.AxisCount
import HilbertModality.WindowLower

noncomputable section
namespace HilbertModality.Rows.Four
open Lex TopLayer

abbrev H : HF := [1,4,5,7]
abbrev Out := Box 2 3
abbrev Input := Fin 3 × Out
abbrev X := Input → ℂ
def R := stop H (lex H)

def ij : Fin 3 → ℕ × ℕ := ![(2,2),(2,3),(3,3)]
def w (i : Fin 3) : W := {(ij i).1,(ij i).2}

theorem w_inj : Function.Injective w := by
  intro i j h
  have hx := congrArg (Multiset.count 3) h
  fin_cases i <;> fin_cases j <;> simp [w,ij,Multiset.count_cons] at *

theorem w_box (i) : w i ∈ box 4 2 := by
  fin_cases i <;> simp [mem_box,w,ij]

theorem w_large (i) : Inside (fun j ↦ 2 ≤ j ∧ j < 4) (w i) := by
  fin_cases i <;> simp [Inside,w,ij]

def c (x : X) (j : Out) := mix w (fun i ↦ x (i,j))
def data (x : X) := changed R slot (c x)

theorem c_at (x : X) (i) (j : Out) : c x j (w i) = x (i,j) := mix_at w_inj _ _

theorem c_box (x : X) (j : Out) : Supported 2 (c x j) ∧ Bounded 4 (c x j) :=
  mix_box _ w_box

theorem active (x : X) (j : Out) (a : W) (ha : ¬ Inside (fun k ↦ 2 ≤ k ∧ k < 4) a) :
    c x j a = 0 :=
  mix_zero _ (fun i h ↦ ha (h.symm ▸ w_large i))

theorem adm : Admissible H := by unfold Admissible;decide

theorem low : R 1 = plain (box 4 1) := lex_first H

theorem bend (x : X) : Bend H R 2 3 slot (c x) := by
  have hl := lex_layered adm (lastDegree H)
  refine ⟨hl.valid adm.wellFormed,hl.hom,le_rfl,by decide,
    fun j ↦ (mem_box.mp j.property).1,fun j ↦ (c_box x j).1,?_,?_⟩
  · intro j i
    exact in_box (k := 1) low.ge ((c_box x j).1.shifted _) ((c_box x j).2.shifted _)
  intro k hk f hf
  rw [R,(hl.valid adm.wellFormed).cut k (by omega) hk] at hf
  contradiction

theorem letters {x} (B : Model H (data x)) : B.letters 4 := (bend x).letters low B

theorem first (x) : data x 1 = plain (box 4 1) :=
  ((bend x).same (by decide) (by decide)).trans low

theorem second (x) : data x 2 = lex H 2 := (bend x).same (by decide) (by decide)

variable {x y : X} {B : Model H (data x)} {C : Model H (data y)} {u : Arrow B C}
variable {A F : Subst 4}

theorem absent {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    ({i,j} : W) ∉ seg 2 (coeff H 2) := by
  intro h
  have hb := (mem_box.mp (seg_bounded (n := 3) (by rw [Nat.multichoose_eq];decide) h)).2
  have hi' := hb i (by simp)
  have hj' := hb j (by simp)
  have hm := missing (H := H) (by decide : 0 < 3) (by decide : 0 < 2) (by decide)
  have hi2 : i = 2 := by omega
  have hj2 : j = 2 := by omega
  subst i j
  exact hm h

theorem block (hu : u.Has A) (i) (hi : 2 ≤ i) (j : Fin 4) (hj : j.val < 2) :
    A i j = 0 := by
  apply Gap.block hu (bend x).valid (by decide : 0 < 2)
  · rw [Gap.Lost,second]
    exact fun _ hp ↦ lex_miss hp (absent hi hi)
  rw [second,point_axis]
  exact lex_cover (by decide : 0 < 2) (by decide : monomialCount 2 2 ≤ coeff H 2)
    (delta_mem (axis_box _ hj))

theorem comparison (hu : u.Has A) (i : Fin 3) (l : Out) :
    pull A (w i) (c y l) = ∑ j : Out, x (i,j) * pull A (slot j) (delta (slot l)) := by
  have hp : delta (slot l) ∈ R 3 :=
    lex_cover (by decide : 0 < 3) (by decide : monomialCount 2 3 ≤ coeff H 3)
      (delta_mem l.property)
  have h₁ := (w_large i _ (show (ij i).1 ∈ w i by simp [w])).1
  have h₂ := (w_large i _ (show (ij i).2 ∈ w i by simp [w])).1
  have hx : ∀ p ∈ R 2, p (w i) = 0 :=
    fun _ hp ↦ lex_miss (H := H) (d := 2) hp (absent h₁ h₂)
  have he := (bend x).compare_box (bend y) hu hp (box_mem (delta_mem l.property)).2
    (i := (ij i).1) (a := {(ij i).2}) (by simp) hx (block hu _ h₁)
    ⟨_,Multiset.mem_singleton_self _,block hu _ h₂⟩
  change (∑ j : Out, pull A (w i) (c y j) * delta (slot l) (slot j)) =
    ∑ j : Out, c x j (w i) * pull A (slot j) (delta (slot l)) at he
  simpa only [unmix,c_at,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using he

theorem recover (hu : u.Has A) (hf : u.inv.Has F) (i : Fin 3) (j : Out) :
    x (i,j) = ∑ l : Out, pull A (w i) (c y l) * pull F (slot l) (delta (slot j)) :=
  solve_block hu hf (first x) (by decide : 2 ≤ 4) (block hf)
    (fun j ↦ x (i,j)) (fun l ↦ pull A (w i) (c y l)) (comparison hu i) j
end HilbertModality.Rows.Four

/-! Twelve independent coefficients. An isomorphism only uses the two
two-dimensional diagonal blocks of its tangent map and its inverse. -/
namespace HilbertModality.Rows.Four
open Lex TopLayer

variable {x y : X} {B : Model H (data x)} {C : Model H (data y)} {u : Arrow B C}
variable {A F : Subst 4}

abbrev Params := Fin 4 × Fin 2 → ℂ

def mat (a : Params) : Subst 4 :=
  fun i j ↦ if h : i < 4 then a (⟨i,h⟩,⟨j.val%2,by omega⟩) else 0

def code (A F : Subst 4) : Params :=
  fun p ↦ if p.1.val < 2 then F p.1.val ⟨p.2.val,by omega⟩
    else A p.1.val ⟨p.2.val+2,by omega⟩

theorem poly (i) (j : Fin 4) : PolyOn id (fun a ↦ mat a i j) := by
  by_cases h : i < 4
  · simp only [mat,dif_pos h];exact PolyOn.coord id _
  simp only [mat,dif_neg h];exact PolyOn.const id _

theorem input (i : Fin 3) (j : Out) :
    pull (mat (code A F)) (w i) (c y j) = pull A (w i) (c y j) := by
  apply pull_window (w_large i) (active y j)
  intro k hk l hl
  rw [mat,dif_pos hk.2,code,if_neg (by dsimp;omega)]
  exact congrArg (A k) (Fin.ext (by dsimp;omega))

theorem output (i j : Out) :
    pull (mat (code A F)) (slot i) (delta (slot j)) = pull F (slot i) (delta (slot j)) := by
  apply pull_window (P := fun i ↦ i < 2) (Q := fun j ↦ j < 2)
    (mem_box.mp i.property).2 (box_mem (delta_mem j.property)).2
  intro k hk l hl
  rw [mat,dif_pos (by omega),code,if_pos hk]
  exact congrArg (F k) (Fin.ext (by dsimp;omega))

def orbit (y : X) (a : Params) (p : Input) :=
  ∑ l : Out, pull (mat a) (w p.1) (c y l) * pull (mat a) (slot l) (delta (slot p.2))

theorem lower : ModalityAtLeast [1,4,5,7] 1 := by
  refine polynomial_count (H := H) (κ := Fin 4 × Fin 2) Set.univ data
    (fun x _ ↦ (bend x).valid) ?_ ?_
  · rw [Extra.univ_dim,natDim_le_natDim,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change 4*2+1 ≤ Fintype.card (Fin 3 × Box 2 3)
    rw [Fintype.card_prod,Fintype.card_fin,box_count]
    decide
  intro y _ C
  refine ⟨orbit y,?_,?_⟩
  · intro p
    exact PolyOn.sum (f := fun a l ↦ pull (mat a) (w p.1) (c y l) *
      pull (mat a) (slot l) (delta (slot p.2)))
      (fun _ ↦ (pull_poly poly _ _).mul (pull_poly poly _ _))
  intro x _ B u
  obtain ⟨A,hu⟩ := u.matrix (letters B) (letters C)
  obtain ⟨F,hv⟩ := u.inv.matrix (letters C) (letters B)
  refine ⟨code (sub A) (sub F),?_⟩
  funext p
  rw [orbit,recover hu hv p.1 p.2]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [input,output]

end HilbertModality.Rows.Four
