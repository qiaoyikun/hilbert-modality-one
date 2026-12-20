import HilbertModality.GapCollinear

/-! Coordinate subspaces of matrices and constraints from leading relations. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {k n : ℕ}
open Lex

namespace Mask

abbrev Slot (S : Finset (Fin n × Fin n)) := ↥S

def mat (S : Finset (Fin n × Fin n)) (z : Slot S → ℂ) : Mat n n :=
  fun p ↦ if h : p ∈ S then z ⟨p,h⟩ else 0

theorem entries (S : Finset (Fin n × Fin n)) (p) : PolyOn id fun z ↦ mat S z p := by
  by_cases h : p ∈ S
  · simp only [mat,dif_pos h];exact PolyOn.coord _ _
  simp only [mat,dif_neg h];exact PolyOn.const _ _

theorem poly (S : Finset (Fin n × Fin n)) (i j) : PolyOn id fun z ↦ sub (mat S z) i j := by
  by_cases h : i < n
  · simp only [sub,dif_pos h]
    exact entries _ _
  simp only [sub,dif_neg h]
  exact PolyOn.const _ _

theorem pack {S : Finset (Fin n × Fin n)} (A : Mat n n)
    (h : ∀ i j, (i,j) ∉ S → A (i,j) = 0) : ∃ z, mat S z = A := by
  refine ⟨fun p ↦ A p.val,?_⟩
  funext p
  obtain ⟨i,j⟩ := p
  rw [mat]
  split
  · rfl
  next hh => exact (h i j hh).symm

end Mask

theorem Arrow.constraint {R S : System} {B : Model H R} {C : Model H S}
    {u : Arrow B C} {A : Subst n} (hu : u.Has A) (hr : Valid H R) (hs : Valid H S)
    (hk : 0 < k) {a : W} (ha : a.card = k) (hx : ∀ f ∈ R k, f a = 0)
    {g} (hg : g ∈ S k) : pull A a g = 0 := by
  obtain ⟨p,hp,he⟩ := u.transport hu hr hk (read hk hg) (hs.support _ hk _ hg)
  rw [he a ha]
  clear he
  induction hp using Submodule.span_induction with
  | mem x h => exact hx x h
  | zero => rfl
  | add _ _ _ _ h h' => simp [h,h']
  | smul _ _ _ h => simp [h]

variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Subst n}

theorem pull_pair (A : Subst n) (i j : ℕ) {l m : Fin n} (hh : l ≠ m) :
    pull A (i ::ₘ {j}) (delta (l.val ::ₘ {m.val})) = A i l * A j m + A i m * A j l := by
  have ht (a b : Fin n) :
      delta (l.val ::ₘ {m.val}) (a.val ::ₘ {b.val}) =
        (if a = l then if b = m then 1 else 0 else 0) +
        (if a = m then if b = l then 1 else 0 else 0) := by
    have h : l.val ≠ m.val := fun h ↦ hh (Fin.ext h)
    simp only [delta,Stem.two_eq,Fin.ext_iff]
    split_ifs <;> first | norm_num;done | omega
  rw [pull_cons]
  simp [Stem.pull_one,ht,mul_add,Finset.sum_add_distrib]

theorem Arrow.hit (hu : u.Has A) (hl : S 1 = plain (box n 1))
    (hb : B.letters n) (hc : C.letters n) (i : Fin n) :
    ∃ j : Fin n, A j.val i ≠ 0 := by
  obtain ⟨F,hF⟩ := u.inv.matrix hc hb
  have he := congrFun (Arrow.reverse_act hu hF hl (axis_active i.isLt)) i.val
  by_contra! hx
  rw [act,axis,if_pos rfl] at he
  simp [act_axis,hx] at he

theorem Arrow.chosen (hu : u.Has A) (hl : S 1 = plain (box n 1))
    (hb : B.letters n) (hc : C.letters n) {i : Fin n}
    (h : ∀ j : Fin n, i.val ≠ j.val → A j.val i = 0) : A i.val i ≠ 0 := by
  obtain ⟨j,hj⟩ := Arrow.hit hu hl hb hc i
  have : i = j := Fin.ext (not_ne_iff.mp (mt (h j) hj))
  subst j
  exact hj
end HilbertModality.Rows
