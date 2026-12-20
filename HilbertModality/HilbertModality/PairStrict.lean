import HilbertModality.PairMatrix
import HilbertModality.RowParam

noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {d q t : ℕ}

namespace Strict

variable {x y : X d t}

def data (H : HF) (q : ℕ) (x : X d t) :=
  extend H (place rows d (Set.range (family q x))) d axis

structure Info (H : HF) (d q t : ℕ) : Prop extends Shape H d where
  width : q ≤ 3
  rank : coeff H d = q+t
  after : coeff H (d+1) = q
  bound : q+t ≤ 2*d+1

variable (h : Info H d q t)
include h

theorem here (x : X d t) : data H q x d = Set.range (family q x) := by
  rw [data,initial h.len le_rfl,place,if_pos rfl]

theorem first (x : X d t) : data H q x 1 = plain (box 3 1) := by
  have := h.depth
  rw [data,initial h.len (by omega),place,if_neg (by omega),low]

theorem second (x : X d t) : data H q x 2 = rows 2 := by
  have := h.depth
  rw [data,initial h.len (by omega),place,if_neg (by omega)]

theorem inserted (hx : x ∈ good d q t) :
    Layered H d (place rows d (Set.range (family q x))) := by
  have hd := h.depth
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hr : Layered H l rows := layered h.toShape
  apply hr.insert
  · exact sized _ (by simp [h.rank]) hx
  · rintro _ ⟨j,rfl⟩;exact (normal (by omega) h.width x j).supp
  rintro _ ⟨j,rfl⟩ i
  exact ((normal (by omega) h.width x j).step (by omega) i).mem (by omega)

theorem valid (hx : x ∈ good d q t) : Valid H (data H q x) := by
  have := h.depth
  have := h.width
  have hr := h.after
  apply axes h.adm (by omega) (by omega) (inserted h hx)
  intro i hi
  rw [hull,place,if_pos rfl]
  exact Submodule.subset_span ⟨.inl ⟨i,hi.trans_eq hr⟩,rfl⟩

theorem letters (hx : x ∈ good d q t) (B : Model H (data H q x)) : B.letters 3 := by
  apply letters_box B (first h x)
  intro k hk f hf _ _
  by_cases hh : k ≤ d
  · rw [data,initial h.len hh] at hf
    exact (inserted h hx).homogeneous _ (by omega) hh _ hf _ (by simp;omega)
  by_cases he : k ≤ lastDegree H
  · rw [data,later he (by omega)] at hf
    obtain ⟨i,rfl⟩ := hf
    exact point_support _ _ _ (by simp;omega)
  simp [data,extend,stop,he] at hf

theorem marked {B : Model H (data H q x)} {C : Model H (data H q y)} {u : Arrow B C}
    {A : Subst 3} (ha : Action u A) : Mark A q := by
  by_cases he : d+1 ≤ lastDegree H
  · have hr (s : X d t) : data H q s (d+1) = points axis (d+1) q := by
      rw [data,later he (by omega),h.after]
    exact mark ha (by have := h.depth;omega) (hr x) (hr y)
  have hz := h.after.symm.trans (beyond (by omega))
  exact ⟨fun _ _ _ ht ↦ by omega⟩

end Strict

end HilbertModality.Rows.Pair
