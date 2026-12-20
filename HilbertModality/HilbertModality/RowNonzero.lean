import HilbertModality.RowTail

noncomputable section
namespace HilbertModality.Rows
open Module TopLayer

variable {H : HF} {R S : System} {n : ℕ}

theorem letter_mem {i : ℕ} (hr : R 1 = plain (Lex.box n 1)) (hi : i < n) :
    delta {i} ∈ R 1 := by
  rw [hr]
  exact delta_mem (Lex.mem_box.mpr ⟨by simp,by simpa using hi⟩)

theorem letter_ker {B : Model H R} {i : ℕ} {L} (hL : B.Records L (delta {i}))
    {x : Space H} (hx : x ∈ powerFromOne B.law 1) : L x = 0 := by
  refine B.kills ?_ hx
  intro a ha
  rw [hL a (by omega)]
  exact (show Supported 1 (delta {i}) from delta_support {i}) a (by omega)

theorem letter_ne {B : Model H R} {i : ℕ} (hr : R 1 = plain (Lex.box n 1)) (hi : i < n) :
    B.val {i} ∉ powerFromOne B.law 1 := by
  obtain ⟨L,hL⟩ := B.pick (by decide) (letter_mem hr hi)
  intro hm
  have he := letter_ker hL hm
  rw [hL _ (by simp),delta,if_pos rfl] at he
  exact one_ne_zero he

namespace Arrow
variable {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Subst n}

theorem Has.row (h : u.Has A) (hr : R 1 = plain (Lex.box n 1))
    {i : ℕ} (hi : i < n) : ∃ j, A i j ≠ 0 := by
  by_contra! hj
  have hx := u.inv.mem (h i)
  change u.g.symm _ ∈ _ at hx
  simp only [Model.lin,hj,zero_smul,Finset.sum_const_zero,sub_zero,
    LinearEquiv.symm_apply_apply] at hx
  exact letter_ne hr hi hx

theorem Has.column (h : u.Has A) (hs : S 1 = plain (Lex.box n 1)) (j : Fin n) :
    ∃ i, A i j ≠ 0 := by
  by_contra! hi
  obtain ⟨L,hL⟩ := C.pick (by decide) (letter_mem hs j.isLt)
  have hh (a : W) (ha : 0 < a.card) : L (u.g (B.val a)) = 0 := by
    rcases (show 1 ≤ a.card from ha).eq_or_lt with he|he
    · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp he.symm
      have hc := letter_ker hL (h i)
      rw [map_sub,sub_eq_zero] at hc
      rw [hc,Model.lin,map_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [map_smul,hL _ (by simp),delta]
      split
      · rename_i he
        have he' : k = j := Fin.ext (Multiset.singleton_inj.mp he)
        simp [he',hi]
      · simp
    exact letter_ker hL (u.mem (B.positive he))
  have hz : L.comp u.g.toLinearMap = 0 := linear_eq B.gen fun a ha ↦ hh a ha
  have hq := DFunLike.congr_fun hz (u.g.symm (C.val {j.val}))
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    hL _ (by simp),delta,if_pos rfl,LinearMap.zero_apply] at hq
  exact one_ne_zero hq

end Arrow
end HilbertModality.Rows
