import HilbertModality.Shadow
import HilbertModality.StandardSet
import HilbertModality.Realization

/-! An explicit finite order ideal for every admissible sequence. -/
namespace HilbertModality

theorem Admissible.wellFormed {H : HF} (h : Admissible H) : wellFormed H = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem Admissible.growth {H : HF} (h : Admissible H) (i : ℕ) :
    coeff H (i + 2) ≤ macaulay (i + 1) (coeff H (i + 1)) := by
  by_cases hi : i + 2 < H.length
  · have h' := (Bool.and_eq_true_iff.mp h).2
    have hi' : i < lastDegree H - 1 := by unfold lastDegree; omega
    exact of_decide_eq_true (List.all_eq_true.mp h' i (List.mem_range.mpr hi'))
  · simp [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

namespace Lex

def standard (H : HF) : Finset (Multiset ℕ) :=
  (Finset.range H.length).biUnion fun i ↦ seg i (coeff H i)

theorem mem_standard {H : HF} {a : Multiset ℕ} :
    a ∈ standard H ↔ a ∈ seg a.card (coeff H a.card) := by
  rw [standard, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, h⟩
    rw [degree h]
    exact h
  · intro ha
    refine ⟨a.card, Finset.mem_range.mpr ?_, ha⟩
    by_contra! hb
    have h0 : coeff H a.card = 0 := by
      simp [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hb]
    rw [h0, Finset.card_eq_zero.mp (seg_card _ 0 (by simp))] at ha
    contradiction

theorem slice (H : HF) (i : ℕ) :
    ((standard H).filter fun a ↦ a.card = i) = seg i (coeff H i) := by
  ext a
  rw [Finset.mem_filter, mem_standard]
  constructor
  · rintro ⟨ha, hc⟩
    rwa [hc] at ha
  · intro ha
    exact ⟨by rw [degree ha]; exact ha, degree ha⟩

variable {H : HF} (h : Admissible H)
include h

theorem zero_mem_standard : 0 ∈ standard H := by
  simp [mem_standard, coeff_zero h.wellFormed, seg]

theorem erase_letter (x : ℕ) (a : Multiset ℕ) (ha : x ::ₘ a ∈ standard H) :
    a ∈ standard H := by
  by_cases hz : a.card = 0
  · rw [Multiset.card_eq_zero.mp hz]
    exact zero_mem_standard h
  rw [mem_standard, Multiset.card_cons] at ha
  rw [mem_standard]
  apply shadow (x := x)
  apply seg_mono _ _ ha
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hi]
  exact h.growth i

theorem standardSet : StandardSet H (standard H) := by
  refine ⟨zero_mem_standard h, ?_, ?_⟩
  · intro a b hab
    induction b using Multiset.induction_on with
    | empty => simpa using hab
    | @cons i b ih =>
      rw [Multiset.add_cons] at hab
      exact ih (erase_letter h i _ hab)
  · intro i
    rw [slice]
    exact seg_card _ _ (fun hi ↦ by rw [hi, coeff_zero h.wellFormed])

theorem bounded : ∀ a ∈ standard H, ∀ i ∈ a, i < embDim H := by
  intro a ha i hi
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hi
  have hs := (standardSet h).2.1 ({i} : Multiset ℕ) b (by simpa using ha)
  rw [mem_standard, Multiset.card_singleton] at hs
  have he : coeff H 1 ≤ Nat.multichoose (embDim H) 1 := by simp [embDim]
  exact (mem_box.mp (seg_bounded he hs)).2 i (by simp)

end Lex
end HilbertModality
