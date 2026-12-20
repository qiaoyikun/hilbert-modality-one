import HilbertModality.Powers

/-! Monomial order ideals and their degree counts. -/

namespace HilbertModality

/-- The standard monomials are finite multisets of indices, closed under division. -/
def StandardSet (H : HF) (S : Finset (Multiset ℕ)) : Prop :=
  0 ∈ S ∧ (∀ a b : Multiset ℕ, a + b ∈ S → a ∈ S) ∧
    ∀ i : ℕ, (S.filter fun a ↦ a.card = i).card = coeff H i

theorem StandardSet.tail_card {H : HF} {S : Finset (Multiset ℕ)} (hs : StandardSet H S)
    (i : ℕ) : (S.filter fun a ↦ i ≤ a.card).card = (H.drop i).sum := by
  by_cases hi : H.length ≤ i
  · rw [List.drop_eq_nil_of_le hi, List.sum_nil, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨haS, hge⟩ := Finset.mem_filter.mp ha
    have h0 := hs.2.2 a.card
    rw [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (hi.trans hge)] at h0
    exact (Finset.card_eq_zero.mp h0 ▸
      (show a ∈ S.filter (fun b ↦ b.card = a.card) from
        Finset.mem_filter.mpr ⟨haS, rfl⟩) : a ∈ (∅ : Finset (Multiset ℕ))) |>
      Finset.notMem_empty a
  · rw [drop_sum_eq, ← hs.2.2, ← hs.tail_card (i + 1)]
    have he := (S.filter fun a ↦ i ≤ a.card).filter_card_add_filter_neg_card_eq_card
      (fun a ↦ a.card = i)
    rw [Finset.filter_filter, Finset.filter_filter] at he
    rw [← he]
    apply congrArg₂ Nat.add <;> apply congrArg Finset.card <;> ext a <;>
      simp only [Finset.mem_filter, and_congr_right_iff] <;> intro _ <;> omega
termination_by H.length - i
decreasing_by omega

end HilbertModality
