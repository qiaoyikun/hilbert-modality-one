import HilbertModality.Segments

/-! The sets built by successive largest-variable blocks are lexicographic
initial segments when monomials are compared in reverse variable order. -/
namespace HilbertModality.Lex

private theorem bounded_of_lex {a b : Multiset ℕ} {n : ℕ}
    (hlt : ∃ j, a.count j < b.count j ∧ ∀ i, j < i → a.count i = b.count i)
    (hb : ∀ i ∈ b, i < n) : ∀ i ∈ a, i < n := by
  obtain ⟨j, hj, he⟩ := hlt
  have hjn := hb j (Multiset.count_pos.mp ((Nat.zero_le _).trans_lt hj))
  intro i hi
  by_cases hji : j < i
  · apply hb
    rw [← Multiset.count_pos, ← he i hji]
    exact Multiset.count_pos.mpr hi
  · omega

/-- A monomial preceding a retained monomial of the same degree is retained. -/
theorem seg_lex {d h : ℕ} (a b : Multiset ℕ) (hc : a.card = b.card)
    (hlt : ∃ j, a.count j < b.count j ∧ ∀ i, j < i → a.count i = b.count i)
    (hb : b ∈ seg d h) : a ∈ seg d h := by
  have ha := hc.trans (degree hb)
  induction d generalizing a b h with
  | zero =>
    have hb₀ := degree hb
    rw [Multiset.card_eq_zero.mp ha, Multiset.card_eq_zero.mp hb₀] at hlt
    simp at hlt
  | succ d ih =>
    rw [seg, Finset.mem_union] at hb ⊢
    rcases hb with hbox | him
    · exact Or.inl (mem_box.mpr ⟨ha, bounded_of_lex hlt (mem_box.mp hbox).2⟩)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp him
    by_cases hmem : base d h ∈ a
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hmem
      simp only [Multiset.card_cons, Nat.add_right_cancel_iff] at hc ha
      simp only [Multiset.count_cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] at hlt
      exact Or.inr (Finset.mem_image.mpr ⟨u, ih u v hc hlt hv ha, rfl⟩)
    · have hv' := (mem_box.mp (seg_bounded (rem_lt d h).le hv)).2
      have hb' : ∀ i ∈ base d h ::ₘ v, i < base d h + 1 := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hm
        · exact Nat.lt_succ_self _
        · exact hv' i hm
      refine Or.inl (mem_box.mpr ⟨ha, fun i hi ↦ ?_⟩)
      have hi' := bounded_of_lex hlt hb' i hi
      have hne : i ≠ base d h := fun he ↦ hmem (he ▸ hi)
      omega

end HilbertModality.Lex

