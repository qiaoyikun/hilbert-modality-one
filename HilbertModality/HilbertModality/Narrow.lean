import HilbertModality.Dimension

/-! The exact numerical partition of the three-generator narrow family. -/

namespace HilbertModality

variable {k s : ℕ}

private theorem narrow_coeff (k s i : ℕ) : coeff (narrow k s) (i + 2) =
    if i < k - 1 then 2 else if i - (k - 1) < s then 1 else 0 := by
  simp [narrow, coeff, block, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.getElem?_replicate]
  split <;> simp_all
  split <;> simp_all

theorem narrow_admissible (hk : 3 ≤ k) (s : ℕ) : Admissible (narrow k s) := by
  unfold Admissible admissibleTest
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · simp [wellFormed, narrow, block]
  · rw [List.all_eq_true]
    intro j hj
    rw [decide_eq_true_eq]
    cases j with
    | zero =>
      rw [narrow_coeff, if_pos (by omega)]
      change 2 ≤ macaulay 1 3
      decide
    | succ i =>
      rw [narrow_coeff, narrow_coeff, macaulay]
      split_ifs <;> omega

theorem f9_narrow (hk : 3 ≤ k) (s : ℕ) : f9 (narrow k s) = false := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [f9, narrow, block, List.replicate_succ]

theorem f10_narrow (hk : 3 ≤ k) :
    f10 (narrow k s) = true ↔ s = 0 ∧ k % 3 ≠ 2 := by
  simp [f10, narrow, block]
  constructor
  · rintro ⟨⟨_, hm⟩, he⟩
    have h := congrArg (List.count 1) he
    simp [List.count_replicate] at h
    omega
  · rintro ⟨rfl, hm⟩
    simp
    omega

theorem rowE_narrow (hk : 3 ≤ k) :
    rowE (narrow k s) = true ↔
      (s = 0 ∧ k % 3 = 2) ∨ (0 < s ∧ exactTwoRange k s = false) := by
  simp [rowE, narrow, block, List.count_replicate, Nat.sub_add_cancel (show 1 ≤ k by omega), hk]

private theorem f1_narrow (hk : 3 ≤ k) (s : ℕ) : f1 (narrow k s) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have he : 1 < lastDegree (narrow k s) := by
    simp [lastDegree, narrow, block]
    omega
  have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 1 (List.mem_range.mpr he)
  rw [beq_iff_eq, narrow_coeff, if_pos (by omega)] at h'
  change 2 = monomialCount 3 2 at h'
  exact absurd h' (by decide)

theorem finiteTemplate_narrow (hk : 3 ≤ k) :
    FiniteTemplate (narrow k s) ↔ s = 0 ∧ k % 3 ≠ 2 := by
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, Bool.or_eq_true,
    f1_narrow hk, f9_narrow hk, f10_narrow hk, Bool.false_eq_true, false_or, or_false]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [f2, f3, f4, f5, f6, f7, f8, f11, f12, narrow, block, List.replicate_succ]

theorem oneTemplate_narrow (hk : 3 ≤ k) :
    OneTemplate (narrow k s) ↔ rowE (narrow k s) = true := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [OneTemplate, oneTests, rowA, rowB, rowC, rowD, rowF, rowG,
    narrow, block, List.replicate_succ, List.count_replicate]

theorem exactTwoRange_iff :
    exactTwoRange k s = true ↔ (k = 3 ∧ s = 1) ∨ (k = 4 ∧ s = 2) ∨ (3 ≤ s ∧ s + 7 ≤ 2*k) := by
  simp [exactTwoRange, or_assoc]

theorem narrow_complement_iff (hk : 3 ≤ k) :
    rowE (narrow k s) = false ∧ f9 (narrow k s) = false ∧ f10 (narrow k s) = false ↔
    exactTwoRange k s = true := by
  simp only [f9_narrow hk, Bool.eq_false_iff, ne_eq, rowE_narrow hk, f10_narrow hk]
  by_cases hs : s = 0
  · subst s
    simp [exactTwoRange]
  · simp [hs, Nat.pos_of_ne_zero hs]

theorem narrow_off_lists_iff (hk : 3 ≤ k) :
    ¬FiniteTemplate (narrow k s) ∧ ¬OneTemplate (narrow k s) ↔ exactTwoRange k s = true := by
  rw [← narrow_complement_iff hk, oneTemplate_narrow hk, finiteTemplate_narrow hk]
  simp only [f9_narrow hk, Bool.eq_false_iff, ne_eq, f10_narrow hk]
  simp [and_comm]

theorem ExactTwoStatement.narrowComplement (h : ExactTwoStatement) : NarrowComplement := by
  intro k s hk H he h9 h10
  exact (h k s hk).mpr (exactTwoRange_iff.mp
    ((narrow_complement_iff hk).mp ⟨he, h9, h10⟩))

theorem NarrowComplement.exactTwoStatement (h : NarrowComplement)
    (h0 : FiniteClassification) (h1 : OneClassification) : ExactTwoStatement := by
  intro k s hk
  change ModalityExactly (narrow k s) 2 ↔ _
  rw [← exactTwoRange_iff]
  constructor
  · intro h2
    apply (narrow_off_lists_iff hk).mp
    have ha := narrow_admissible hk s
    rw [← h0 _ ha, ← h1 _ ha]
    exact ⟨fun h ↦ absurd (h2.unique h) (by decide), fun h ↦ absurd (h2.unique h) (by decide)⟩
  · intro hr
    obtain ⟨he, h9, h10⟩ := (narrow_complement_iff hk).mpr hr
    exact h k s hk he h9 h10

theorem ClassificationStatement.exactTwoStatement (h : ClassificationStatement) :
    ExactTwoStatement :=
  h.2.2.2.2.1.exactTwoStatement h.1 h.2.1

end HilbertModality
