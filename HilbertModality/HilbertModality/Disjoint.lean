import HilbertModality.Tables

/-! Disjointness of the numerical lists for modality zero and one. -/

namespace HilbertModality

namespace DisjointTables

private theorem coeff_full {H : HF} (h : f1 H = true) (i : ℕ) (hi : i < lastDegree H) :
    coeff H (i + 1) = monomialCount (embDim H) (i + 1) :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi))

private theorem f1_excluded {H : HF} (i : ℕ) (hi : i < lastDegree H)
    (h : coeff H (i + 1) ≠ monomialCount (embDim H) (i + 1)) : f1 H = false :=
  Bool.eq_false_iff.mpr fun h1 ↦ h (coeff_full h1 i hi)

private theorem no_ones {a : ℕ} (l : HF) (n : ℕ) (ha : a ≠ 1) :
    a :: l ≠ List.replicate n 1 := by
  cases n <;> simp [List.replicate_succ, ha]

private theorem shapeA (H : HF) (h : rowA H = true) : ¬ FiniteTemplate H := by
  simp only [rowA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  generalize H.tail.count 2 = k, H.tail.count 1 = s at h
  obtain ⟨⟨⟨hk, hs⟩, hr⟩, rfl⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : f1 ([1] ++ block 2 (a + 3) ++ block 1 s) = false := by
    apply f1_excluded 1
    · simp [lastDegree, block]; omega
    · change 2 ≠ monomialCount 2 2
      decide
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
  simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
    List.count_replicate, no_ones]
  omega

private theorem shapeB (H : HF) (h : rowB H = true) : ¬ FiniteTemplate H := by
  simp only [rowB, Bool.and_eq_true, beq_iff_eq] at h
  generalize (H.drop 3).count 2 = t, (H.drop 3).count 1 = s at h
  obtain ⟨hr, rfl⟩ := h
  cases t with
  | zero => simp [bRange] at hr
  | succ a =>
    have hu : f1 ([1,2,3] ++ block 2 (a + 1) ++ block 1 s) = false := by
      apply f1_excluded 2
      · simp [lastDegree, block]; omega
      · change 2 ≠ monomialCount 2 3
        decide
    simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
    cases a with
    | zero =>
      simp [bRange] at hr
      simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
        List.count_replicate, no_ones]
      omega
    | succ b =>
      simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
        List.count_replicate, no_ones]

private theorem shapeC (H : HF) (h : rowC H = true) : ¬ FiniteTemplate H := by
  simp only [rowC, Bool.and_eq_true, beq_iff_eq] at h
  generalize (H.drop 2).count 3 = m, (H.drop 2).count 2 = b, (H.drop 2).count 1 = s at h
  obtain ⟨hr, rfl⟩ := h
  simp [cRange] at hr
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr.1
  have hu : f1 ([1,2] ++ block 3 (a + 2) ++ block 2 b ++ block 1 s) = false := by
    apply f1_excluded 2
    · simp [lastDegree, block]; omega
    · change 3 ≠ monomialCount 2 3
      decide
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
  simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
    List.count_replicate, no_ones]
  constructor
  · intro _ _ he
    have hlen := congrArg List.length he
    simp at hlen
    omega
  · intro _ he
    have he' := congrArg (List.count 3) he
    simp [List.count_replicate] at he'
    omega

private theorem shapeD (H : HF) (h : rowD H = true) : ¬ FiniteTemplate H := by
  simp only [rowD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  generalize (H.drop 5).length = s, (H.drop 4).length = u at h
  rcases h with (rfl | ⟨hs, rfl⟩) | ⟨⟨hlo, hhi⟩, rfl⟩
  · unfold FiniteTemplate; decide
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have hu : f1 ([1,2,3,4,5] ++ block 1 (a + 2)) = false := by
      apply f1_excluded 4
      · simp [lastDegree, block]
      · change 1 ≠ monomialCount 2 5
        decide
    simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
    simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
      List.count_replicate, no_ones]
  · have hcases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> unfold FiniteTemplate <;> decide

private theorem shapeE (H : HF) (h : rowE H = true) : ¬ FiniteTemplate H := by
  simp only [rowE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  generalize (H.drop 2).count 2 + 1 = k, (H.drop 2).count 1 = s at h
  obtain ⟨⟨hk, rfl⟩, hr⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : f1 (narrow (a + 3) s) = false := by
    apply f1_excluded 1
    · simp [lastDegree, narrow, block]; omega
    · change 2 ≠ monomialCount 3 2
      decide
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
  simp [narrow, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
    List.count_replicate, no_ones]
  intro _ he
  have hcount := congrArg (List.count 1) he
  simp [List.count_replicate] at hcount
  omega

private theorem shapeF (H : HF) (h : rowF H = true) : ¬ FiniteTemplate H := by
  simp only [rowF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  generalize (H.drop 2).count 2 = t, (H.drop 2).count 1 = s at h
  obtain ⟨⟨ht, _⟩, rfl⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hu : f1 ([1,4] ++ block 2 (a + 1) ++ block 1 s) = false := by
    apply f1_excluded 1
    · simp [lastDegree, block]; omega
    · change 2 ≠ monomialCount 4 2
      decide
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
  simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
    List.count_replicate, no_ones]
  intro _ he hcount
  rw [← he] at hcount
  exact absurd hcount (by decide)

private theorem shapeG (H : HF) (h : rowG H = true) : ¬ FiniteTemplate H := by
  simp only [rowG, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false] at h
  generalize (H.drop 3).length = s at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hu : f1 ([1,3,3] ++ block 1 s) = false := by
      apply f1_excluded 1
      · simp [lastDegree, block]
      · change 3 ≠ monomialCount 3 2
        decide
    simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, hu]
    simp [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, block, List.replicate_succ,
      List.count_replicate, no_ones]
    intro _ he hcount
    rw [← he] at hcount
    exact absurd hcount (by decide)
  all_goals unfold FiniteTemplate; decide

end DisjointTables

open DisjointTables in
theorem finite_one_disjoint (H : HF) : ¬(FiniteTemplate H ∧ OneTemplate H) := by
  rintro ⟨hf, ho⟩
  simp only [OneTemplate, oneTests, List.any_cons, List.any_nil, Bool.or_eq_true,
    Bool.false_eq_true, or_false] at ho
  rcases ho with ha | hb | hc | hd | he | hF | hg
  · exact shapeA H ha hf
  · exact shapeB H hb hf
  · exact shapeC H hc hf
  · exact shapeD H hd hf
  · exact shapeE H he hf
  · exact shapeF H hF hf
  · exact shapeG H hg hf

end HilbertModality
