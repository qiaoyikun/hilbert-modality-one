import HilbertModality.LargeEmbedding

/-!
# Classification when the penultimate layer is full

In embedding dimension at least four and socle degree at least three
a proper quotient of the full last layer has at least two parameters.
-/
namespace HilbertModality
open TopLayer LargeEmbedding

variable {H : HF}

theorem Admissible.degree_bound (ha : Admissible H) (i : ℕ) :
    coeff H (i+1) ≤ Nat.multichoose (embDim H) (i+1) := by
  induction i with
  | zero => simp [embDim]
  | succ i ih =>
    exact (ha.growth i).trans (((Lex.raise_mono (i+1)) ih).trans_eq (Lex.raise_full i _))

theorem Admissible.full_below (ha : Admissible H) (hn : 0 < embDim H) {d : ℕ}
    (h : coeff H (d+1) = Nat.multichoose (embDim H) (d+1)) (i : ℕ) (hi : i ≤ d) :
    coeff H (i+1) = Nat.multichoose (embDim H) (i+1) := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ d ih =>
    rcases hi.eq_or_lt with hi | hi
    · exact hi.symm ▸ h
    refine ih ?_ (by omega)
    apply (ha.degree_bound d).eq_or_lt.resolve_right
    intro hl
    exact (ha.growth d).not_gt ((Lex.raise_lt hn hl).trans_eq h.symm)

theorem Admissible.full_of_last (ha : Admissible H) (hn : 0 < embDim H)
    (he : 1 ≤ lastDegree H) (hf : coeff H (lastDegree H) = monomialCount (embDim H) (lastDegree H)) :
    f1 H = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hn,decide_eq_true he⟩,
      (Bool.and_eq_true_iff.mp ha.wellFormed).1⟩,List.all_eq_true.mpr ?_⟩
  intro i hi
  apply beq_iff_eq.mpr
  rw [monomialCount,← Nat.multichoose_eq] at hf ⊢
  have hi' := List.mem_range.mp hi
  exact ha.full_below hn (d := lastDegree H - 1) (by rwa [Nat.sub_add_cancel he]) i (by omega)

theorem lower_of_large_capacity (ha : Admissible H) (he : 2 ≤ lastDegree H)
    (hm : embDim H * embDim H + 2 ≤ capacity H)
    (hq : coeff H (lastDegree H) < capacity H) : ModalityAtLeast H 2 := by
  apply lastLayer_lower ha
  have hp : 0 < coeff H (lastDegree H) := by
    obtain ⟨n,L,q,rfl⟩ := shape ha.wellFormed he
    rw [degree,last_coeff]
    exact (raise ha).1
  have hh : capacity H + coeff H (lastDegree H) * coeff H (lastDegree H) ≤
      capacity H * coeff H (lastDegree H) + 1 := by
    obtain ⟨a,ha'⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
    rw [ha'] at hb ⊢
    rw [hb]
    linarith only [Nat.zero_le (a*b)]
  have hq2 := Nat.mul_pos hp hp
  unfold lastLayerBound
  dsimp only
  omega

private theorem full_two_template (hn : 4 ≤ embDim H) (he : 3 ≤ lastDegree H)
    (hm : 10 ≤ coeff H 2) (ha : Admissible H)
    (ht : FiniteTemplate H ∨ OneTemplate H) : f1 H = true := by
  obtain ⟨n,L,q,rfl⟩ := shape ha.wellFormed (by omega)
  change 4 ≤ n at hn
  rcases hn.eq_or_lt with rfl | hn
  · rw [degree] at he
    match L with
    | [] => simp at he
    | m :: R =>
      change 10 ≤ m at hm
      have hn : m ≠ 1 := by omega
      have h2 : m ≠ 2 := by omega
      have h9 : m ≠ 9 := by omega
      have hA : rowA (seq 4 (m :: R) q) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [rowA,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        generalize (seq 4 (m :: R) q).tail.count 2 = t at h
        obtain ⟨⟨⟨ht,_⟩,_⟩,h⟩ := h
        cases t <;> simp [seq,block,List.replicate_succ] at h ht
      rcases ht with hf | ho
      · simpa [FiniteTemplate,finiteTests,seq,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,
          hn,block,List.replicate_succ] using hf
      · simp only [OneTemplate,oneTests,List.any_cons,hA] at ho
        simp [rowB,rowC,rowD,rowE,rowF,rowG,narrow,seq,h9,h2,block,List.replicate_succ] at ho
        generalize List.count 2 R + List.count 2 [q] = t at ho
        cases t <;> simp [List.replicate_succ,h2] at ho
  · exact large_template (n := n) (L := L ++ [q]) hn he (by exact le_trans (by decide) hm) ht

theorem full_penultimate_dichotomy (ha : Admissible H) (hn : 4 ≤ embDim H)
    (he : 3 ≤ lastDegree H)
    (hf : coeff H (lastDegree H-1) = monomialCount (embDim H) (lastDegree H-1)) :
    (f1 H = true ∧ ModalityExactly H 0) ∨
    (¬FiniteTemplate H ∧ ¬OneTemplate H ∧ ModalityAtLeast H 2) := by
  have h : coeff H (lastDegree H-2+1) = Nat.multichoose (embDim H) (lastDegree H-2+1) := by
    rw [show lastDegree H - 2 + 1 = lastDegree H - 1 by omega,Nat.multichoose_eq]
    exact hf
  have ht := ha.full_below (by omega) h 1 (by omega)
  have h2 : 10 ≤ coeff H 2 := by
    rw [ht]
    exact le_trans (show 10 ≤ Nat.multichoose 4 2 by rw [Nat.multichoose_eq];decide)
      ((Lex.multi_strict 1).monotone hn)
  by_cases h1 : f1 H = true
  · exact .inl ⟨h1,f1_modality h1⟩
  have hx : ¬ (FiniteTemplate H ∨ OneTemplate H) := fun h ↦ h1 (full_two_template hn he h2 ha h)
  refine .inr ⟨fun h ↦ hx (.inl h),fun h ↦ hx (.inr h),?_⟩
  have hc : capacity H = monomialCount (embDim H) (lastDegree H) := by
    unfold capacity
    rw [show lastDegree H - 1 = lastDegree H - 2 + 1 by omega, h,Lex.raise_full,
      show lastDegree H - 2 + 2 = lastDegree H by omega,Nat.multichoose_eq]
    rfl
  apply lower_of_large_capacity ha (by omega)
  · rw [hc]
    exact le_trans (by omega) (large_last hn he)
  · rw [hc]
    have hl := ha.degree_bound (lastDegree H - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ lastDegree H),Nat.multichoose_eq] at hl
    exact lt_of_le_of_ne hl (fun ht ↦ h1 (ha.full_of_last (by omega) (by omega) ht))

theorem full_penultimate_classification (ha : Admissible H) (hn : 4 ≤ embDim H)
    (he : 3 ≤ lastDegree H)
    (hf : coeff H (lastDegree H-1) = monomialCount (embDim H) (lastDegree H-1)) :
    (ModalityExactly H 0 ↔ FiniteTemplate H) ∧
    (ModalityExactly H 1 ↔ OneTemplate H) ∧
    (¬FiniteTemplate H → ¬OneTemplate H → ModalityAtLeast H 2) ∧
    (ModalityAtMost H 1 ↔ FiniteTemplate H ∨ OneTemplate H) ∧
    (FinitelyManyClasses H ↔ FiniteTemplate H) := by
  suffices h : (ModalityExactly H 0 ↔ FiniteTemplate H) ∧
      (ModalityExactly H 1 ↔ OneTemplate H) by
    have ht := (atMost_one_iff ha).trans (or_congr h.1 h.2)
    refine ⟨h.1,h.2,?_,ht,(finitenessCriterion H ha).symm.trans h.1⟩
    intro h₀ h₁
    by_contra hu
    exact ((ht.mp hu).elim h₀ h₁)
  rcases full_penultimate_dichotomy ha hn he hf with ⟨h,h₀⟩ | ⟨hnf,hno,h₂⟩
  · have ht := FirstFiniteRows.template (H := H) (.inr (.inl h))
    exact ⟨⟨fun _ ↦ ht,fun _ ↦ h₀⟩,⟨fun h₁ ↦ (h₀.2 h₁.1).elim,
      fun ho ↦ (finite_one_disjoint H ⟨ht,ho⟩).elim⟩⟩
  · exact ⟨⟨fun h ↦ (h.2 (modalityAtLeast_mono (by decide : 1 ≤ 2) h₂)).elim,
      fun h ↦ (hnf h).elim⟩,⟨fun h ↦ (h.2 h₂).elim,fun h ↦ (hno h).elim⟩⟩

end HilbertModality
