import HilbertModality.Tables

/-! The finite list as families with free indices. No coefficients or block lengths
are recovered from the input in this definition. -/
namespace HilbertModality

def fullSequence (n e : ℕ) : HF := 1 :: (List.range e).map fun i ↦ Nat.choose (n+i) (i+1)

inductive FiniteShape : HF → Prop where
  | field : FiniteShape [1]
  | f1 (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) : FiniteShape (fullSequence n e)
  | f2 (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) : FiniteShape ([1,n] ++ block 1 s)
  | f3 (n : ℕ) (hn : 3 ≤ n) : FiniteShape [1,n,Nat.choose (n+1) 2 - 1]
  | f4 (t s : ℕ) (ht : 1 ≤ t) (hs : s = 0 ∨ s = 1 ∨ 2*t ≤ s) :
      FiniteShape ([1,2] ++ block 2 t ++ block 1 s)
  | f5 (s : ℕ) (hs : 1 ≤ s) : FiniteShape ([1,2,3] ++ block 1 s)
  | f6 (s : ℕ) (hs : 2 ≤ s) : FiniteShape ([1,2,3,4] ++ block 1 s)
  | f7 (s : ℕ) (hs : s = 2 ∨ 4 ≤ s) : FiniteShape ([1,2,3,2] ++ block 1 s)
  | f8 (u : ℕ) (hl : 1 ≤ u) (hu : u ≤ 3) : FiniteShape ([1,2,3] ++ block 3 u)
  | f9 (s : ℕ) : FiniteShape ([1,3,2] ++ block 1 s)
  | f10 (t : ℕ) (ht : 2 ≤ t) (hm : t % 3 ≠ 1) : FiniteShape ([1,3] ++ block 2 t)
  | f11a : FiniteShape [1,3,4]
  | f11b : FiniteShape [1,3,5,7]
  | f12 (s : ℕ) (hs : 2 ≤ s) : FiniteShape ([1,3,6] ++ block 1 s)

variable {H : HF}

private theorem full_entry {e i : ℕ} (n : ℕ) (hi : i < e) :
    coeff (fullSequence n e) (i+1) = Nat.choose (n+i) (i+1) := by
  have hl : i+1 < (fullSequence n e).length := by simp [fullSequence, hi]
  rw [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  simp [fullSequence]

private theorem full_shape (h : f1 H = true) : FiniteShape H := by
  simp only [f1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hn,he⟩,hh⟩,hc⟩ := h
  have eq : H = fullSequence (embDim H) (lastDegree H) := by
    apply List.ext_getElem
    · simp [fullSequence, lastDegree]
      unfold lastDegree at he
      omega
    intro i hi hj
    cases i with
    | zero =>
      have hh' : H[0]? = some 1 := by cases H <;> exact hh
      rw [List.getElem?_eq_getElem hi] at hh'
      exact Option.some.inj hh'
    | succ i =>
      have hi' : i < lastDegree H := by unfold lastDegree; omega
      have hx := (hc i hi').trans (full_entry (embDim H) hi').symm
      simpa [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] using hx
  rw [eq]
  exact .f1 _ _ hn he

private theorem full_test {n e : ℕ} (hn : 1 ≤ n) (he : 1 ≤ e) :
    f1 (fullSequence n e) = true := by
  have h₁ : embDim (fullSequence n e) = n := by
    simpa [embDim] using full_entry n (show 0 < e from he)
  have h₂ : lastDegree (fullSequence n e) = e := by simp [lastDegree, fullSequence]
  simp only [f1, h₁, h₂, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range]
  exact ⟨⟨⟨hn,he⟩,rfl⟩,fun i hi ↦ full_entry n hi⟩

theorem FiniteTemplate.shape (h : FiniteTemplate H) : FiniteShape H := by
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, Bool.or_eq_true,
    Bool.false_eq_true, or_false, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with h | h | ⟨⟨hn,hs⟩,h⟩ | ⟨hn,h⟩ | ⟨⟨ht,hs⟩,h⟩ | ⟨hs,h⟩ | ⟨hs,h⟩ |
    ⟨hs,h⟩ | ⟨⟨hl,hu⟩,h⟩ | h | ⟨⟨ht,hm⟩,h⟩ | (h | h) | ⟨hs,h⟩
  · rw [h]; exact .field
  · exact full_shape h
  · rw [h]; exact .f2 _ _ hn hs
  · rw [h]; exact .f3 _ hn
  · rw [h]; exact .f4 _ _ ht (or_assoc.mp hs)
  · rw [h]; exact .f5 _ hs
  · rw [h]; exact .f6 _ hs
  · rw [h]; exact .f7 _ hs
  · rw [h]; exact .f8 _ hl hu
  · rw [h]; exact .f9 _
  · rw [h]; exact .f10 _ ht hm
  · rw [h]; exact .f11a
  · rw [h]; exact .f11b
  · rw [h]; exact .f12 _ hs

private theorem of_test (f : HF → Bool) (hm : f ∈ finiteTests) (hf : f H = true) :
    FiniteTemplate H := List.any_eq_true.mpr ⟨f,hm,hf⟩

theorem finiteTemplate_of_shape (h : FiniteShape H) : FiniteTemplate H := by
  cases h with
  | field => rfl
  | f1 n e hn he => exact of_test f1 (by simp [finiteTests]) (full_test hn he)
  | f2 n s hn hs =>
    apply of_test f2 (by simp [finiteTests])
    simp [f2, block, embDim, coeff, hn, hs]
  | f3 n hn =>
    apply of_test f3 (by simp [finiteTests])
    simp [f3, embDim, coeff, hn, monomialCount]
  | f4 t s ht hs =>
    apply of_test f4 (by simp [finiteTests])
    simp [f4, block, List.count_replicate, ht, or_assoc, hs]
  | f5 s hs =>
    apply of_test f5 (by simp [finiteTests])
    simp [f5, block, hs]
  | f6 s hs =>
    apply of_test f6 (by simp [finiteTests])
    simp [f6, block, hs]
  | f7 s hs =>
    apply of_test f7 (by simp [finiteTests])
    simp [f7, block, hs]
  | f8 u hl hu =>
    apply of_test f8 (by simp [finiteTests])
    simp [f8, block, hl, hu]
  | f9 s =>
    apply of_test f9 (by simp [finiteTests])
    simp [f9, block]
  | f10 t ht hm =>
    apply of_test f10 (by simp [finiteTests])
    simp [f10, block, ht, hm]
  | f11a => rfl
  | f11b => rfl
  | f12 s hs =>
    apply of_test f12 (by simp [finiteTests])
    simp [f12, block, hs]

theorem finiteTemplate_iff_shape (H : HF) : FiniteTemplate H ↔ FiniteShape H :=
  ⟨FiniteTemplate.shape, finiteTemplate_of_shape⟩

end HilbertModality
