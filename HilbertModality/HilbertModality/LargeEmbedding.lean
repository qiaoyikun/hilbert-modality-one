import HilbertModality.ExtraBounds

/-! Lower bounds after increasing the embedding dimension of a full algebra. -/
namespace HilbertModality.LargeEmbedding
open TopLayer
variable {n b q : ℕ} {L : HF}

theorem change_first (ha : Admissible (1 :: n :: L)) (hb : 0 < b)
    (h : coeff (1 :: n :: L) 2 ≤ monomialCount b 2) : Admissible (1 :: b :: L) := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩
  · have hw := ha.wellFormed
    simp [wellFormed,hb] at hw ⊢
    exact hw.2
  rintro (_|j) _
  · apply decide_eq_true
    rw [ShadowBound.one,Nat.multichoose_eq]
    exact h
  · exact decide_eq_true (ha.growth (j+1))

theorem strict_two {a n : ℕ} (h : a < n) : monomialCount a 2 < monomialCount n 2 := by
  simp only [monomialCount, ← Nat.multichoose_eq]
  exact Lex.multi_strict 1 h

private theorem cubic (hn : 4 ≤ n) : n*n + 3 ≤ Nat.multichoose n 3 := by
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.multichoose_eq]; decide
  | succ n hn ih =>
    have h : (n+1+1)*(n+1) = Nat.multichoose (n+1) 2 * 2 := by
      simpa [Nat.multichoose_eq] using Nat.succ_mul_choose_eq (n+1) 1
    rw [Nat.multichoose_succ_succ n 2]
    nlinarith only [ih,h,hn]

theorem large_last (hn : 4 ≤ n) {d : ℕ} (hd : 3 ≤ d) : n*n + 3 ≤ monomialCount n d := by
  rw [monomialCount,← Nat.multichoose_eq]
  induction d, hd using Nat.le_induction with
  | base => exact cubic hn
  | succ d _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.multichoose_succ_succ]
      exact ih.trans (Nat.le_add_left _ _)

theorem full_extension (hn : 4 ≤ n) (he : 1 ≤ L.length) (hf : f1 (seq n L q) = true) :
    ModalityAtLeast (seq (n+1) L q) 2 := by
  have h (i) (hi : i < lastDegree (seq n L q)) :
      coeff (seq n L q) (i+1) = monomialCount n (i+1) :=
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 i (List.mem_range.mpr hi))
  refine extra_lower (f1_admissible hf) he ?_ ?_
  · rw [h 1 (by rw [degree];omega)]
    exact fun _ ha ↦ strict_two ha
  · have ht := h (L.length+1) (by rw [degree];omega)
    rw [last_coeff] at ht
    rw [ht,show monomialCount 1 2 = 1 by decide,one_mul]
    have hl := large_last hn (d := L.length+1+1) (by omega)
    omega

private theorem notA (hn : 5 ≤ n) : rowA (1 :: n :: L) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [rowA,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  generalize (1 :: n :: L).tail.count 2 = t at h
  obtain ⟨⟨⟨ht,_⟩,_⟩,h⟩ := h
  cases t with
  | zero => omega
  | succ t => simp [block,List.replicate_succ,show n ≠ 2 by omega] at h

set_option maxHeartbeats 800000 in
theorem large_template (hn : 5 ≤ n) (he : 3 ≤ lastDegree (1 :: n :: L))
    (hm : 2 ≤ coeff (1 :: n :: L) 2)
    (ht : FiniteTemplate (1 :: n :: L) ∨ OneTemplate (1 :: n :: L)) :
    f1 (1 :: n :: L) = true := by
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  match L with
  | [] | [_] => simp [lastDegree] at he
  | m :: t :: R =>
    change 2 ≤ m at hm
    have hm' : m ≠ 1 := by omega
    have ha := notA (L := m :: t :: R) hn
    rcases ht with hf | ho
    · simpa [FiniteTemplate,finiteTests,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,
        h2,h3,hm',block,List.replicate_succ] using hf
    · simp [OneTemplate,oneTests,ha,rowB,rowC,rowD,rowE,rowF,rowG,narrow,h2,h3,h4] at ho

end HilbertModality.LargeEmbedding
