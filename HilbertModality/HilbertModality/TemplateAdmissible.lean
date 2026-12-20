import HilbertModality.Full
import HilbertModality.Carry

/-! Every finite or one-dimensional numerical template passes Macaulay's test. -/

namespace HilbertModality
namespace TemplateAdmissible

private def Valid : ℕ → ℕ → HF → Prop
  | _, _, [] => True
  | d, a, b :: L => 0 < b ∧ b ≤ macaulay (d+1) a ∧ Valid (d+1) b L

private theorem Valid.pos {d a : ℕ} {L : HF} (h : Valid d a L) :
    (L.all fun x ↦ 0 < x) = true := by
  induction L generalizing d a with
  | nil => rfl
  | cons b L ih =>
    rw [Valid] at h
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, ih h.2.2⟩

private theorem Valid.growth {d a : ℕ} {L : HF} (h : Valid d a L) {j : ℕ}
    (hj : j < L.length) :
    coeff (a :: L) (j+1) ≤ macaulay (d+j+1) (coeff (a :: L) j) := by
  induction L generalizing a d j with
  | nil => simp at hj
  | cons b L ih =>
    rw [Valid] at h
    cases j with
    | zero => exact h.2.1
    | succ j =>
      have hg := ih h.2.2 (Nat.lt_of_succ_lt_succ hj)
      rw [Nat.succ_add, ← Nat.add_succ] at hg
      exact hg

private theorem check {a : ℕ} {L : HF} (ha : 0 < a) (h : Valid 0 a L) :
    Admissible (1 :: a :: L) := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩
  · simp [wellFormed, ha, h.pos]
  · intro j hj
    apply decide_eq_true
    have hj' : j < L.length := by simpa [lastDegree] using List.mem_range.mp hj
    have hg := h.growth hj'
    rw [Nat.zero_add] at hg
    exact hg

private theorem decreasing {b : ℕ} (hb : 0 < b) {L : HF}
    (hL : ∀ d a, b ≤ a → Valid d a L) (t d a : ℕ) (ha : b ≤ a) :
    Valid d a (block b t ++ L) := by
  induction t generalizing d a with
  | zero => exact hL d a ha
  | succ t ih =>
    rw [block, List.replicate_succ, List.cons_append, Valid]
    exact ⟨hb, ha.trans (Lex.raise_ge _ _), ih _ b le_rfl⟩

private theorem lastBlock {b : ℕ} (hb : 0 < b) (t d a : ℕ) (ha : b ≤ a) :
    Valid d a (block b t) := by
  simpa only [List.append_nil] using decreasing hb (L := []) (fun _ _ _ ↦ trivial) t d a ha

private theorem twos (t s d a : ℕ) (ha : 2 ≤ a) :
    Valid d a (block 2 t ++ block 1 s) :=
  decreasing (by decide) (fun d a h ↦ lastBlock (by decide) s d a (by omega)) t d a ha

private theorem binary (m t s : ℕ) :
    Admissible ([1,2] ++ block 3 m ++ block 2 t ++ block 1 s) := by
  cases m with
  | zero => exact check (by decide) (twos t s 0 2 le_rfl)
  | succ m =>
    simp only [block, List.replicate_succ, List.cons_append, List.nil_append, List.append_assoc]
    apply check (by decide)
    rw [Valid]
    exact ⟨by decide, by decide, decreasing (b := 3) (by decide)
      (fun d a h ↦ twos t s d a (by omega)) m 1 3 le_rfl⟩

private theorem almost_full (n : ℕ) (hn : 3 ≤ n) :
    Admissible [1,n,monomialCount n 2 - 1] := by
  apply check (by omega)
  have hp : 3 ≤ monomialCount n 2 := by
    rw [monomialCount, ← Nat.multichoose_eq]
    exact hn.trans (Lex.multi_strict 1).le_apply
  rw [Valid, Valid]
  refine ⟨by omega, ?_, trivial⟩
  rw [Lex.raise_one, Nat.multichoose_eq]
  exact Nat.sub_le _ _

private theorem finite {H : HF} (h : FiniteTemplate H) : Admissible H := by
  simp only [FiniteTemplate, finiteTests, List.any_cons, List.any_nil, Bool.or_eq_true,
    Bool.false_eq_true, or_false, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12,
    Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h | ⟨⟨hn, _⟩, h⟩ | ⟨hn, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | h | ⟨_, h⟩ | (h | h) | ⟨_, h⟩
  · rw [h]; rfl
  · exact f1_admissible h
  · rw [h]
    exact check (by omega) (lastBlock (by decide) _ _ _ (by omega))
  · rw [h]
    exact almost_full _ hn
  · rw [h]
    exact check (by decide) (twos _ _ 0 2 le_rfl)
  · rw [h]
    exact binary 1 0 _
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    apply check (by decide)
    rw [Valid, Valid]
    exact ⟨by decide, by decide, by decide, by decide, lastBlock (by decide) _ _ _ (by decide)⟩
  · rw [h]
    exact binary 1 1 _
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    apply check (by decide)
    rw [Valid]
    exact ⟨by decide, by decide, lastBlock (by decide) _ _ _ le_rfl⟩
  · rw [h]
    exact check (by decide) (twos 1 _ 0 3 (by decide))
  · rw [h]
    exact check (by decide) (lastBlock (by decide) _ _ _ (by decide))
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    apply check (by decide)
    rw [Valid]
    exact ⟨by decide, by decide, lastBlock (by decide) _ _ _ (by decide)⟩

private theorem one {H : HF} (h : OneTemplate H) : Admissible H := by
  simp only [OneTemplate, oneTests, List.any_cons, List.any_nil, Bool.or_eq_true,
    Bool.false_eq_true, or_false, rowA, rowB, rowC, rowD, rowE, rowF, rowG,
    Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil] at h
  rcases h with ⟨⟨⟨hk, _⟩, _⟩, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ((h | ⟨_, h⟩) | ⟨_, h⟩) |
    ⟨⟨_, h⟩, _⟩ | ⟨_, h⟩ | (h | h | h | h | h | h | h)
  · rw [h]
    obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero (show H.tail.count 2 ≠ 0 by omega)
    rw [he, block, List.replicate_succ]
    exact check (by decide) (twos k _ 0 2 le_rfl)
  · rw [h]
    exact binary 1 _ _
  · rw [h]
    exact binary _ _ _
  · rw [h]; rfl
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    apply check (by decide)
    rw [Valid, Valid, Valid]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      lastBlock (by decide) _ _ _ (by decide)⟩
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    apply check (by decide)
    rw [Valid, Valid]
    exact ⟨by decide, by decide, by decide, by decide, lastBlock (by decide) _ _ _ le_rfl⟩
  · rw [h]
    exact check (by decide) (twos _ _ 0 3 (by decide))
  · rw [h]
    exact check (by decide) (twos _ _ 0 4 (by decide))
  · rw [h]
    simp only [List.cons_append, List.nil_append]
    apply check (by decide)
    rw [Valid]
    exact ⟨by decide, by decide, lastBlock (by decide) _ _ _ (by decide)⟩
  all_goals rw [h]; rfl

end TemplateAdmissible

theorem admissible_templates {H : HF} (h : FiniteTemplate H ∨ OneTemplate H) : Admissible H :=
  h.elim TemplateAdmissible.finite TemplateAdmissible.one

end HilbertModality
