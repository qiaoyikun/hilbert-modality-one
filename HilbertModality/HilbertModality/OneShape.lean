import HilbertModality.HigherClassification
import HilbertModality.FiniteShape

/-! The modality-one list and the full threshold in terms of indexed families. -/
namespace HilbertModality
/-- The integer ranges of row B with k the last degree of its block of twos. -/
def InRowB (k s : ℕ) : Prop :=
  (k = 3 ∧ (s = 0 ∨ s = 1 ∨ s = 3)) ∨
  (k = 4 ∧ s ≠ 2) ∨
  (k = 5 ∧ (s = 0 ∨ 5 ≤ s)) ∨
  (6 ≤ k ∧ ((s ≤ 2 ∧ (k,s) ≠ (7,2)) ∨ s = 2*k-7 ∨ 2*k-5 ≤ s))

/-- The admissible triples of block lengths in row C. -/
def InRowC (m b s : ℕ) : Prop :=
  (5 ≤ m ∧ b = 0 ∧ s = 0) ∨
  ((m = 2 ∨ m = 3) ∧ b = 0 ∧ 2 ≤ s ∧ (m,s) ≠ (3,3)) ∨
  (m = 2 ∧ b = 1 ∧ 2 ≤ s) ∨
  (m = 2 ∧ 2 ≤ b ∧ b ≠ 3 ∧ s = 0)

/-- The modality-one list with free indices. No index is extracted from the input. -/
inductive OneShape : HF → Prop where
  | a (k s : ℕ) (hk : 3 ≤ k) (hs : 2 ≤ s) (h : s+3 ≤ 2*k) :
      OneShape ([1] ++ block 2 k ++ block 1 s)
  | b (k s : ℕ) (h : InRowB k s) :
      OneShape ([1,2,3] ++ block 2 (k-2) ++ block 1 s)
  | c (m b s : ℕ) (h : InRowC m b s) :
      OneShape ([1,2] ++ block 3 m ++ block 2 b ++ block 1 s)
  | d₁ : OneShape [1,2,3,4,1]
  | d₂ (s : ℕ) (hs : 2 ≤ s) : OneShape ([1,2,3,4,5] ++ block 1 s)
  | d₃ (u : ℕ) (hu : 1 ≤ u) (hv : u ≤ 4) : OneShape ([1,2,3,4] ++ block 4 u)
  | e (k s : ℕ) (hk : 3 ≤ k)
      (h : (s = 0 ∧ k % 3 = 2) ∨ (0 < s ∧ (k,s) ≠ (3,1) ∧ (k,s) ≠ (4,2) ∧
        (s < 3 ∨ 2*k < s+7))) :
      OneShape ([1,3] ++ block 2 (k-1) ++ block 1 s)
  | f (t s : ℕ) (ht : 1 ≤ t) (h : t = 1 ∨ s = 0) :
      OneShape ([1,4] ++ block 2 t ++ block 1 s)
  | g (s : ℕ) : OneShape ([1,3,3] ++ block 1 s)
  | g₁ : OneShape [1,3,4,5]
  | g₂ : OneShape [1,3,5,7,9]
  | g₃ : OneShape [1,3,6,1]
  | g₄ : OneShape [1,3,6,9]
  | g₅ : OneShape [1,4,8]
  | g₆ : OneShape [1,4,9,16]

theorem bRange_iff_indices {k s : ℕ} : bRange k s = true ↔ InRowB k s := by
  simp only [bRange,InRowB,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,beq_iff_eq,decide_eq_true_eq,ne_eq,Prod.mk.injEq]
  omega

theorem cRange_iff_indices {m b s : ℕ} : cRange m b s = true ↔ InRowC m b s := by
  simp only [cRange,InRowC,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,ne_eq,Prod.mk.injEq]
  omega

theorem rowE_iff_indices {k s : ℕ} (hk : 3 ≤ k) :
    rowE (narrow k s) = true ↔
      (s = 0 ∧ k % 3 = 2) ∨ (0 < s ∧ (k,s) ≠ (3,1) ∧ (k,s) ≠ (4,2) ∧
        (s < 3 ∨ 2*k < s+7)) := by
  rw [rowE_narrow hk,Bool.eq_false_iff]
  simp only [ne_eq,Prod.mk.injEq,exactTwoRange_iff]
  omega

theorem OneTemplate.shape {H : HF} (h : OneTemplate H) : OneShape H := by
  rcases one_rows_split.mp h with ha|h
  · simp only [rowA,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ha
    obtain ⟨⟨⟨hk,hs⟩,hr⟩,hh⟩ := ha
    rw [hh]
    exact .a _ _ hk hs hr
  rcases h with hb|hc|hd|he|hf|hg
  · simp only [rowB,Bool.and_eq_true,beq_iff_eq,bRange_iff_indices] at hb
    rw [hb.2]
    simpa only [Nat.add_sub_cancel] using OneShape.b _ _ hb.1
  · simp only [rowC,Bool.and_eq_true,beq_iff_eq,cRange_iff_indices] at hc
    rw [hc.2]
    exact .c _ _ _ hc.1
  · simp only [rowD,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
    rcases hd with (hd|⟨hs,hd⟩)|⟨⟨hu,hv⟩,hd⟩
    · rw [hd];exact .d₁
    · rw [hd];exact .d₂ _ hs
    rw [hd];exact .d₃ _ hu hv
  · have hh := he
    simp only [rowE,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
    obtain ⟨k,s,hk,hH⟩ : ∃ k s, 3 ≤ k ∧ H = narrow k s := ⟨_,_,hh.1⟩
    rw [hH] at he ⊢
    exact .e _ _ hk ((rowE_iff_indices hk).mp he)
  · simp only [rowF,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
    rw [hf.2]
    exact .f _ _ hf.1.1 hf.1.2
  simp only [rowG,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false] at hg
  rcases hg with hg|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [hg];exact .g _
  · exact .g₁
  · exact .g₂
  · exact .g₃
  · exact .g₄
  · exact .g₅
  exact .g₆

theorem oneTemplate_of_shape {H : HF} (h : OneShape H) : OneTemplate H := by
  have test {L : HF} (f : HF → Bool) (hf : f ∈ oneTests) (hL : f L = true) :
      OneTemplate L := List.any_eq_true.mpr ⟨f,hf,hL⟩
  cases h with
  | a k s hk hs h =>
    apply test rowA (by simp [oneTests])
    simp [rowA,block,List.count_replicate,hk,hs,h]
  | b k s h =>
    have hk : 2 ≤ k := by unfold InRowB at h;omega
    apply test rowB (by simp [oneTests])
    simp [rowB,block,List.count_replicate,Nat.sub_add_cancel hk,bRange_iff_indices.mpr h]
  | c m b s h =>
    apply test rowC (by simp [oneTests])
    simp [rowC,block,List.count_replicate,cRange_iff_indices.mpr h]
  | d₂ s hs =>
    apply test rowD (by simp [oneTests])
    simp [rowD,block,hs]
  | d₃ u hu hv =>
    apply test rowD (by simp [oneTests])
    simp [rowD,block,hu,hv]
  | e k s hk h => exact (oneTemplate_narrow hk).mpr ((rowE_iff_indices hk).mpr h)
  | f t s ht h =>
    apply test rowF (by simp [oneTests])
    simp [rowF,block,List.count_replicate,ht,h]
  | g s =>
    apply test rowG (by simp [oneTests])
    simp [rowG,block]
  | _ => rfl

theorem oneTemplate_iff_shape (H : HF) : OneTemplate H ↔ OneShape H :=
  ⟨OneTemplate.shape,oneTemplate_of_shape⟩

theorem modality_one_iff_shape {H : HF} (ha : Admissible H) :
    ModalityExactly H 1 ↔ OneShape H :=
  (oneClassification H ha).trans (oneTemplate_iff_shape H)

theorem modality_at_most_one_iff_shape {H : HF} (ha : Admissible H) :
    ModalityAtMost H 1 ↔ FiniteShape H ∨ OneShape H := by
  rw [thresholdClassification H ha,finiteTemplate_iff_shape,oneTemplate_iff_shape]

theorem modality_at_least_two_iff_shape {H : HF} (ha : Admissible H) :
    ModalityAtLeast H 2 ↔ ¬FiniteShape H ∧ ¬OneShape H := by
  rw [← not_or,← modality_at_most_one_iff_shape ha,ModalityAtMost,not_not]
end HilbertModality
