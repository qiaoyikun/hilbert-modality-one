import HilbertModality.LowSecond
import HilbertModality.SingleExtra

/-!
The exact remaining obligation for the finite classification.
All numerical restrictions in the antecedent are independent of modality.
-/
namespace HilbertModality
open TopLayer LargeEmbedding

def FirstNonfiniteTemplate (n : ℕ) (L : HF) (q : ℕ) : Prop :=
  ∀ a < n, Admissible (seq a L q) → FiniteTemplate (seq a L q)

def PossibleStart (n : ℕ) (L : HF) (q : ℕ) : Prop :=
  n ≤ 3 ∨ monomialCount (n-1) 2 < coeff (seq n L q) 2 ∨
    (n = 4 ∧ (f11 (seq 3 L q) = true ∨ f12 (seq 3 L q) = true))

def FiniteFrontier : Prop :=
  ∀ n L q, Admissible (seq n L q) → ¬FiniteTemplate (seq n L q) →
    1 ≤ L.length → 3 ≤ coeff (seq n L q) 2 → FirstNonfiniteTemplate n L q →
    PossibleStart n L q →
    ¬KnownLowerRange (seq n L q) → LayerGap n L q 1 → ModalityAtLeast (seq n L q) 1

theorem KnownLowerRange.one {H : HF} (hr : KnownLowerRange H) (ha : Admissible H)
    (he : 3 ≤ lastDegree H) (hf : ¬FiniteTemplate H) : ModalityAtLeast H 1 := by
  rcases hr with hp | ⟨b,w,t,rfl,hw⟩
  · exact (full_penultimate_lower ha he hp hf).1
  apply modalityAtLeast_mono (by decide : 1 ≤ 2)
  rcases hw with ⟨hw,ht⟩ | ⟨a,h₄,ht⟩
  · exact cubic_proper_lower ha hw ht
  rcases cubic_triangular ha ht h₄ with ⟨_,_,_,h⟩ | ⟨_,_,h⟩
  · exact (hf h).elim
  · exact h

theorem ternary_full_extension {L : HF} {q : ℕ} (he : 1 ≤ L.length)
    (hf : f1 (seq 3 L q) = true) : ModalityAtLeast (seq 4 L q) 1 := by
  have h (i) (hi : i < lastDegree (seq 3 L q)) :
      coeff (seq 3 L q) (i+1) = monomialCount 3 (i+1) :=
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 i (List.mem_range.mpr hi))
  refine single_extra_lower (f1_admissible hf) he ?_ ?_
  · rw [h 1 (by rw [degree];omega)]
    exact fun _ ha ↦ strict_two ha
  · have ht := h (L.length+1) (by rw [degree];omega)
    rw [last_coeff] at ht
    rw [ht,monomialCount,← Nat.multichoose_eq]
    have hlow (d : ℕ) (hd : 3 ≤ d) : 1 + 3*3 ≤ Nat.multichoose 3 d := by
      induction d, hd using Nat.le_induction with
      | base => rw [Nat.multichoose_eq];decide
      | succ d _ ih =>
        rw [Nat.multichoose_succ_succ 2 d]
        exact ih.trans (Nat.le_add_left _ _)
    exact hlow _ (by omega)

private theorem ternary_finite_rows {L : HF}
    (he : 3 ≤ lastDegree (1 :: 3 :: L)) (hm : 3 ≤ coeff (1 :: 3 :: L) 2)
    (hf : FiniteTemplate (1 :: 3 :: L)) :
    f1 (1 :: 3 :: L) = true ∨ f11 (1 :: 3 :: L) = true ∨ f12 (1 :: 3 :: L) = true := by
  match L with
  | [] | [_] => simp [lastDegree] at he
  | m :: t :: R =>
    change 3 ≤ m at hm
    have hm' : m ≠ 1 := by omega
    have hm'' : m ≠ 2 := by omega
    have h10 : f10 (1 :: 3 :: m :: t :: R) = false := by
      simp [f10,block,List.replicate_succ,hm'']
    simpa [FiniteTemplate,finiteTests,f2,f3,f4,f5,f6,f7,f8,f9,h10,
      hm',hm'',block,List.replicate_succ] using hf

private theorem higher_full {n : ℕ} {L : HF} (hn : 4 ≤ n)
    (he : 3 ≤ lastDegree (1 :: n :: L)) (hm : 3 ≤ coeff (1 :: n :: L) 2)
    (hf : FiniteTemplate (1 :: n :: L)) : f1 (1 :: n :: L) = true := by
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  match L with
  | [] | [_] => simp [lastDegree] at he
  | m :: t :: R =>
    change 3 ≤ m at hm
    have hm' : m ≠ 1 := by omega
    simpa [FiniteTemplate,finiteTests,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,
      h2,h3,hm',block,List.replicate_succ] using hf

theorem FiniteFrontier.lower (h : FiniteFrontier) {n q : ℕ} {L : HF}
    (ha : Admissible (seq n L q)) (hf : ¬FiniteTemplate (seq n L q))
    (he : 1 ≤ L.length) (hm : 3 ≤ coeff (seq n L q) 2) :
    ModalityAtLeast (seq n L q) 1 := by
  refine lower_at_first FiniteTemplate ha hf ?_
  intro m ha hf ht
  by_cases hg : LayerGap m L q 1
  case neg => exact lower_of_no_gap hg
  by_cases hx : KnownLowerRange (seq m L q)
  · exact hx.one ha (by rw [degree]; omega) hf
  by_cases hb : PossibleStart m L q
  · exact h m L q ha hf he hm ht hb hx hg
  have hx' := hb
  unfold PossibleStart at hb
  push_neg at hb
  cases m with
  | zero => omega
  | succ b =>
    have hn : Admissible (seq b L q) :=
      change_first (L := L ++ [q]) (n := b+1) ha (by omega) hb.2.1
    have hd : 3 ≤ lastDegree (seq b L q) := by rw [degree]; omega
    have hf' := ht b b.lt_succ_self hn
    by_cases hn3 : b = 3
    · subst b
      rcases ternary_finite_rows (L := L ++ [q]) hd hm hf' with hh|hh
      · exact ternary_full_extension he hh
      exact (hx' (.inr (.inr ⟨rfl, hh⟩))).elim
    have hs := higher_full (n := b) (L := L ++ [q]) (by omega) hd hm hf'
    exact modalityAtLeast_mono (by decide : 1 ≤ 2) (full_extension (by omega) he hs)

theorem intrinsicFiniteClassification_iff_frontier :
    IntrinsicFiniteClassification ↔ FiniteFrontier := by
  constructor
  · intro h n L q ha hf _ _ _ _ _ _
    by_contra hn
    exact hf ((h _ ha).mp ((finitelyManyClasses_iff_not_one _).mpr hn))
  intro h H ha
  refine ⟨fun hc ↦ ?_,FiniteTemplate.finite⟩
  by_contra hf
  apply (finitelyManyClasses_iff_not_one _).mp hc
  obtain ⟨_,he,_,_⟩ := ha.off_finite_boundary hf
  rcases he.eq_or_lt with he | he
  · exact quadratic_not_finite ha he.symm hf
  by_cases hm : coeff H 2 ≤ 2
  · exact low_second_lower ha hm hf
  obtain ⟨n,L,q,rfl⟩ := shape ha.wellFormed (by omega)
  rw [degree] at he
  exact h.lower ha hf (by omega) (by omega)

theorem finiteClassification_iff_frontier : FiniteClassification ↔ FiniteFrontier :=
  finiteClassification_iff_intrinsic.trans intrinsicFiniteClassification_iff_frontier

end HilbertModality
