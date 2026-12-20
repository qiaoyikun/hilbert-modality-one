import HilbertModality.Penultimate

/-! The remaining lower bounds when the penultimate layer is full. -/
namespace HilbertModality
open TopLayer LargeEmbedding

def FullPenultimate (H : HF) : Prop :=
  coeff H (lastDegree H-1) = monomialCount (embDim H) (lastDegree H-1)

private def TestTop (H : HF) : Prop :=
  Admissible H → ¬ FiniteTemplate H →
    1 ≤ lastLayerBound H ∧ (¬ OneTemplate H → 2 ≤ lastLayerBound H)

set_option maxHeartbeats 2000000 in
private theorem small_top :
    (∀ q : Fin 4, TestTop [1,2,3,q.val]) ∧
    (∀ q : Fin 5, TestTop [1,2,3,4,q.val]) ∧
    (∀ q : Fin 10, TestTop [1,3,6,q.val]) := by
  unfold TestTop Admissible FiniteTemplate OneTemplate
  decide

private theorem monomial_increasing {n : ℕ} (hn : 0 < n) :
    Monotone (monomialCount n) := by
  apply monotone_nat_of_le_succ
  intro d
  cases n with
  | zero => omega
  | succ n =>
    simp only [monomialCount,← Nat.multichoose_eq]
    rw [Nat.multichoose_succ_succ n d]
    exact Nat.le_add_left _ _

private theorem last_capacity {H : HF} (hf : FullPenultimate H)
    (he : 3 ≤ lastDegree H) : capacity H = monomialCount (embDim H) (lastDegree H) := by
  unfold capacity
  rw [hf,monomialCount,← Nat.multichoose_eq,show lastDegree H - 1 = lastDegree H - 2 + 1 by omega,
    Lex.raise_full,show lastDegree H - 2 + 2 = lastDegree H by omega,Nat.multichoose_eq]
  rfl

theorem full_penultimate_lower {H : HF} (ha : Admissible H) (he : 3 ≤ lastDegree H)
    (hf : FullPenultimate H) (hnf : ¬FiniteTemplate H) :
    ModalityAtLeast H 1 ∧ (¬OneTemplate H → ModalityAtLeast H 2) := by
  have hn := (ha.off_finite_boundary hnf).1
  have hc := last_capacity hf he
  have hq : coeff H (lastDegree H) < capacity H := by
    have h := ha.degree_bound (lastDegree H-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ lastDegree H),Nat.multichoose_eq] at h
    rw [hc]
    refine lt_of_le_of_ne h ?_
    intro hh
    exact hnf (FirstFiniteRows.template (.inr (.inl (ha.full_of_last (by omega) (by omega) hh))))
  by_cases hm : embDim H * embDim H + 2 ≤ capacity H
  · have h₂ := lower_of_large_capacity ha (by omega) hm hq
    exact ⟨modalityAtLeast_mono (by decide : 1 ≤ 2) h₂,fun _ ↦ h₂⟩
  suffices ht : TestTop H from
    ⟨lastLayer_lower ha (ht ha hnf).1,fun h ↦ lastLayer_lower ha ((ht ha hnf).2 h)⟩
  obtain ⟨n,L,q,rfl⟩ := shape ha.wellFormed (by omega)
  rw [degree] at he hc hq
  rw [last_coeff,hc] at hq
  rw [hc] at hm
  change 2 ≤ n at hn
  change ¬ n*n+2 ≤ monomialCount n (L.length+1+1) at hm
  change q < monomialCount n (L.length+1+1) at hq
  unfold FullPenultimate at hf
  rw [degree,Nat.add_sub_cancel] at hf
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h
  · have hl : L.length + 1 + 1 < 5 := by
      by_contra! hl
      exact hm (le_trans (show 2*2+2 ≤ monomialCount 2 5 by decide)
        (monomial_increasing (by decide) hl))
    match L with
    | [] => simp at he
    | [w] =>
      change w = 3 at hf
      subst w
      exact small_top.1 ⟨q,hq⟩
    | [w,t] =>
      change t = 4 at hf
      subst t
      have hw : w = 3 := by
        have hh := ha.full_below (by exact Nat.zero_lt_succ 1) (d := 2)
          (by rw [Nat.multichoose_eq];rfl) 1 (by decide)
        rw [Nat.multichoose_eq] at hh
        exact hh
      subst w
      exact small_top.2.1 ⟨q,hq⟩
    | _ :: _ :: _ :: _ => simp at hl; omega
  · have hl : L.length + 1 + 1 < 4 := by
      by_contra! hl
      exact hm (le_trans (show 3*3+2 ≤ monomialCount 3 4 by decide)
        (monomial_increasing (by decide) hl))
    match L with
    | [] => simp at he
    | [w] =>
      change w = 6 at hf
      subst w
      exact small_top.2.2 ⟨q,hq⟩
    | _ :: _ :: _ => simp at hl; omega
  · exact (hm (le_trans (by omega) (large_last h he))).elim

end HilbertModality
