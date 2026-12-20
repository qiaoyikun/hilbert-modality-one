import HilbertModality.Full
import HilbertModality.ShadowBound

/-!
# Boundary cases of the classification

The first two finite families remove all functions of embedding dimension
at most one, socle degree at most one, or second entry after the unit at
most one. In socle degree two the full family and the one-relation family
also bound the number of quadratic relations from below.
-/

namespace HilbertModality

variable {H : HF}

private theorem stretched_tail {n : ℕ} {L : HF}
    (ha : Admissible (1 :: n :: L)) (hc : coeff (1 :: n :: L) 2 = 1) :
    L = block 1 L.length := by
  have hu (i : ℕ) : coeff (1 :: n :: L) (i + 2) ≤ 1 := by
    induction i with
    | zero => exact hc.le
    | succ i ih =>
      apply (ha.growth (i + 1)).trans
      rw [macaulay, if_pos (ih.trans (Nat.succ_pos _))]
      exact ih
  apply List.eq_replicate_of_mem
  intro a ha'
  have hp : 0 < a := of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp ha.wellFormed).2 _ (List.mem_cons_of_mem n ha'))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
  apply Nat.le_antisymm _ hp
  simpa [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hu i

private theorem f1_two {n : ℕ} (hn : 1 ≤ n) : f1 [1,n] = true := by
  simp [f1, lastDegree, embDim, coeff, List.range_succ, monomialCount, hn]

theorem Admissible.boundary (ha : Admissible H) (h0 : H ≠ [1])
    (h1 : f1 H = false) (h2 : f2 H = false) :
    2 ≤ embDim H ∧ 2 ≤ lastDegree H ∧ 2 ≤ coeff H 2 := by
  have hw := ha.wellFormed
  match H with
  | [] => simp [HilbertModality.wellFormed] at hw
  | [a] =>
    have he : a = 1 := by simpa [HilbertModality.wellFormed] using hw
    exact (h0 (by rw [he])).elim
  | [a,n] =>
    have he : a = 1 ∧ 0 < n := by simpa [HilbertModality.wellFormed] using hw
    rw [he.1, f1_two he.2] at h1
    contradiction
  | a :: n :: m :: L =>
    have h : a = 1 ∧ 0 < n ∧ 0 < m ∧ (L.all fun x ↦ 0 < x) = true := by
      simpa [HilbertModality.wellFormed] using hw
    obtain ⟨rfl, hn, hm, _⟩ := h
    have hn' : 2 ≤ n := by
      by_contra! he
      have ho : embDim (1 :: n :: m :: L) = 1 := show n = 1 by omega
      rw [ha.f1_of_embDim_one ho] at h1
      contradiction
    refine ⟨hn', by simp [lastDegree], ?_⟩
    change 2 ≤ m
    by_contra! he
    have ht := stretched_tail ha (show m = 1 by omega)
    apply Bool.eq_false_iff.mp h2
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hn', decide_eq_true (Nat.succ_pos _)⟩,
        beq_iff_eq.mpr (congrArg (fun l ↦ 1 :: n :: l) ht)⟩

private theorem quadratic_shape (ha : Admissible H) (he : lastDegree H = 2) :
    ∃ n m, H = [1,n,m] := by
  have hw := ha.wellFormed
  match H with
  | [] | [_] | [_,_] => simp [lastDegree] at he
  | [a,n,m] =>
    have h : a = 1 := by
      simpa using (Bool.and_eq_true_iff.mp hw).1
    exact ⟨n, m, by rw [h]⟩
  | _ :: _ :: _ :: _ :: _ =>
    simp only [lastDegree, List.length_cons] at he
    omega

theorem Admissible.quadratic_boundary (ha : Admissible H) (h1 : f1 H = false)
    (h3 : f3 H = false) (he : lastDegree H = 2) (hn : 3 ≤ embDim H) :
    coeff H 2 + 2 ≤ monomialCount (embDim H) 2 := by
  obtain ⟨n, m, rfl⟩ := quadratic_shape ha he
  change 3 ≤ n at hn
  change m + 2 ≤ monomialCount n 2
  have hu : m ≤ monomialCount n 2 := by
    rw [monomialCount, ← Nat.multichoose_eq, ← ShadowBound.one]
    exact ha.growth 0
  have hx : m ≠ monomialCount n 2 := by
    intro hx
    apply Bool.eq_false_iff.mp h1
    rw [hx]
    have hn' : 1 ≤ n := by omega
    simp [f1, lastDegree, embDim, coeff, List.range_succ, monomialCount, hn']
  have hy : m ≠ monomialCount n 2 - 1 := by
    intro hy
    apply Bool.eq_false_iff.mp h3
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hn, beq_iff_eq.mpr (congrArg (fun b ↦ [1,n,b]) hy)⟩
  omega

theorem Admissible.off_finite_boundary (ha : Admissible H) (hf : ¬ FiniteTemplate H) :
    2 ≤ embDim H ∧ 2 ≤ lastDegree H ∧ 2 ≤ coeff H 2 ∧
      (lastDegree H = 2 → 3 ≤ embDim H ∧
        coeff H 2 + 2 ≤ monomialCount (embDim H) 2) := by
  have h := hf
  simp only [FiniteTemplate, finiteTests, List.any_cons, Bool.or_eq_true, beq_iff_eq,
    not_or, Bool.not_eq_true] at h
  obtain ⟨h0, h1, h2, h3, _⟩ := h
  obtain ⟨hn, he, hm⟩ := ha.boundary h0 h1 h2
  refine ⟨hn, he, hm, fun he' ↦ ?_⟩
  have hn' : 3 ≤ embDim H := by
    by_contra! hx
    obtain ⟨n, m, rfl⟩ := quadratic_shape ha he'
    change 2 ≤ n at hn
    change n < 3 at hx
    change 2 ≤ m at hm
    obtain rfl : n = 2 := by omega
    have hu : m ≤ 3 := ha.growth 0
    rcases show m = 2 ∨ m = 3 by omega with rfl | rfl <;>
      exact hf (by unfold FiniteTemplate; decide)
  exact ⟨hn', ha.quadratic_boundary h1 h3 he' hn'⟩

end HilbertModality
