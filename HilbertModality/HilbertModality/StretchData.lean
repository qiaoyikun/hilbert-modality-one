import HilbertModality.ShadowBound

/-! Degree counts and radical ranks of a stretched Hilbert function. -/

namespace HilbertModality

private theorem stretch_coeff {n s i : ℕ} (hi : i < s) :
    coeff ([1,n] ++ block 1 s) (i + 2) = 1 := by
  simp [coeff, block, List.getD_eq_getElem?_getD, List.getElem?_replicate, hi]

theorem stretched_admissible {n s : ℕ} (hn : 1 ≤ n) (_hs : 1 ≤ s) :
    Admissible ([1,n] ++ block 1 s) := by
  unfold Admissible admissibleTest
  refine Bool.and_eq_true_iff.mpr ⟨by simpa [wellFormed, block] using hn, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  have hi' : i < s := by simpa [lastDegree, block] using hi
  rw [decide_eq_true_eq, stretch_coeff hi']
  cases i with
  | zero =>
    change 1 ≤ macaulay 1 n
    rw [ShadowBound.one]
    exact hn.trans (Lex.multi_strict 1).le_apply
  | succ i =>
    rw [stretch_coeff (Nat.lt_of_succ_lt hi'), macaulay, if_pos (by omega)]

private theorem stretch_drop (n s t : ℕ) :
    (([1,n] ++ block 1 s).drop (t + 1)).sum = if t = 0 then n + s else s + 1 - t := by
  cases t with
  | zero => simp [block]
  | succ i => simp [block, List.drop_replicate]

/-- Reindex the law locus by its explicit radical dimension and expose all the
powers required for the stretched normal form. -/
theorem stretched_X {n s : ℕ} (_hn : 1 ≤ n) (_hs : 1 ≤ s)
    (P : ∀ d, Set (Law d) → Prop)
    (hp : ∀ S : Set (Law (n+s)), (∀ β ∈ S,
      (∀ u v, β u v = β v u) ∧
      (∀ u v w, β (β u v) w = β u (β v w)) ∧
      powerFromOne β (s+1) = ⊥ ∧
      (∀ t ≤ s+1, Module.finrank ℂ (powerFromOne β t) = if t = 0 then n+s else s+1-t)) →
      P (n+s) S) : P _ (X ([1,n] ++ block 1 s)) := by
  have aux (d : ℕ) (he : d = n+s) (S : Set (Law d)) (hS : ∀ β ∈ S,
      (∀ u v, β u v = β v u) ∧
      (∀ u v w, β (β u v) w = β u (β v w)) ∧
      powerFromOne β (s+1) = ⊥ ∧
      (∀ t ≤ s+1, Module.finrank ℂ (powerFromOne β t) = if t = 0 then n+s else s+1-t)) :
      P d S := by
    subst d
    exact hp S hS
  have hd : radicalDim ([1,n] ++ block 1 s) = n + s := by simp [radicalDim, block]
  have he : lastDegree ([1,n] ++ block 1 s) = s + 1 := by simp [lastDegree, block]
  apply aux _ hd
  intro β hβ
  obtain ⟨_, hc, ha, hz, hr⟩ := hβ
  rw [he] at hz hr
  exact ⟨hc, ha, hz, fun t ht ↦ (hr t ht).trans (stretch_drop n s t)⟩

end HilbertModality
