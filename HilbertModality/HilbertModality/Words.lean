import HilbertModality.Graded

/-! The padded words span the truncated ring, so chart coordinates recover
the image of any fixed element by a linear formula. -/

noncomputable section
namespace HilbertModality

open MvPolynomial

variable {H : HF}

private theorem padded_monomial {n : ℕ} (e : ℕ) (d : Fin n →₀ ℕ) (hd : d.degree ≤ e) :
    ∃ w : Fin e → Option (Fin n),
      (∏ i, (w i).elim (1 : Poly n) MvPolynomial.X) = monomial d 1 := by
  induction e generalizing d with
  | zero =>
    have hz := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨fun _ ↦ none, by simp [hz, monomial_zero']⟩
  | succ e ih =>
    by_cases hz : d = 0
    · exact ⟨fun _ ↦ none, by simp [hz, monomial_zero']⟩
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! h
      exact hz (Finsupp.ext h)
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
    obtain ⟨a, ha⟩ := le_iff_exists_add.mp hle
    rw [add_comm] at ha
    rw [ha, Finsupp.degree_add, Finsupp.degree_single] at hd
    obtain ⟨w, hw⟩ := ih a (Nat.le_of_succ_le_succ hd)
    refine ⟨Fin.cons (some i) w, ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Option.elim_some, hw, ha, monomial_add_single,
      pow_one, mul_comm]

theorem wordValue_span (H : HF) :
    Submodule.span ℂ (Set.range (wordValue H)) = ⊤ := by
  apply top_unique
  intro x _
  let q := Ideal.Quotient.mkₐ ℂ (cutoff H)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) x
  change q p ∈ _
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d _
  by_cases hd : d.degree ≤ lastDegree H
  · obtain ⟨w, hw⟩ := padded_monomial _ _ hd
    have he : monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.coeff d p • monomial d (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [he, map_smul, ← hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  · have hm : monomial d (MvPolynomial.coeff d p) ∈ cutoff H := by
      apply Ideal.pow_le_pow_right (Nat.lt_of_not_le hd)
      apply homogeneous_mem_variable_power
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ rfl)
    rw [show q _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hm]
    exact Submodule.zero_mem _

private theorem word_repr (H : HF) (x : Trunc H) :
    ∃ c : Word H → ℂ, ∑ w, c w • wordValue H w = x := by
  rw [← Submodule.mem_span_range_iff_exists_fun, wordValue_span]
  exact Submodule.mem_top

def wordCoeffs (H : HF) (x : Trunc H) : Word H → ℂ := (word_repr H x).choose

theorem wordCoeffs_eq (H : HF) (x : Trunc H) :
    ∑ w, wordCoeffs H x w • wordValue H w = x := (word_repr H x).choose_spec

def chartEval (H : HF) (z : ChartIndex H → ℂ) (x : Trunc H) (i : QuotIndex H) : ℂ :=
  ∑ w, wordCoeffs H x w * z (w,i)

theorem chartEval_eq {z : ChartIndex H → ℂ}
    {q : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)}
    (hz : ∀ w i, z (w,i) = q (wordValue H w) i) (x : Trunc H) (i : QuotIndex H) :
    chartEval H z x i = q x i := by
  have he := congrFun (congrArg q (wordCoeffs_eq H x)) i
  simpa only [chartEval, hz, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he

theorem chart_map_unique {z : ChartIndex H → ℂ}
    {q q' : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)}
    (hz : ∀ w i, z (w,i) = q (wordValue H w) i)
    (hz' : ∀ w i, z (w,i) = q' (wordValue H w) i) : q = q' :=
  LinearMap.ext fun x ↦ funext fun i ↦ (chartEval_eq hz x i).symm.trans (chartEval_eq hz' x i)

theorem chart_ideal_unique {z : ChartIndex H → ℂ} {J K : Ideal (Trunc H)}
    {q q' : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)}
    (hk : ∀ a, q a = 0 ↔ a ∈ J) (hz : ∀ w i, z (w,i) = q (wordValue H w) i)
    (hk' : ∀ a, q' a = 0 ↔ a ∈ K) (hz' : ∀ w i, z (w,i) = q' (wordValue H w) i) :
    J = K := by
  rw [chart_map_unique hz hz'] at hk
  exact SetLike.ext fun a ↦ (hk a).symm.trans (hk' a)

end HilbertModality
