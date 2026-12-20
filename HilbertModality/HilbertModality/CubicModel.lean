import HilbertModality.BinaryQuotient

/-! A cubic presentation spanned by 1,x,...,x^e,y,xy,y². -/
noncomputable section
namespace HilbertModality.Binary.Cubic
open Module MvPolynomial

def ideal (e : ℕ) (a b c : ℂ) : Ideal (Poly 2) :=
  let X : Poly 2 := MvPolynomial.X 0
  let Y : Poly 2 := MvPolynomial.X 1
  Ideal.span {X^(e+1), X^2*Y - a • X^e, X*Y^2 - b • X^e, Y^3 - c • X^e}

abbrev Alg (e : ℕ) (a b c : ℂ) := Poly 2 ⧸ ideal e a b c

set_option maxHeartbeats 500000 in
theorem dimension (e : ℕ) (a b c : ℂ) :
    FiniteDimensional ℂ (Alg e a b c) ∧ finrank ℂ (Alg e a b c) ≤ e+1+3 := by
  let Q := Ideal.Quotient.mkₐ ℂ (ideal e a b c)
  let x := Q (MvPolynomial.X 0)
  let y := Q (MvPolynomial.X 1)
  have hz : x^(e+1) = 0 := by
    unfold x
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have ha : x^2*y = a • x^e := by
    unfold x y
    rw [← map_pow,← map_mul,← map_pow,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hb : x*y^2 = b • x^e := by
    unfold x y
    rw [← map_pow,← map_mul,← map_pow,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hc : y^3 = c • x^e := by
    unfold x y
    rw [← map_pow,← map_pow,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  let v : Fin (e+1) ⊕ Fin 3 → Alg e a b c :=
    Sum.elim (fun i ↦ x^i.val) ![y,x*y,y^2]
  let S := Submodule.span ℂ (Set.range v)
  have purePower (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hz]
    exact S.zero_mem
  have hy : y ∈ S := Submodule.subset_span ⟨.inr 0,rfl⟩
  have hxy : x*y ∈ S := Submodule.subset_span ⟨.inr 1,rfl⟩
  have hyy : y^2 ∈ S := Submodule.subset_span ⟨.inr 2,rfl⟩
  have mixed (i : ℕ) : x^i*y ∈ S := by
    rcases i with _|(_|i)
    · simpa using hy
    · simpa using hxy
    · rw [pow_add x i 2,mul_assoc,ha,mul_smul_comm,← pow_add]
      exact S.smul_mem _ (purePower _)
  apply dimension_of_words v (by simpa using purePower 0)
  intro l i
  rcases l with l | l
  · fin_cases i
    · change x^l.val*x ∈ S
      rw [← pow_succ]
      exact purePower _
    · exact mixed l.val
  · fin_cases l <;> fin_cases i
    · change y*x ∈ S
      rwa [mul_comm]
    · change y*y ∈ S
      rwa [← pow_two]
    · change x*y*x ∈ S
      rw [mul_right_comm,← pow_two,ha]
      exact S.smul_mem _ (purePower _)
    · change x*y*y ∈ S
      rw [mul_assoc,← pow_two,hb]
      exact S.smul_mem _ (purePower _)
    · change y^2*x ∈ S
      rw [mul_comm,hb]
      exact S.smul_mem _ (purePower _)
    · change y^2*y ∈ S
      rw [← pow_succ,hc]
      exact S.smul_mem _ (purePower _)

variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c : ℂ}

theorem presentation (h : Gen A x y) (hn : IsNilpotent (maximal A))
    (hd : x^(e+1) = 0) (h1 : x^2*y = a • x^e) (h2 : x*y^2 = b • x^e) (h3 : y^3 = c • x^e)
    (hr : finrank ℂ A.carrier = e+1+3) : Nonempty (Alg e a b c ≃ₐ[ℂ] A.carrier) := by
  apply h.quotient_equiv hn (dimension e a b c) hr
  simp [ideal, Ideal.span_le, Set.insert_subset_iff, hd,h1,h2,h3]

end HilbertModality.Binary.Cubic
