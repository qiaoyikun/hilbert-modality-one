import HilbertModality.BinaryQuotient

/-! A quartic presentation with six additional monomials involving y. -/
noncomputable section
namespace HilbertModality.Binary.Quartic
open Module MvPolynomial

def ideal (e : ℕ) (a b c : ℂ) : Ideal (Poly 2) :=
  let X : Poly 2 := MvPolynomial.X 0
  let Y : Poly 2 := MvPolynomial.X 1
  Ideal.span {X^(e+1), X^3*Y, X^2*Y^2 - a • X^e, X*Y^3 - b • X^e, Y^4 - c • X^e}

abbrev Alg (e : ℕ) (a b c : ℂ) := Poly 2 ⧸ ideal e a b c

set_option maxHeartbeats 650000 in
theorem dimension (e : ℕ) (a b c : ℂ) :
    FiniteDimensional ℂ (Alg e a b c) ∧ finrank ℂ (Alg e a b c) ≤ e+1+6 := by
  let Q := Ideal.Quotient.mkₐ ℂ (ideal e a b c)
  let x := Q (MvPolynomial.X 0)
  let y := Q (MvPolynomial.X 1)
  have hz : x^(e+1) = 0 := by
    unfold x
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have hm : x^3*y = 0 := by
    unfold x y
    rw [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have ha : x^2*y^2 = a • x^e := by
    unfold x y
    rw [← map_pow,← map_pow,← map_mul,← map_pow,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hb : x*y^3 = b • x^e := by
    unfold x y
    rw [← map_pow,← map_mul,← map_pow,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hc : y^4 = c • x^e := by
    unfold x y
    rw [← map_pow,← map_pow,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  let v : Fin (e+1) ⊕ Fin 6 → Alg e a b c :=
    Sum.elim (fun i ↦ x^i.val) ![y,x*y,y^2,x^2*y,x*y^2,y^3]
  let S := Submodule.span ℂ (Set.range v)
  have purePower (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hz]
    exact S.zero_mem
  have hy : y ∈ S := Submodule.subset_span ⟨.inr 0,rfl⟩
  have hxy : x*y ∈ S := Submodule.subset_span ⟨.inr 1,rfl⟩
  have hyy : y^2 ∈ S := Submodule.subset_span ⟨.inr 2,rfl⟩
  have h1 : x^2*y ∈ S := Submodule.subset_span ⟨.inr 3,rfl⟩
  have h2 : x*y^2 ∈ S := Submodule.subset_span ⟨.inr 4,rfl⟩
  have h3 : y^3 ∈ S := Submodule.subset_span ⟨.inr 5,rfl⟩
  have mixed (i : ℕ) : x^i*y ∈ S := by
    rcases i with _|(_|(_|i))
    · simpa using hy
    · simpa using hxy
    · exact h1
    · rw [pow_add x i 3,mul_assoc,hm,mul_zero]
      exact S.zero_mem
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
      rw [mul_right_comm,← pow_two];exact h1
    · change x*y*y ∈ S
      rw [mul_assoc,← pow_two];exact h2
    · change y^2*x ∈ S
      rw [mul_comm];exact h2
    · change y^2*y ∈ S
      rw [← pow_succ];exact h3
    · change x^2*y*x ∈ S
      rw [mul_right_comm,← pow_succ,hm];exact S.zero_mem
    · change x^2*y*y ∈ S
      rw [mul_assoc,← pow_two,ha];exact S.smul_mem _ (purePower _)
    · change x*y^2*x ∈ S
      rw [mul_right_comm,← pow_two,ha];exact S.smul_mem _ (purePower _)
    · change x*y^2*y ∈ S
      rw [mul_assoc,← pow_succ,hb];exact S.smul_mem _ (purePower _)
    · change y^3*x ∈ S
      rw [mul_comm,hb];exact S.smul_mem _ (purePower _)
    · change y^3*y ∈ S
      rw [← pow_succ,hc];exact S.smul_mem _ (purePower _)

variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c : ℂ}

theorem presentation (h : Gen A x y) (hn : IsNilpotent (maximal A))
    (hd : x^(e+1) = 0) (hm : x^3*y = 0) (h1 : x^2*y^2 = algebraMap ℂ A.carrier a*x^e)
    (h2 : x*y^3 = algebraMap ℂ A.carrier b*x^e) (h3 : y^4 = algebraMap ℂ A.carrier c*x^e)
    (hr : finrank ℂ A.carrier = e+1+6) : Nonempty (Alg e a b c ≃ₐ[ℂ] A.carrier) := by
  apply h.quotient_equiv hn (dimension e a b c) hr
  simp [ideal, Ideal.span_le, Set.insert_subset_iff, hd,hm,h1,h2,h3,Algebra.smul_def]

end HilbertModality.Binary.Quartic
