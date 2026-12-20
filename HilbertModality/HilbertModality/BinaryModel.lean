import HilbertModality.BinaryQuotient

/-! Two chains of monomials bound the dimension of the normal presentation. -/
noncomputable section
namespace HilbertModality.Binary
open Module MvPolynomial

def ideal (d t k m r : ℕ) : Ideal (Poly 2) :=
  Ideal.span {MvPolynomial.X 0 ^ d, MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 + MvPolynomial.X 0 ^ k),
    MvPolynomial.X 0 ^ t * MvPolynomial.X 1 - MvPolynomial.X 0 ^ m}

abbrev Model (d t k m r : ℕ) := Poly 2 ⧸ ideal d t k m r

theorem dimension (d t k m r : ℕ) :
    FiniteDimensional ℂ (Model d t k m r) ∧ finrank ℂ (Model d t k m r) ≤ d+t := by
  let Q := Ideal.Quotient.mkₐ ℂ (ideal d t k m r)
  let x := Q (MvPolynomial.X 0)
  let y := Q (MvPolynomial.X 1)
  have hz : x^d = 0 := by
    unfold x
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy : y^2 = x^r*y + x^k := by
    unfold x y
    rw [← map_pow,← map_pow,← map_mul,← map_pow,← map_add]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
  have hmix : x^t*y = x^m := by
    unfold x y
    rw [← map_pow,← map_mul,← map_pow]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
  let v : Fin d ⊕ Fin t → Model d t k m r :=
    Sum.elim (fun i ↦ x^i.val) (fun i ↦ x^i.val*y)
  let S := Submodule.span ℂ (Set.range v)
  have purePower (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < d
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hz]
    exact S.zero_mem
  have mixed (i : ℕ) : x^i*y ∈ S := by
    rcases lt_or_ge i t with hi | hi
    · exact Submodule.subset_span ⟨.inr ⟨i,hi⟩,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add,mul_assoc,hmix,← pow_add]
    exact purePower _
  apply dimension_of_words v (by simpa using purePower 0)
  intro l i
  rcases l with l | l
  · fin_cases i
    · change x^l.val*x ∈ S
      rw [← pow_succ]
      exact purePower _
    · exact mixed l.val
  · fin_cases i
    · change x^l.val*y*x ∈ S
      rw [mul_right_comm,← pow_succ]
      exact mixed _
    · change x^l.val*y*y ∈ S
      rw [mul_assoc,← pow_two,hy,mul_add,← mul_assoc,← pow_add,← pow_add]
      exact S.add_mem (mixed _) (purePower _)

variable {A : LocalModel} {x y : A.carrier} {d t k m r : ℕ}

theorem model_equiv (h : Gen A x y) (hn : IsNilpotent (maximal A))
    (hd : x^d = 0) (hk : y^2 = x^r*y + x^k) (hm : x^t*y = x^m)
    (hr : finrank ℂ A.carrier = d+t) :
    Nonempty (Model d t k m r ≃ₐ[ℂ] A.carrier) := by
  apply h.quotient_equiv hn (dimension d t k m r) hr
  simp [ideal, Ideal.span_le, Set.insert_subset_iff, hd,hk,hm]

abbrev Alg (d t k m : ℕ) := Model d t k m d

theorem presentation (h : Gen A x y) (hn : IsNilpotent (maximal A))
    (hd : x^d = 0) (hk : y^2 = x^k) (hm : x^t*y = x^m)
    (hr : finrank ℂ A.carrier = d+t) :
    Nonempty (Alg d t k m ≃ₐ[ℂ] A.carrier) :=
  model_equiv h hn hd (by rw [hd,zero_mul,zero_add,hk]) hm hr

end HilbertModality.Binary
