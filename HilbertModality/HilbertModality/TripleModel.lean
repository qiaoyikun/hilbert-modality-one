import HilbertModality.TripleTable
import HilbertModality.WordBound

/-! Presentations for the ternary algebras with a scalar cubic layer. -/
noncomputable section
namespace HilbertModality.Ternary
open Module MvPolynomial

def ideal (e : ℕ) (a c u v w : ℂ) : Ideal (Poly 3) :=
  let X : Poly 3 := MvPolynomial.X 0
  let Y : Poly 3 := MvPolynomial.X 1
  let Z : Poly 3 := MvPolynomial.X 2
  Ideal.span {X^(e+1),X^2*Y,X^2*Z,Y^3 - a • X^e,Y^2*Z,Y*Z^2 - c • X^e,Z^3,
    X*Y^2 - u • X^e,X*Y*Z - v • X^e,X*Z^2 - w • X^e}

abbrev Alg (e : ℕ) (a c u v w : ℂ) := Poly 3 ⧸ ideal e a c u v w

set_option maxHeartbeats 1000000 in
theorem dimension (e : ℕ) (a c u v w : ℂ) :
    FiniteDimensional ℂ (Alg e a c u v w) ∧ finrank ℂ (Alg e a c u v w) ≤ e+1+7 := by
  let Q := Ideal.Quotient.mkₐ ℂ (ideal e a c u v w)
  let x := Q (MvPolynomial.X 0)
  let y := Q (MvPolynomial.X 1)
  let z := Q (MvPolynomial.X 2)
  have hn : x^(e+1) = 0 := by
    unfold x
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have hxy : x^2*y = 0 := by
    unfold x y
    simp only [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have hxz : x^2*z = 0 := by
    unfold x z
    simp only [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have ha : y^3 = a • x^e := by
    unfold x y
    simp only [← map_pow,← map_mul,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hb : y^2*z = 0 := by
    unfold y z
    simp only [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have hc : y*z^2 = c • x^e := by
    unfold x y z
    simp only [← map_pow,← map_mul,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hd : z^3 = 0 := by
    unfold z
    simp only [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [ideal]))
  have hu : x*y^2 = u • x^e := by
    unfold x y
    simp only [← map_pow,← map_mul,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hv : x*y*z = v • x^e := by
    unfold x y z
    simp only [← map_pow,← map_mul,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  have hw : x*z^2 = w • x^e := by
    unfold x z
    simp only [← map_pow,← map_mul,← map_smul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [ideal]))
  let words : Fin (e+1) ⊕ Fin 7 → Alg e a c u v w :=
    Sum.elim (fun i ↦ x^i.val) ![y,z,x*y,x*z,y^2,y*z,z^2]
  let S := Submodule.span ℂ (Set.range words)
  have purePower (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hn]
    exact S.zero_mem
  have m0 : y ∈ S := Submodule.subset_span ⟨.inr 0,rfl⟩
  have m1 : z ∈ S := Submodule.subset_span ⟨.inr 1,rfl⟩
  have m2 : x*y ∈ S := Submodule.subset_span ⟨.inr 2,rfl⟩
  have m3 : x*z ∈ S := Submodule.subset_span ⟨.inr 3,rfl⟩
  have m4 : y^2 ∈ S := Submodule.subset_span ⟨.inr 4,rfl⟩
  have m5 : y*z ∈ S := Submodule.subset_span ⟨.inr 5,rfl⟩
  have m6 : z^2 ∈ S := Submodule.subset_span ⟨.inr 6,rfl⟩
  have mixed (i : ℕ) (r : Alg e a c u v w) (h : r ∈ S) (h1 : x*r ∈ S)
      (h2 : x^2*r = 0) : x^i*r ∈ S := by
    rcases i with _|(_|i)
    · simpa using h
    · simpa using h1
    · rw [pow_add x i 2,mul_assoc,h2,mul_zero]
      exact S.zero_mem
  have top (t : ℂ) : t • x^e ∈ S := S.smul_mem t (purePower e)
  apply word_bound words (by simpa using purePower 0)
  intro l i
  rcases l with l | l
  · fin_cases i
    · change x^l.val*x ∈ S
      rw [← pow_succ]
      exact purePower _
    · exact mixed l.val _ m0 m2 hxy
    · exact mixed l.val _ m1 m3 hxz
  · fin_cases l <;> fin_cases i
    · change y*x ∈ S
      rw [mul_comm]
      exact m2
    · change y*y ∈ S
      rw [← pow_two]
      exact m4
    · exact m5
    · change z*x ∈ S
      rw [mul_comm]
      exact m3
    · change z*y ∈ S
      rw [mul_comm]
      exact m5
    · change z*z ∈ S
      rw [← pow_two]
      exact m6
    · change x*y*x ∈ S
      rw [mul_right_comm,← pow_two,hxy]
      exact S.zero_mem
    · change x*y*y ∈ S
      rw [mul_assoc,← pow_two,hu]
      exact top _
    · change x*y*z ∈ S
      rw [hv]
      exact top _
    · change x*z*x ∈ S
      rw [mul_right_comm,← pow_two,hxz]
      exact S.zero_mem
    · change x*z*y ∈ S
      rw [mul_right_comm,hv]
      exact top _
    · change x*z*z ∈ S
      rw [mul_assoc,← pow_two,hw]
      exact top _
    · change y^2*x ∈ S
      rw [mul_comm,hu]
      exact top _
    · change y^2*y ∈ S
      rw [← pow_succ,ha]
      exact top _
    · change y^2*z ∈ S
      rw [hb]
      exact S.zero_mem
    · change y*z*x ∈ S
      rw [mul_comm,← mul_assoc,hv]
      exact top _
    · change y*z*y ∈ S
      rw [mul_right_comm,← pow_two,hb]
      exact S.zero_mem
    · change y*z*z ∈ S
      rw [mul_assoc,← pow_two,hc]
      exact top _
    · change z^2*x ∈ S
      rw [mul_comm,hw]
      exact top _
    · change z^2*y ∈ S
      rw [mul_comm,hc]
      exact top _
    · change z^2*z ∈ S
      rw [← pow_succ,hd]
      exact S.zero_mem

variable {A : LocalModel} {e : ℕ} {a c u v w : ℂ}

set_option maxHeartbeats 600000 in
theorem presentation (h : Has A e a 0 c 0 u v w) (hn : maximal A^(e+1) = ⊥)
    (hr : finrank ℂ A.carrier = e+1+7) : Nonempty (Alg e a c u v w ≃ₐ[ℂ] A.carrier) := by
  obtain ⟨x,y,z,h⟩ := h
  have hx := Ideal.pow_mem_pow h.gen.left (e+1)
  rw [hn,Ideal.mem_bot] at hx
  have hk : ideal e a c u v w ≤
      RingHom.ker (MvPolynomial.aeval ![x,y,z] : Poly 3 →ₐ[ℂ] A.carrier) := by
    simp [ideal,Ideal.span_le,Set.insert_subset_iff,Algebra.smul_def,hx,
      h.xy,h.xz,h.yyy,h.yyz,h.yzz,h.zzz,h.xyy,h.xyz,h.xzz]
  let f := Ideal.Quotient.liftₐ (ideal e a c u v w) (MvPolynomial.aeval ![x,y,z]) hk
  apply equiv_of_bound f _ (dimension e a c u v w) hr
  exact h.gen.onto hn f
    ⟨Ideal.Quotient.mk (ideal e a c u v w) (MvPolynomial.X 0),by simp [f]⟩
    ⟨Ideal.Quotient.mk (ideal e a c u v w) (MvPolynomial.X 1),by simp [f]⟩
    ⟨Ideal.Quotient.mk (ideal e a c u v w) (MvPolynomial.X 2),by simp [f]⟩

end HilbertModality.Ternary
