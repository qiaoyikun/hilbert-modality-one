import HilbertModality.WordBound

/-! A cubic truncation modulo one relation with a nonzero square term. -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module MvPolynomial

def relation {R : Type} [CommRing R] [Algebra ℂ R] (i j a c d : ℂ) (x y z : R) : R :=
  x^2 + i • y^2 + j • z^2 - (a • y^3 + (3*c) • (y*z^2) + d • z^3)

def ideal (i j a c d : ℂ) : Ideal (Poly 3) :=
  variableIdeal 3 ^ 4 ⊔ Ideal.span {relation i j a c d
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)}

abbrev Alg (i j a c d : ℂ) := Poly 3 ⧸ ideal i j a c d

private theorem four {R : Type} [CommRing R] {M : Ideal R} (hn : M^4 = ⊥)
    {p q : R} (hp : p ∈ M^3) (hq : q ∈ M) : p*q = 0 := by
  have h : p*q ∈ M^4 := Ideal.mul_mem_mul hp hq
  rwa [hn,Ideal.mem_bot] at h

set_option maxHeartbeats 1000000 in
theorem dimension (i j a c d : ℂ) :
    FiniteDimensional ℂ (Alg i j a c d) ∧ finrank ℂ (Alg i j a c d) ≤ 9+7 := by
  let I := ideal i j a c d
  let Q := Ideal.Quotient.mkₐ ℂ I
  let x := Q (MvPolynomial.X 0)
  let y := Q (MvPolynomial.X 1)
  let z := Q (MvPolynomial.X 2)
  let M := Ideal.map Q (variableIdeal 3)
  have hn : M^4 = ⊥ := by
    rw [show M = Ideal.map Q (variableIdeal 3) from rfl,← Ideal.map_pow]
    apply bot_unique
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change Ideal.Quotient.mk I p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show variableIdeal 3 ^ 4 ≤ I from le_sup_left) hp)
  have var (k : Fin 3) : Q (MvPolynomial.X k) ∈ M :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k,rfl⟩)
  have hx : x ∈ M := var 0
  have hy : y ∈ M := var 1
  have hz : z ∈ M := var 2
  have hq : relation i j a c d x y z = 0 := by
    have hi : Ideal.span {relation i j a c d (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2)} ≤ I := le_sup_right
    have h : Q (relation i j a c d (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.subset_span (Set.mem_singleton _)))
    simpa only [relation,map_add,map_pow,map_smul,map_sub,map_mul] using h
  let words : Fin 9 ⊕ Fin 7 → Alg i j a c d :=
    Sum.elim ![1,x,y,z,x*y,x*z,y^2,y*z,z^2] ![x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
  let S := Submodule.span ℂ (Set.range words)
  have m0 : 1 ∈ S := Submodule.subset_span ⟨.inl 0,rfl⟩
  have m1 : x ∈ S := Submodule.subset_span ⟨.inl 1,rfl⟩
  have m2 : y ∈ S := Submodule.subset_span ⟨.inl 2,rfl⟩
  have m3 : z ∈ S := Submodule.subset_span ⟨.inl 3,rfl⟩
  have m4 : x*y ∈ S := Submodule.subset_span ⟨.inl 4,rfl⟩
  have m5 : x*z ∈ S := Submodule.subset_span ⟨.inl 5,rfl⟩
  have m6 : y^2 ∈ S := Submodule.subset_span ⟨.inl 6,rfl⟩
  have m7 : y*z ∈ S := Submodule.subset_span ⟨.inl 7,rfl⟩
  have m8 : z^2 ∈ S := Submodule.subset_span ⟨.inl 8,rfl⟩
  have m9 : x*y^2 ∈ S := Submodule.subset_span ⟨.inr 0,rfl⟩
  have m10 : x*y*z ∈ S := Submodule.subset_span ⟨.inr 1,rfl⟩
  have m11 : x*z^2 ∈ S := Submodule.subset_span ⟨.inr 2,rfl⟩
  have m12 : y^3 ∈ S := Submodule.subset_span ⟨.inr 3,rfl⟩
  have m13 : y^2*z ∈ S := Submodule.subset_span ⟨.inr 4,rfl⟩
  have m14 : y*z^2 ∈ S := Submodule.subset_span ⟨.inr 5,rfl⟩
  have m15 : z^3 ∈ S := Submodule.subset_span ⟨.inr 6,rfl⟩
  let r := a • y^3 + (3*c) • (y*z^2) + d • z^3
  have hr : r ∈ S := S.add_mem (S.add_mem (S.smul_mem _ m12) (S.smul_mem _ m14))
    (S.smul_mem _ m15)
  have pair {u v : Alg i j a c d} (hu : u ∈ M) (hv : v ∈ M) : u*v ∈ M^2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul hu hv
  have pp {u v : Alg i j a c d} (hu : u ∈ M) (hv : v ∈ M) : u*v^2 ∈ M^3 := by
    rw [pow_succ' _ 2]; exact Ideal.mul_mem_mul hu (Ideal.pow_mem_pow hv 2)
  have last (l : Fin 7) : words (.inr l) ∈ M^3 := by
    fin_cases l
    · exact pp hx hy
    · exact Ideal.mul_mem_mul (pair hx hy) hz
    · exact pp hx hz
    · exact Ideal.pow_mem_pow hy 3
    · exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hy 2) hz
    · exact pp hy hz
    · exact Ideal.pow_mem_pow hz 3
  have hr' : r ∈ M^3 := by
    unfold r
    simp only [Algebra.smul_def]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ _ (last 3)) (Ideal.mul_mem_left _ _ (last 5)))
      (Ideal.mul_mem_left _ _ (last 6))
  have hs : x^2 = r - j • z^2 - i • y^2 := by
    change x^2 + i • y^2 + j • z^2 - r = 0 at hq
    exact eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr (sub_eq_zero.mp hq))
  have mixed {t : Alg i j a c d} (ht : t ∈ M) (h1 : y^2*t ∈ S) (h2 : z^2*t ∈ S) :
      x^2*t ∈ S := by
    rw [hs,sub_mul,sub_mul,four hn hr' ht,smul_mul_assoc,smul_mul_assoc]
    exact S.sub_mem (S.sub_mem S.zero_mem (S.smul_mem _ h2)) (S.smul_mem _ h1)
  apply word_bound words m0
  intro l k
  rcases l with l|l
  · fin_cases l <;> fin_cases k
    · change 1*x ∈ S
      rw [one_mul]
      exact m1
    · change 1*y ∈ S
      rw [one_mul]
      exact m2
    · change 1*z ∈ S
      rw [one_mul]
      exact m3
    · change x*x ∈ S
      rw [← pow_two,hs]
      exact S.sub_mem (S.sub_mem hr (S.smul_mem _ m8)) (S.smul_mem _ m6)
    · exact m4
    · exact m5
    · change y*x ∈ S
      rw [mul_comm]
      exact m4
    · change y*y ∈ S
      rw [← pow_two]
      exact m6
    · exact m7
    · change z*x ∈ S
      rw [mul_comm]
      exact m5
    · change z*y ∈ S
      rw [mul_comm]
      exact m7
    · change z*z ∈ S
      rw [← pow_two]
      exact m8
    · change x*y*x ∈ S
      rw [mul_right_comm,← pow_two]
      exact mixed hy (by rwa [← pow_succ]) (by rwa [mul_comm])
    · change x*y*y ∈ S
      rw [mul_assoc,← pow_two]
      exact m9
    · exact m10
    · change x*z*x ∈ S
      rw [mul_right_comm,← pow_two]
      exact mixed hz m13 (by rwa [← pow_succ])
    · change x*z*y ∈ S
      rw [mul_right_comm]
      exact m10
    · change x*z*z ∈ S
      rw [mul_assoc,← pow_two]
      exact m11
    · change y^2*x ∈ S
      rw [mul_comm]
      exact m9
    · change y^2*y ∈ S
      rw [← pow_succ]
      exact m12
    · exact m13
    · change y*z*x ∈ S
      rw [mul_comm,← mul_assoc]
      exact m10
    · change y*z*y ∈ S
      rw [mul_right_comm,← pow_two]
      exact m13
    · change y*z*z ∈ S
      rw [mul_assoc,← pow_two]
      exact m14
    · change z^2*x ∈ S
      rw [mul_comm]
      exact m11
    · change z^2*y ∈ S
      rw [mul_comm]
      exact m14
    · change z^2*z ∈ S
      rw [← pow_succ]
      exact m15
  · rw [four hn (last l) (var k)]
    exact S.zero_mem

end HilbertModality.Ternary.Defect
