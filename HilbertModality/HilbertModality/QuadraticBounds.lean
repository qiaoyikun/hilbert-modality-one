import HilbertModality.FamilyComparison
import HilbertModality.QuadArithmetic
import HilbertModality.QuadraticOrbit
import HilbertModality.QuadraticRank

/-!
# Lower bounds in socle degree two

The space of full rank maps from symmetric pairs to the radical square
has dimension q times the number of quadratic monomials. Each isomorphism
class uses at most n² + q² - 1 parameters in this space.
-/

namespace HilbertModality

theorem quadratic_lower {n q r : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hu : q ≤ monomialCount n 2) (h : r + (n*n + q*q - 1) ≤ monomialCount n 2 * q) :
    ModalityAtLeast [1,n,q] r := by
  refine FamilyComparison.modality_of_parameters (f := fun c ↦ Quad.law c)
    (k := n*n + q*q - 1) (Quad.good_constructible n q) (fun _ hc ↦ Quad.law_mem hn hq hc)
      ?_ (fun β _ ↦ Quad.orbit_bound hq β) ?_
  · intro i
    obtain ⟨p,hp⟩ := Quad.law_poly n q i
    exact ⟨p,fun x _ ↦ hp x⟩
  rw [Quad.good_dim hu,natDim_le_natDim]
  exact h

theorem pencil_lower {n : ℕ} (hn : 3 ≤ n) : ModalityAtLeast [1,n,2] (n-3) :=
  quadratic_lower (by omega) (by decide) (Quad.pencil_ineq hn).1 (Quad.pencil_ineq hn).2

variable {H : HF}

/-- Every off-list quadratic Hilbert function has at least two parameters. -/
theorem quadratic_off_lists (ha : Admissible H) (he : lastDegree H = 2)
    (hf : ¬ FiniteTemplate H) (ho : ¬ OneTemplate H) : ModalityAtLeast H 2 := by
  obtain ⟨_,_,hl,hq⟩ := ha.off_finite_boundary hf
  obtain ⟨hn,hu⟩ := hq he
  obtain ⟨n,q,rfl⟩ := Quad.degreeTwo ha he
  change 3 ≤ n at hn
  change 2 ≤ q at hl
  change q + 2 ≤ monomialCount n 2 at hu
  exact quadratic_lower (by omega) (by omega) (by omega) (Quad.off_lists_ineq hn hl hu hf ho)

set_option maxHeartbeats 800000 in
theorem quadratic_not_finite (ha : Admissible H) (he : lastDegree H = 2)
    (hf : ¬FiniteTemplate H) : ModalityAtLeast H 1 := by
  obtain ⟨_,_,hl,hq⟩ := ha.off_finite_boundary hf
  obtain ⟨hn,hu⟩ := hq he
  obtain ⟨n,q,rfl⟩ := Quad.degreeTwo ha he
  change 3 ≤ n at hn
  change 2 ≤ q at hl
  change q + 2 ≤ monomialCount n 2 at hu
  apply quadratic_lower (by omega) (by omega) (by omega)
  rcases show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl | rfl | h
  · change q + 2 ≤ 6 at hu
    rcases show q = 2 ∨ q = 3 ∨ q = 4 by omega with rfl | rfl | rfl
    · exact (hf (by unfold FiniteTemplate; decide)).elim
    · decide
    · exact (hf (by unfold FiniteTemplate; decide)).elim
  · change q + 2 ≤ 10 at hu
    rcases show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact (Nat.add_le_add_right (by decide : 1 ≤ 2) _).trans (Quad.dimension_ineq h hl hu)

theorem finite_quadratic_necessary (ha : Admissible H) (he : lastDegree H = 2)
    (h : FinitelyManyClasses H) : FiniteTemplate H := by
  by_contra hf
  exact ((finitenessCriterion H ha).mpr h).2 (quadratic_not_finite ha he hf)

theorem finite_quadratic_iff (ha : Admissible H) (he : lastDegree H = 2)
    (h32 : H ≠ [1,3,2]) (h34 : H ≠ [1,3,4]) :
    FinitelyManyClasses H ↔ FiniteTemplate H :=
  ⟨finite_quadratic_necessary ha he,fun h ↦ Quad.finite_quadratic_sufficient ha he h h32 h34⟩

theorem quadratic_modality_at_most_one_necessary (ha : Admissible H)
    (he : lastDegree H = 2) (h : ModalityAtMost H 1) : FiniteTemplate H ∨ OneTemplate H := by
  by_contra! hn
  exact h (quadratic_off_lists ha he hn.1 hn.2)

theorem outstanding_finite_iff :
    (∀ H, FiniteTemplate H → ¬ FirstFiniteRows H → FinitelyManyClasses H) ↔
      FinitelyManyClasses [1,3,2] ∧ FinitelyManyClasses [1,3,4] ∧
      (∀ H, FiniteTemplate H → ¬ FirstFiniteRows H → 3 ≤ lastDegree H →
        FinitelyManyClasses H) := by
  constructor
  · intro h
    have hall (H) (hf : FiniteTemplate H) : FinitelyManyClasses H := by
      by_cases hb : FirstFiniteRows H
      · exact hb.finite
      · exact h H hf hb
    exact ⟨hall _ (by unfold FiniteTemplate; decide), hall _ (by unfold FiniteTemplate; decide),
      fun H hf hb _ ↦ h H hf hb⟩
  · rintro ⟨h32,h34,h⟩ H hf hb
    have ha := admissible_templates (.inl hf)
    by_cases he : 3 ≤ lastDegree H
    · exact h H hf hb he
    have he' : lastDegree H = 2 := by
      simp only [FirstFiniteRows,not_or,Bool.not_eq_true] at hb
      have hle := (ha.boundary hb.1 hb.2.1 hb.2.2.1).2.1
      omega
    by_cases ha' : H = [1,3,2]
    · exact ha'.symm ▸ h32
    by_cases hb' : H = [1,3,4]
    · exact hb'.symm ▸ h34
    exact Quad.finite_quadratic_sufficient ha he' hf ha' hb'

/-- All lower bounds in these two clauses may now be restricted to degree at
least three. The separate statements of the upper bounds retain their full scope. -/
def GeometricBounds : Prop :=
  (FinitelyManyClasses [1,3,2] ∧ FinitelyManyClasses [1,3,4] ∧
    ∀ H, FiniteTemplate H → ¬FirstFiniteRows H → 3 ≤ lastDegree H → FinitelyManyClasses H) ∧
  (∀ H, OneTemplate H → ModalityAtMost H 1) ∧
  (∀ H, OneTemplate H → 3 ≤ lastDegree H → ModalityAtLeast H 1) ∧
  (∀ H, Admissible H → ¬FiniteTemplate H → ¬OneTemplate H →
    2 ≤ embDim H → 3 ≤ lastDegree H → 2 ≤ coeff H 2 → ModalityAtLeast H 2) ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem fiveStatements_iff_geometricBounds : FiveStatements ↔ GeometricBounds := by
  rw [fiveStatements_iff_remainder]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    exact ⟨outstanding_finite_iff.mp h₀,fun H h ↦ (h₁ H h).2, fun H h _ ↦ (h₁ H h).1,
      fun H ha hf ho hn he hm ↦ h₂ H ha hf ho hn (by omega) hm (by omega), h₃⟩
  · rintro ⟨h₀,hu,hl,h₂,h₃⟩
    refine ⟨outstanding_finite_iff.mpr h₀,?_,?_,h₃⟩
    · intro H ho
      have ha := admissible_templates (.inr ho)
      have hf : ¬FiniteTemplate H := fun h ↦ finite_one_disjoint H ⟨h,ho⟩
      have he := (ha.off_finite_boundary hf).2.1
      refine ⟨?_,hu H ho⟩
      rcases he.eq_or_lt with he | he
      · exact quadratic_not_finite ha he.symm hf
      · exact hl H ho he
    · intro H ha hf ho hn he hm _
      rcases he.eq_or_lt with he | he
      · exact quadratic_off_lists ha he.symm hf ho
      · exact h₂ H ha hf ho hn he hm

end HilbertModality
