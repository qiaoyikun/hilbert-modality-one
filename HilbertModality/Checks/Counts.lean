import HilbertModality

/-! Regression checks for Section 15. Spell out the counted sets, all seven series,
both tables, the period, the ordered pairs and both Singmaster equivalences. -/
noncomputable section
namespace HilbertModality.Counts

open Filter Asymptotics Topology

example (l : ℕ) : g l =
    {H : HF | (Admissible H ∧ ModalityExactly H 1) ∧ H.sum = l}.ncard := rfl

example (l : ℕ) : f l =
    {H : HF | (Admissible H ∧ ModalityExactly H 0) ∧ H.sum = l}.ncard := rfl

example (l : ℕ) : a l =
    {H : HF | (Admissible H ∧ ModalityAtMost H 1) ∧ H.sum = l}.ncard := rfl

example (l : ℕ) : (fiber (exactly 0) l).Finite ∧ (fiber (exactly 1) l).Finite ∧
    (fiber atMostOne l).Finite :=
  ⟨(size_zero l).finite, (size_one l).finite, (size_threshold l).finite⟩

example (j : ℕ) (h : 0 < j) : (1 - q^j) * invD j = 1 := den_mul_inv j h

example : (PowerSeries.mk fun l ↦ (g l : ℤ)) =
    series A + series B + series C + series D + series E + series F + series G := gen_rows

example : series (accepted rowA) =
    q^9 * invD 1 * invD 4 := by
  rw [accepted_A]
  exact seriesA

example : series (accepted rowB) =
    q^8 + q^9 + q^11 + q^10 + q^11 + q^13 * invD 1 + q^12 + q^17 * invD 1 +
    (q^14 + q^15 + q^16) * invD 2 - q^18 + q^19 * invD 4 + q^21 * invD 1 * invD 4 := by
  rw [accepted_B]
  exact seriesB

example : series (accepted rowC) =
    q^18 * invD 3 + (q^11 + q^14 + q^13) * invD 1 + q^13 * invD 2 - 2*q^15 := by
  rw [accepted_C]
  exact seriesC

example : series (accepted rowD) =
    q^11 + q^17 * invD 1 + q^14 + q^18 + q^22 + q^26 := by
  rw [accepted_D]
  exact seriesD

example : series (accepted rowE) =
    q^12 * invD 6 + (q^10 + 2*q^13) * invD 1 + q^11 + q^16 * invD 1 * invD 4 := by
  rw [accepted_E]
  exact seriesE

example : series (accepted rowF) =
    q^7 * invD 1 + q^9 * invD 2 := by
  rw [accepted_F]
  exact seriesF

example : series (accepted rowG) =
    q^7 * invD 1 + 2*q^13 + q^25 + q^11 + q^19 + q^30 := by
  rw [accepted_G]
  exact seriesG

example : (List.range 31).map g =
    [0,0,0,0,0,0,0,2,3,5,5,11,7,14,13,12,14,18,19,20,18,22,21,22,23,25,24,26,24,27,29] := g_initial

example (l : ℕ) (hl : 31 ≤ l) :
    4*g l = 3*l + [20,21,14,23,12,21,22,19,12,25,14,19].getD (l%12) 0 := g_linear _ hl

example (t : ℕ) :
    (∃ N, ∀ l ≥ N, (4 : ℤ)*g (l+t) - 3*((l+t : ℕ) : ℤ) = 4*g l - 3*l) ↔ 12 ∣ t :=
  g_period t

example : g 30 = 29 ∧ g 42 = 37 ∧ g 42 ≠ g 30 + 9 := g_sharp

example : (List.range 31).map a =
    [0,1,1,2,3,5,8,12,16,19,22,26,27,34,36,38,40,43,45,48,50,54,53,55,57,60,61,65,66,67,70] :=
  a_initial

example (l : ℕ) : ordered l =
    {p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (p.1+p.2).choose p.2 = l}.ncard := rfl

/-- The finite count in Theorem 15.2 stabilizes before the combined count. -/
theorem f_formula_17 (l : ℕ) (hl : 17 ≤ l) :
    f l = l + 5 + (l-3)/4 + (if 2 ∣ l ∧ ¬ 6 ∣ l then 1 else 0) + ordered l + Q l := by
  have hp : plain l = l + 5 + (l-3)/4 + bit (l%2 = 0 ∧ l%6 ≠ 0) := by
    by_cases h : 31 ≤ l
    · exact plain_large h
    have small : ∀ i : Fin 14, let j := 17 + i.val
        plain j = j + 5 + (j-3)/4 + bit (j%2 = 0 ∧ j%6 ≠ 0) := by decide
    simpa only [show 17+(l-17) = l by omega] using small ⟨l-17, by omega⟩
  rw [f_eq, numFinite, hp, square_large (by omega)]
  simp only [bit, Nat.dvd_iff_mod_eq_zero, ne_eq]

/-- At length 16 the last exceptional member of F11 contributes one extra function. -/
theorem f_sharp_17 : f 16 = 26 ∧
    16 + 5 + (16-3)/4 + bit (2 ∣ 16 ∧ ¬ 6 ∣ 16) + ordered 16 + Q 16 = 25 := by
  rw [f_eq, numFinite, small_ordered (by decide)]
  decide

example (l : ℕ) (hl : 31 ≤ l) :
    a l = 2*l + 8 + (if Odd l then 1 else 0) + (if 3 ∣ l then 1 else 0) +
      ordered l + Q l := a_formula hl

example (l : ℕ) : Q l = 1 ↔ IsSquare (8*l+9) := Q_square l
example : a 30 = 70 ∧ formula 30 = 69 := a_sharp
example : ordered 35 = 2 ∧ Q 35 = 1 ∧ g 35 = 31 ∧ a 35 = 82 ∧ f 35 = 51 := length35

example (l : ℕ) : M l = {p : ℕ × ℕ | p.2 ≤ p.1 ∧ p.1.choose p.2 = l}.ncard := rfl
example (l : ℕ) (hl : 3 ≤ l) : M l = ordered l + 2 := M_eq hl

example : (fun X : ℝ ↦ (({l : ℕ | 1 ≤ l ∧ (l : ℝ) ≤ X ∧
    a l ≠ 2*l+8+bit (Odd l)+bit (3 ∣ l)}.ncard : ℝ))) =O[atTop] Real.sqrt :=
  exceptional_real

example : (fun l : ℕ ↦ (a l : ℝ) - 2*l) =O[atTop] (fun l ↦ Real.log l) := a_log
example : (fun l : ℕ ↦ (f l : ℝ) - 5/4*l) =O[atTop] (fun l ↦ Real.log l) := f_log
example : (fun l : ℕ ↦ (g l : ℝ) - 3/4*l) =O[atTop] (fun _ ↦ (1 : ℝ)) := g_bounded

example : ((fun l : ℕ ↦ (a l : ℝ) - 2*l) =O[atTop] (fun _ ↦ (1 : ℝ))) ↔
    ∃ K : ℕ, ∀ l ≥ 2, M l ≤ K := a_bounded_iff

example : ((fun l : ℕ ↦ (f l : ℝ) - 5/4*l) =O[atTop] (fun _ ↦ (1 : ℝ))) ↔
    ∃ K : ℕ, ∀ l ≥ 2, M l ≤ K := f_bounded_iff

example : Tendsto (fun l ↦ (g l : ℝ) / a l) atTop (𝓝 (3/8)) := limit_one
example : Tendsto (fun l ↦ (f l : ℝ) / a l) atTop (𝓝 (5/8)) := limit_zero
example : Tendsto (fun l ↦
    ({H : HF | (Admissible H ∧ FinitelyManyClasses H) ∧ H.sum = l}.ncard : ℝ) / a l)
    atTop (𝓝 (5/8)) := limit_finite

#print axioms f_formula_17
#print axioms f_sharp_17
#print axioms count_one
#print axioms count_at_most_one
#print axioms counts

end HilbertModality.Counts
