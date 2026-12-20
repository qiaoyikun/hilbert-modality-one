import HilbertModality.CountBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The counting corollary

We work with the usual big O relation and limits on the reals. The linear main
terms are subtracted after casting to the reals. Singmaster's conjecture is the
uniform boundedness of the number of occurrences in the whole Pascal triangle.
-/
noncomputable section
namespace HilbertModality.Counts

open Filter Asymptotics

theorem exceptional_explicit {X : ℕ} (hx : 1 ≤ X) :
    ((exceptions X).ncard : ℝ) ≤ 48 * Real.sqrt X := by
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hs := Real.one_le_sqrt.mpr hx'
  have hr : ((8*X+9).sqrt : ℝ) * ((8*X+9).sqrt : ℝ) ≤ 8*(X : ℝ)+9 := by
    exact_mod_cast Nat.sqrt_le (8*X+9)
  have hroot : ((8*X+9).sqrt : ℝ) ≤ 5 * Real.sqrt X := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (X : ℝ) by positivity)]
  have hc : ((exceptions X).ncard : ℝ) ≤ 33 + 3 * ((8*X+9).sqrt : ℝ) := by
    exact_mod_cast exceptional_bound X
  linarith

theorem exceptional_sqrt :
    (fun X : ℕ ↦ ((exceptions X).ncard : ℝ)) =O[atTop] (fun X ↦ Real.sqrt X) := by
  apply IsBigO.of_bound 48
  filter_upwards [eventually_ge_atTop 1] with X hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact exceptional_explicit hX

open Filter Asymptotics

/-- Real cutoffs give the same exceptional-set estimate. -/
def realExceptions (X : ℝ) : Set ℕ :=
  {l | 1 ≤ l ∧ (l : ℝ) ≤ X ∧ a l ≠ mainTerm l}

theorem realExceptions_eq {X : ℝ} (hX : 0 ≤ X) :
    realExceptions X = exceptions ⌊X⌋₊ := by
  ext l
  simp only [realExceptions, exceptions, Set.mem_setOf_eq, Nat.le_floor_iff hX]

theorem exceptional_real :
    (fun X : ℝ ↦ ((realExceptions X).ncard : ℝ)) =O[atTop] Real.sqrt := by
  apply IsBigO.of_bound 48
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hx := zero_le_one.trans hX
  have ht : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    realExceptions_eq hx]
  exact (exceptional_explicit ht).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hx)) (by norm_num))

theorem exception_iff {l : ℕ} (hl : 31 ≤ l) :
    a l ≠ mainTerm l ↔ (pairs l).Nonempty ∨ IsSquare (8*l+9) := by
  rw [← Set.ncard_pos (pairs_finite l), ← Q_square, a_formula hl, formula]
  have hq := Q_le l
  unfold ordered
  omega

open Filter Asymptotics

def errorA (l : ℕ) : ℝ := a l - 2*(l : ℝ)
def errorF (l : ℕ) : ℝ := f l - (5/4 : ℝ)*l
def errorG (l : ℕ) : ℝ := g l - (3/4 : ℝ)*l

theorem errorF_eq (l : ℕ) : errorF l = errorA l - errorG l := by
  unfold errorF errorA errorG
  rw [a_eq, Nat.cast_add]
  ring

theorem g_bounded : errorG =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  apply IsBigO.of_bound 7
  filter_upwards [eventually_ge_atTop 31] with l hl
  have he : (4:ℝ)*g l = 3*l + corr l := by exact_mod_cast g_linear l hl
  have hb : (corr l : ℝ) ≤ 25 := by exact_mod_cast corr_bound l
  unfold errorG
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (corr l)]

theorem bit_le (P : Prop) [Decidable P] : bit P ≤ 1 := by
  unfold bit
  split <;> decide

theorem a_minus_pascal :
    (fun l ↦ errorA l - (M l : ℝ)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  apply IsBigO.of_bound 9
  filter_upwards [eventually_ge_atTop 31] with l hl
  have hb : (bit (Odd l) : ℝ) ≤ 1 := by exact_mod_cast bit_le (Odd l)
  have hd : (bit (3 ∣ l) : ℝ) ≤ 1 := by exact_mod_cast bit_le (3 ∣ l)
  have hq : (Q l : ℝ) ≤ 1 := by exact_mod_cast Q_le l
  rw [errorA, a_formula hl, formula, mainTerm, M_eq (by omega),
    norm_one, mul_one, Real.norm_eq_abs, abs_le]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bit (Odd l)),
    Nat.cast_nonneg (α := ℝ) (bit (3 ∣ l)), Nat.cast_nonneg (α := ℝ) (Q l)]

open Filter Asymptotics

def logLength (l : ℕ) : ℝ := Real.log l

theorem one_log : (fun _ ↦ (1 : ℝ)) =O[atTop] logLength := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply IsBigO.of_bound (1 / Real.log 2)
  filter_upwards [eventually_ge_atTop 2] with l hl
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm := Real.log_le_log (by norm_num) hl'
  rw [norm_one, logLength, Real.norm_of_nonneg (hp.le.trans hm),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ hp, one_mul]
  exact hm

theorem M_log : (fun l ↦ (M l : ℝ)) =O[atTop] logLength := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply IsBigO.of_bound (4 / Real.log 2)
  filter_upwards [eventually_ge_atTop 3] with l hl
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hm := Real.log_le_log (by norm_num) hl'
  have ht : (2:ℝ)^(Nat.log 2 l) ≤ (l : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show l ≠ 0 by omega)
  have hv := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hv
  have hb : (ordered l : ℝ) ≤ 2 * (Nat.log 2 l : ℝ) := by exact_mod_cast ordered_log l
  rw [Real.norm_of_nonneg (by positivity), logLength, Real.norm_of_nonneg (hp.le.trans hm),
    div_mul_eq_mul_div, le_div_iff₀ hp, M_eq hl, Nat.cast_add]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hb hp.le]

theorem a_log : errorA =O[atTop] logLength := by
  have ht := (a_minus_pascal.trans one_log).add M_log
  exact ht.congr (fun _ ↦ sub_add_cancel _ _) (fun _ ↦ rfl)

theorem f_log : errorF =O[atTop] logLength :=
  (a_log.sub (g_bounded.trans one_log)).congr (fun l ↦ (errorF_eq l).symm) (fun _ ↦ rfl)

open Filter Asymptotics

/-- Singmaster's conjecture for all integers at least two. -/
def Singmaster : Prop := ∃ K : ℕ, ∀ l ≥ 2, M l ≤ K

theorem singmaster_iff :
    Singmaster ↔ (fun l ↦ (M l : ℝ)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  constructor
  · rintro ⟨K,hK⟩
    apply IsBigO.of_bound K
    filter_upwards [eventually_ge_atTop 2] with l hl
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hK l hl
  intro h
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  obtain ⟨m,hm⟩ := exists_nat_gt c
  refine ⟨max m ((Finset.range N).sup M), fun l _ ↦ ?_⟩
  by_cases hl : N ≤ l
  · have he := hN l hl
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)] at he
    apply le_max_of_le_left
    exact_mod_cast he.trans hm.le
  exact le_max_of_le_right (Finset.le_sup (Finset.mem_range.mpr (by omega)))

theorem a_bounded_iff :
    errorA =O[atTop] (fun _ ↦ (1 : ℝ)) ↔ Singmaster := by
  rw [singmaster_iff]
  constructor
  · intro h
    exact (h.sub a_minus_pascal).congr (fun _ ↦ sub_sub_cancel _ _) (fun _ ↦ rfl)
  intro h
  exact (a_minus_pascal.add h).congr (fun _ ↦ sub_add_cancel _ _) (fun _ ↦ rfl)

theorem f_bounded_iff :
    errorF =O[atTop] (fun _ ↦ (1 : ℝ)) ↔ Singmaster := by
  rw [← a_bounded_iff]
  constructor
  · intro h
    apply (h.add g_bounded).congr _ (fun _ ↦ rfl)
    intro l
    rw [errorF_eq, sub_add_cancel]
  intro h
  exact (h.sub g_bounded).congr (fun l ↦ (errorF_eq l).symm) (fun _ ↦ rfl)

theorem finiteClasses_subset : finiteClasses ⊆ atMostOne := by
  rw [finiteClasses_eq, threshold_eq]
  exact Set.subset_union_left

/-- The denominators of the proportions are positive at every positive length. -/
theorem a_pos {l : ℕ} (hl : 1 ≤ l) : 0 < a l := by
  apply (Set.ncard_pos (size_threshold l).finite).mpr
  rw [threshold_eq, zero_eq]
  by_cases h : l = 1
  · exact ⟨[1], .inl ((mem_finiteList _).mpr .field), by rw [h]; rfl⟩
  refine ⟨fullSequence 1 (l-1),
    .inl ((mem_finiteList _).mpr (.f1 _ _ le_rfl (by omega))), ?_⟩
  rw [full_length, one_pascal]
  omega

open Filter Asymptotics Topology

theorem slope (u : ℕ → ℕ) (c : ℝ)
    (h : (fun l ↦ (u l : ℝ) - c * l) =O[atTop] logLength) :
    Tendsto (fun l ↦ (u l : ℝ) / l) atTop (𝓝 c) := by
  have hl : logLength =o[atTop] (fun l : ℕ ↦ (l : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have he := (h.trans_isLittleO hl).tendsto_div_nhds_zero
  have ht := he.add (tendsto_const_nhds (x := c))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hn : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  simp only [sub_div, mul_div_cancel_right₀ _ hn, sub_add_cancel]

theorem proportion (u : ℕ → ℕ) (c : ℝ)
    (h : (fun l ↦ (u l : ℝ) - c * l) =O[atTop] logLength) :
    Tendsto (fun l ↦ (u l : ℝ) / a l) atTop (𝓝 (c / 2)) := by
  have he := (slope u c h).div (slope a 2 a_log) (by norm_num)
  apply he.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hn : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  simp only [Pi.div_apply, div_div_div_cancel_right₀ hn]

theorem limit_one : Tendsto (fun l ↦ (g l : ℝ) / a l) atTop (𝓝 (3/8)) := by
  convert proportion g (3/4) (g_bounded.trans one_log) using 2
  norm_num

theorem limit_zero : Tendsto (fun l ↦ (f l : ℝ) / a l) atTop (𝓝 (5/8)) := by
  convert proportion f (5/4) f_log using 2
  norm_num

theorem limit_finite :
    Tendsto (fun l ↦ ((fiber finiteClasses l).ncard : ℝ) / a l) atTop (𝓝 (5/8)) := by
  rw [finiteClasses_eq]
  exact limit_zero

open Filter Asymptotics Topology

/-- Corollary 15.3, including all four conclusions. Both bounded-error
equivalences leave Singmaster's conjecture open. -/
theorem counts :
    ((fun X : ℝ ↦ ((realExceptions X).ncard : ℝ)) =O[atTop] Real.sqrt) ∧
    (errorA =O[atTop] logLength) ∧
    (errorF =O[atTop] logLength) ∧
    (errorG =O[atTop] (fun _ ↦ (1 : ℝ))) ∧
    ((errorA =O[atTop] (fun _ ↦ (1 : ℝ))) ↔ Singmaster) ∧
    ((errorF =O[atTop] (fun _ ↦ (1 : ℝ))) ↔ Singmaster) ∧
    Tendsto (fun l ↦ (g l : ℝ) / a l) atTop (𝓝 (3/8)) ∧
    Tendsto (fun l ↦ (f l : ℝ) / a l) atTop (𝓝 (5/8)) ∧
    Tendsto (fun l ↦ ((fiber finiteClasses l).ncard : ℝ) / a l) atTop (𝓝 (5/8)) :=
  ⟨exceptional_real, a_log, f_log, g_bounded, a_bounded_iff, f_bounded_iff,
    limit_one, limit_zero, limit_finite⟩

end HilbertModality.Counts
