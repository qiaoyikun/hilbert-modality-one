import HilbertModality.CountOneRows
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The modality-one generating function, recurrence and least eventual period

The series are over the integers. For a positive step j, the factor invD j is the
inverse of 1 − q^j, certified by multiplication in the formal power series ring.
-/
noncomputable section
namespace HilbertModality.Counts

/-- Ordinary generating functions with integer coefficients. -/
def gen (t : ℕ → ℕ) : PowerSeries ℤ := PowerSeries.mk fun l ↦ t l

def series (P : Set HF) : PowerSeries ℤ := gen fun l ↦ (fiber P l).ncard

theorem Counted.series_eq {tag : HF → ℕ} {i j : ℕ} {P : Set HF} {N : ℕ → ℕ}
    (h : Counted tag i j P N) : series P = gen N :=
  congrArg gen (funext fun l ↦ (h.size l).card)

abbrev q : PowerSeries ℤ := PowerSeries.X
def den (j : ℕ) : PowerSeries ℤ := 1 - q^j
def invD (j : ℕ) : PowerSeries ℤ := Ring.inverse (den j)

theorem gen_coeff (t : ℕ → ℕ) (l : ℕ) :
    PowerSeries.coeff ℤ l (gen t) = (t l : ℤ) := PowerSeries.coeff_mk _ _

theorem gen_add (t u : ℕ → ℕ) :
    gen (fun l ↦ t l + u l) = gen t + gen u := by
  ext l
  simp [gen_coeff]

theorem gen_point (b : ℕ) : gen (point b) = q^b := by
  ext l
  rw [gen_coeff, PowerSeries.coeff_X_pow]
  simp [point, bit]

theorem geom (b j : ℕ) (hj : 0 < j) : gen (ray b j) * den j = q^b := by
  ext l
  rw [den, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', gen_coeff,
    gen_coeff, PowerSeries.coeff_X_pow]
  by_cases hb : l < b
  · have h : l-j < b := by omega
    simp [ray, bit, not_le.mpr hb, not_le.mpr h, hb.ne]
  by_cases he : l = b
  · subst l
    by_cases h : j ≤ b
    · simp [ray, bit, h, show ¬b ≤ b-j by omega]
    simp [ray, bit, h]
  have hlt : b < l := by omega
  by_cases h : b+j ≤ l
  · have hmod : (l-b)%j = (l-j-b)%j := by
      rw [show l-b = l-j-b+j by omega, Nat.add_mod_right]
    simp [ray, bit, he, hlt.le, show j ≤ l by omega, show b ≤ l-j by omega, hmod]
  have hr : (l-b)%j ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega : l-b < j)]; omega
  by_cases hm : j ≤ l
  · simp [ray, bit, he, hr, hm, show ¬ b ≤ l-j by omega]
  simp [ray, bit, he, hr, hm]

/-- Every denominator used below is a unit in the formal power series ring. -/
theorem den_mul_inv (j : ℕ) (hj : 0 < j) : den j * invD j = 1 := by
  apply Ring.mul_inverse_cancel
  apply isUnit_of_mul_eq_one_right (gen (ray 0 j))
  simpa using geom 0 j hj

theorem gen_ray (b j : ℕ) (hj : 0 < j := by decide) :
    gen (ray b j) = q^b * invD j := by
  rw [← geom b j hj, mul_assoc, den_mul_inv _ hj, mul_one]

theorem gen_stair (b : ℕ) :
    gen (stair b) = q^b * invD 1 * invD 4 := by
  have he : gen (stair b) * den 4 = gen (ray b 1) := by
    ext l
    rw [den, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', gen_coeff,
      gen_coeff, gen_coeff]
    simp only [stair, ray, bit, Nat.mod_one, and_true]
    split_ifs <;> omega
  rw [← gen_ray b 1, ← he, mul_assoc, den_mul_inv _ (by decide), mul_one]

theorem gen_except (b j d : ℕ) (hj : 0 < j := by decide)
    (hd : b ≤ d ∧ (d-b) % j = 0 := by decide) :
    gen (exceptRay b j d) = q^b * invD j - q^d := by
  rw [← gen_ray b j hj, ← gen_point, eq_sub_iff_add_eq, ← gen_add]
  apply congrArg gen
  funext l
  by_cases he : l = d
  · subst l
    simp [point, exceptRay, ray, bit, hd]
  simp [point, exceptRay, ray, bit, he]

def rhsA : PowerSeries ℤ :=
  q^9 * invD 1 * invD 4

theorem seriesA : series A = rhsA := by
  unfold rhsA
  exact cardA.series_eq.trans (gen_stair 9)

def rhsB : PowerSeries ℤ :=
  q^8 + q^9 + q^11 + q^10 + q^11 + q^13 * invD 1 + q^12 + q^17 * invD 1 +
  (q^14 + q^15 + q^16) * invD 2 - q^18 + q^19 * invD 4 + q^21 * invD 1 * invD 4

theorem seriesB : series B = rhsB := by
  unfold rhsB
  rw [cardB.series_eq]
  unfold numB
  simp (disch := decide) only [gen_add, gen_point, gen_except, gen_ray, gen_stair]
  ring

def rhsC : PowerSeries ℤ :=
  q^18 * invD 3 + (q^11 + q^14 + q^13) * invD 1 + q^13 * invD 2 - 2*q^15

theorem seriesC : series C = rhsC := by
  unfold rhsC
  rw [cardC.series_eq]
  unfold numC
  simp (disch := decide) only [gen_add, gen_point, gen_except, gen_ray, gen_stair]
  ring

def rhsD : PowerSeries ℤ :=
  q^11 + q^17 * invD 1 + q^14 + q^18 + q^22 + q^26

theorem seriesD : series D = rhsD := by
  unfold rhsD
  rw [cardD.series_eq]
  unfold numD
  simp (disch := decide) only [gen_add, gen_point, gen_except, gen_ray, gen_stair]
  ring

def rhsE : PowerSeries ℤ :=
  q^12 * invD 6 + (q^10 + 2*q^13) * invD 1 + q^11 + q^16 * invD 1 * invD 4

theorem seriesE : series E = rhsE := by
  unfold rhsE
  rw [cardE.series_eq]
  unfold numE
  simp (disch := decide) only [gen_add, gen_point, gen_except, gen_ray, gen_stair]
  ring

def rhsF : PowerSeries ℤ :=
  q^7 * invD 1 + q^9 * invD 2

theorem seriesF : series F = rhsF := by
  unfold rhsF
  rw [cardF.series_eq]
  unfold numF
  simp (disch := decide) only [gen_add, gen_point, gen_except, gen_ray, gen_stair]

def rhsG : PowerSeries ℤ :=
  q^7 * invD 1 + 2*q^13 + q^25 + q^11 + q^19 + q^30

theorem seriesG : series G = rhsG := by
  unfold rhsG
  rw [cardG.series_eq]
  unfold numG
  simp (disch := decide) only [gen_add, gen_point, gen_except, gen_ray, gen_stair]
  ring

/-- The seven original executable tests have the seven indicated series. -/
theorem series_tests :
    series (accepted rowA) = rhsA ∧ series (accepted rowB) = rhsB ∧
    series (accepted rowC) = rhsC ∧ series (accepted rowD) = rhsD ∧
    series (accepted rowE) = rhsE ∧ series (accepted rowF) = rhsF ∧
    series (accepted rowG) = rhsG := by
  rw [accepted_A, accepted_B, accepted_C, accepted_D, accepted_E, accepted_F, accepted_G]
  exact ⟨seriesA, seriesB, seriesC, seriesD, seriesE, seriesF, seriesG⟩

/-- The row partition for the ordinary generating function of actual modality one. -/
theorem gen_rows :
    gen g = series A + series B + series C + series D + series E + series F + series G := by
  rw [show gen g = series (exactly 1) from rfl, one_eq, one_counted.series_eq,
    cardA.series_eq, cardB.series_eq, cardC.series_eq, cardD.series_eq,
    cardE.series_eq, cardF.series_eq, cardG.series_eq]
  unfold numOne
  simp only [gen_add]

/-- The formal power series in the first enumeration theorem. -/
theorem generating_function :
    gen g = rhsA + rhsB + rhsC + rhsD + rhsE + rhsF + rhsG := by
  rw [gen_rows, seriesA, seriesB, seriesC, seriesD, seriesE, seriesF, seriesG]

section

variable {l : ℕ}

theorem point_large (h : 31 ≤ l) (b : ℕ) (hb : b ≤ 30) : point b l = 0 := by
  exact if_neg (by omega : l ≠ b)

theorem ray_period (h : 31 ≤ l) (b j : ℕ) (hb : b ≤ 30) (hj : j ∣ 12) :
    ray b j (l+12) = ray b j l := by
  unfold ray
  rw [show l+12-b = l-b+12 by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hj,
    add_zero, Nat.mod_mod]
  simp only [show b ≤ l+12 by omega, show b ≤ l by omega]

theorem except_large (h : 31 ≤ l) (b j d : ℕ) (hd : d ≤ 30) :
    exceptRay b j d l = ray b j l := by
  simp [exceptRay, ray, show l ≠ d by omega]

theorem stair_shift (h : 31 ≤ l) (b : ℕ) (hb : b ≤ 30) :
    stair b (l+12) = stair b l + 3 := by
  unfold stair
  split_ifs <;> omega

theorem g_recurrence (h : 31 ≤ l) : g (l+12) = g l + 9 := by
  have ht : 31 ≤ l+12 := by omega
  rw [g_eq, g_eq]
  simp (disch := decide) only [numOne, numA, numB, numC, numD, numE, numF, numG,
    point_large h, point_large ht, except_large h, except_large ht,
    ray_period h, stair_shift h]
  omega

end

/-- Entries are indexed by length, starting at zero. -/
def firstG : List ℕ :=
  [0,0,0,0,0,0,0,2,3,5,5,11,7,14,13,12,14,18,19,20,18,22,21,22,23,25,24,26,24,27,29]

def constants : List ℕ := [20,21,14,23,12,21,22,19,12,25,14,19]
def corr (l : ℕ) := constants.getD (l % 12) 0

theorem g_initial : (List.range 31).map g = firstG := by
  rw [funext g_eq]
  decide

theorem g_sharp : g 30 = 29 ∧ g 42 = 37 ∧ g 42 ≠ g 30 + 9 := by
  rw [g_eq, g_eq]
  decide

theorem base_correction : ∀ i : Fin 12,
    4*numOne (31+i.val) = 3*(31+i.val) + corr (31+i.val) := by decide

theorem g_cutoff (N : ℕ) : (∀ l ≥ N, g (l+12) = g l + 9) ↔ 31 ≤ N := by
  refine ⟨fun h ↦ ?_, fun h l hl ↦ g_recurrence (h.trans hl)⟩
  by_contra hn
  exact g_sharp.2.2 (h 30 (by omega))

theorem g_linear (l : ℕ) (hl : 31 ≤ l) : 4*g l = 3*l + corr l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases h : l < 43
    · rw [g_eq]
      have hb := base_correction ⟨l-31, by omega⟩
      simpa only [show 31+(l-31) = l by omega] using hb
    have he : corr (l-12) = corr l := by
      unfold corr
      rw [← Nat.add_mod_right (l-12) 12, Nat.sub_add_cancel (by omega)]
    have ht := ih (l-12) (by omega) (by omega)
    have hr := g_recurrence (show 31 ≤ l-12 by omega)
    rw [Nat.sub_add_cancel (by omega : 12 ≤ l)] at hr
    rw [he] at ht
    omega

theorem corr_bound (l : ℕ) : corr l ≤ 25 := by
  have h : ∀ i : Fin 12, constants.getD i.val 0 ≤ 25 := by decide
  exact h ⟨l%12, by omega⟩

def correction (l : ℕ) : ℤ := 4 * (g l : ℤ) - 3 * l

theorem correction_eq {l : ℕ} (h : 31 ≤ l) : correction l = corr l := by
  have := g_linear l h
  unfold correction
  omega

/-- This characterizes all eventual periods, including those larger than twelve. -/
theorem g_period (t : ℕ) :
    (∃ N, ∀ l ≥ N, correction (l+t) = correction l) ↔ 12 ∣ t := by
  constructor
  · rintro ⟨N,h⟩
    let l := (N+31)*12
    have he := h l (by unfold l; omega)
    rw [correction_eq (by unfold l; omega), correction_eq (by unfold l; omega),
      Int.ofNat_inj] at he
    unfold corr at he
    have h0 : l % 12 = 0 := Nat.mul_mod_left _ _
    rw [Nat.add_mod, h0, zero_add, Nat.mod_mod] at he
    have unique : ∀ i : Fin 12, constants.getD i.val 0 = constants.getD 0 0 → i.val = 0 :=
      by decide
    exact Nat.dvd_of_mod_eq_zero (unique ⟨t%12, by omega⟩ he)
  intro ht
  refine ⟨31, fun l hl ↦ ?_⟩
  rw [correction_eq (by omega), correction_eq hl]
  unfold corr
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ht, add_zero, Nat.mod_mod]

theorem g_small {l : ℕ} (hl : l ≤ 6) : g l = 0 := by
  rw [g_eq]
  have h : ∀ i : Fin 7, numOne i.val = 0 := by decide
  exact h ⟨l, by omega⟩

theorem coeff_den (s : PowerSeries ℤ) (j l : ℕ) :
    PowerSeries.coeff ℤ l (s * den j) = PowerSeries.coeff ℤ l s -
      if j ≤ l then PowerSeries.coeff ℤ (l-j) s else 0 := by
  rw [den, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']

theorem diff_large {l : ℕ} (hl : 43 ≤ l) :
    PowerSeries.coeff ℤ l (gen g * den 12) = 9 := by
  have h := g_recurrence (show 31 ≤ l-12 by omega)
  rw [Nat.sub_add_cancel (by omega : 12 ≤ l)] at h
  rw [coeff_den, if_pos (by omega), gen_coeff, gen_coeff]
  omega

def cleared : PowerSeries ℤ := gen g * den 12 * den 1

theorem cleared_high {l : ℕ} (hl : 43 < l) : PowerSeries.coeff ℤ l cleared = 0 := by
  rw [cleared, coeff_den, if_pos (by omega), diff_large (by omega),
    diff_large (by omega), sub_self]

theorem cleared_low {l : ℕ} (hl : l < 7) : PowerSeries.coeff ℤ l cleared = 0 := by
  have low (i : ℕ) (hi : i < 7) : PowerSeries.coeff ℤ i (gen g * den 12) = 0 := by
    rw [coeff_den, if_neg (by omega), gen_coeff, g_small (by omega), Nat.cast_zero, sub_zero]
  rw [cleared, coeff_den, low l hl, low (l-1) (by omega), ite_self, sub_zero]

theorem cleared_top : PowerSeries.coeff ℤ 43 cleared = 1 := by
  rw [cleared, coeff_den, if_pos (by decide), diff_large le_rfl, coeff_den,
    if_pos (by decide), gen_coeff, gen_coeff]
  change 9 - ((g 42 : ℤ) - g 30) = 1
  rw [g_sharp.2.1, g_sharp.1]
  norm_num

/-- Clearing the recurrence denominator produces a monic polynomial of degree
43 whose support is contained in the interval from 7 to 43. -/
theorem numerator :
    ∃ P : Polynomial ℤ, (P : PowerSeries ℤ) = den 1 * den 12 * gen g ∧
      P.natDegree = 43 ∧ P.Monic ∧ P.support ⊆ Finset.Icc 7 43 := by
  let P := ∑ i ∈ Finset.Icc 7 43, Polynomial.monomial i (PowerSeries.coeff ℤ i cleared)
  have hc (n : ℕ) : P.coeff n = PowerSeries.coeff ℤ n cleared := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_Icc]
    split
    · rfl
    rename_i h
    by_cases hn : n < 7
    · exact (cleared_low hn).symm
    exact (cleared_high (by omega : 43 < n)).symm
  have hb : P.natDegree ≤ 43 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun n hn ↦ (hc n).trans (cleared_high hn)
  have ht : P.coeff 43 = 1 := (hc _).trans cleared_top
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hb (ht ▸ one_ne_zero)
  refine ⟨P, ?_, hd, ?_, ?_⟩
  · rw [show den 1 * den 12 * gen g = cleared by unfold cleared; ac_rfl]
    exact PowerSeries.ext fun n ↦ (Polynomial.coeff_coe P n).trans (hc n)
  · change P.coeff P.natDegree = 1
    rwa [hd]
  intro n hn
  have hne := Polynomial.mem_support_iff.mp hn
  rw [hc] at hne
  exact Finset.mem_Icc.mpr
    ⟨le_of_not_gt (fun h ↦ hne (cleared_low h)), le_of_not_gt (fun h ↦ hne (cleared_high h))⟩

/-- Theorem 15.1, counting functions of modality one. The coefficient at zero
vanishes, so the generating function starts at positive lengths. -/
theorem count_one :
    (gen g = series A + series B + series C + series D + series E + series F + series G) ∧
    series A = rhsA ∧ series B = rhsB ∧ series C = rhsC ∧ series D = rhsD ∧
    series E = rhsE ∧ series F = rhsF ∧ series G = rhsG ∧
    (List.range 31).map g = firstG ∧
    (∀ l ≥ 31, g (l+12) = g l + 9) ∧
    (∀ l ≥ 31, 4*g l = 3*l + corr l) ∧
    (∀ t, (∃ N, ∀ l ≥ N, correction (l+t) = correction l) ↔ 12 ∣ t) ∧
    (∀ N, (∀ l ≥ N, g (l+12) = g l + 9) ↔ 31 ≤ N) ∧
    g 30 = 29 ∧ g 42 = 37 ∧ g 42 ≠ g 30 + 9 :=
  ⟨gen_rows, seriesA, seriesB, seriesC, seriesD, seriesE, seriesF, seriesG,
    g_initial, fun _ h ↦ g_recurrence h, g_linear, g_period, g_cutoff, g_sharp⟩

end HilbertModality.Counts
