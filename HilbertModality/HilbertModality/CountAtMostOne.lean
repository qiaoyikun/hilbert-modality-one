import HilbertModality.CountFinite
import HilbertModality.CountOne

/-!
# The exact threshold count

Removing the two number-theoretic terms leaves an affine expression with a
periodic correction. The small table is derived from an exhaustive box for
Pascal pairs, with the box bound proved before evaluation.
-/
noncomputable section
namespace HilbertModality.Counts

def mainTerm (l : ℕ) := 2*l + 8 + bit (Odd l) + bit (3 ∣ l)
def formula (l : ℕ) := mainTerm l + ordered l + Q l

theorem plain_large {l : ℕ} (hl : 31 ≤ l) :
    plain l = l + 5 + (l-3)/4 + bit (l%2 = 0 ∧ l%6 ≠ 0) := by
  unfold plain
  simp (disch := decide) only [point_large hl]
  simp only [trivialCount, num4, num10, ray, Nat.mod_one, and_true,
    show 2 ≤ l by omega, show 3 ≤ l by omega, show 5 ≤ l by omega, show 6 ≤ l by omega,
    show 7 ≤ l by omega, show 8 ≤ l by omega, show 12 ≤ l by omega, true_and]
  simp only [bit]
  split_ifs <;> omega

theorem square_large {l : ℕ} (hl : 9 ≤ l) : squareCount l = Q l := by
  simp only [squareCount, hl, true_and, Q, bit]
  split_ifs <;> omega

theorem plain_shift {l : ℕ} (hl : 31 ≤ l) : plain (l+12) = plain l + 15 := by
  rw [plain_large (by omega), plain_large hl]
  rw [show (l+12)%2 = l%2 by omega, show (l+12)%6 = l%6 by omega]
  omega

theorem mainTerm_shift (l : ℕ) : mainTerm (l+12) = mainTerm l + 24 := by
  simp only [mainTerm, bit, Nat.odd_iff]
  split_ifs <;> omega

theorem base_main : ∀ i : Fin 12,
    plain (31+i.val) + numOne (31+i.val) = mainTerm (31+i.val) := by decide

theorem combine (l : ℕ) (hl : 31 ≤ l) : plain l + g l = mainTerm l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases h : l < 43
    · rw [g_eq]
      have hb := base_main ⟨l-31, by omega⟩
      simpa only [show 31+(l-31) = l by omega] using hb
    have hsub : 31 ≤ l-12 := by omega
    have hi := ih (l-12) (by omega) hsub
    have ht := plain_shift hsub
    have hu := g_recurrence hsub
    have hv := mainTerm_shift (l-12)
    rw [Nat.sub_add_cancel (by omega : 12 ≤ l)] at ht hu hv
    omega

theorem a_formula {l : ℕ} (hl : 31 ≤ l) : a l = formula l := by
  rw [a_eq, f_eq, numFinite, square_large (by omega), formula, ← combine _ hl]
  ac_rfl

/-- A small box is exhaustive below the first value with an index seven. -/
def smallOrdered (l : ℕ) :=
  (((Finset.Icc 2 6) ×ˢ (Finset.Icc 2 6)).filter fun p : Pair ↦ weight p = l).card

theorem small_ordered {l : ℕ} (hl : l < 36) : ordered l = smallOrdered l := by
  unfold ordered smallOrdered
  rw [← Set.ncard_coe_Finset]
  congr 1
  ext ⟨n,e⟩
  simp only [pairs, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, weight]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.1.1.1, h.1.2.1, h.2⟩⟩
  have bound (k j : ℕ) (hj : 2 ≤ j) (hkj : pascal k j = l) : k ≤ 6 := by
    by_contra! hk
    have h₁ : 36 ≤ pascal k 2 := (pascal_left (by decide : 0 < 2)).monotone hk
    exact (not_le_of_gt hl) (h₁.trans ((pascal_mono k hj).trans_eq hkj))
  exact ⟨⟨⟨h.1, bound n e h.2.1 h.2.2⟩,
    ⟨h.2.1, bound e n h.1 ((pascal_symm _ _).trans h.2.2)⟩⟩, h.2.2⟩

def smallTotal (l : ℕ) := plain l + smallOrdered l + squareCount l + numOne l

theorem small_total {l : ℕ} (hl : l < 36) : a l = smallTotal l := by
  rw [a_eq, f_eq, g_eq, numFinite, small_ordered hl]
  rfl

def firstA : List ℕ :=
  [0,1,1,2,3,5,8,12,16,19,22,26,27,34,36,38,40,43,45,48,50,54,53,55,57,60,61,65,66,67,70]

theorem a_initial : (List.range 31).map a = firstA := by
  have he : (List.range 31).map a = (List.range 31).map smallTotal := by
    apply List.map_congr_left
    intro l hl
    exact small_total ((List.mem_range.mp hl).trans (by decide))
  rw [he]
  decide

theorem a_sharp : a 30 = 70 ∧ formula 30 = 69 := by
  rw [small_total (by decide : 30 < 36), formula, small_ordered (by decide : 30 < 36)]
  decide

theorem a_cutoff (N : ℕ) : (∀ l ≥ N, a l = formula l) ↔ 31 ≤ N := by
  refine ⟨fun h ↦ ?_, fun _ l hl ↦ a_formula (by omega)⟩
  by_contra hn
  have he := h 30 (by omega)
  rw [a_sharp.1, a_sharp.2] at he
  contradiction

theorem length35 : ordered 35 = 2 ∧ Q 35 = 1 ∧ g 35 = 31 ∧ a 35 = 82 ∧ f 35 = 51 := by
  rw [small_total (by decide : 35 < 36), g_eq, f_eq, numFinite,
    small_ordered (by decide : 35 < 36)]
  decide

/-- Theorem 15.2, counting functions of modality at most one.
The two coordinates of a Pascal pair are ordered.
The constant coefficient of the displayed table is zero. -/
theorem count_at_most_one :
    (∀ l, a l = f l + g l) ∧
    (List.range 31).map a = firstA ∧
    (∀ l ≥ 31, a l = 2*l + 8 + bit (Odd l) + bit (3 ∣ l) + ordered l + Q l) ∧
    (∀ l, Q l = 1 ↔ IsSquare (8*l + 9)) ∧
    (∀ N, (∀ l ≥ N, a l = formula l) ↔ 31 ≤ N) ∧
    a 30 = 70 ∧ formula 30 = 69 :=
  ⟨a_eq, a_initial, fun _ h ↦ a_formula h, Q_square, a_cutoff, a_sharp⟩

end HilbertModality.Counts
