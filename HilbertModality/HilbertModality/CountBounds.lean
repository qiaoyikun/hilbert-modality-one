import HilbertModality.CountAtMostOne
import Mathlib.Data.Nat.Log

/-!
# Bounds on Pascal occurrences and on the exceptional set

We use two encodings. At a fixed value, the smaller index and the orientation
determine the ordered pair. For all values up to X, encode the smaller index in
a power of two and a parity bit. Doubling up to the diagonal bounds the second
coordinate of the latter code by the square root of 8X + 9.
-/
noncomputable section
namespace HilbertModality.Counts

/-- With the larger coordinate fixed, the binomial coefficient at least doubles
at each step until the diagonal. -/
theorem twice {k j : ℕ} (hj : j+1 ≤ k) : 2 * pascal k j ≤ pascal k (j+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  calc
    2 * pascal k j * (j+1) = (2*(j+1)) * pascal k j := by ring
    _ ≤ (k+j+1) * pascal k j := Nat.mul_le_mul_right _ (by omega)
    _ = pascal k (j+1) * (j+1) := by
      unfold pascal
      rw [← add_assoc k j 1]
      exact Nat.succ_mul_choose_eq _ _

theorem pascal_growth (k j t : ℕ) (h : j+t ≤ k) :
    2^t * pascal k j ≤ pascal k (j+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, ← add_assoc j t 1]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (twice h)

theorem pascal_exp {j k : ℕ} (h : j ≤ k) : 2^j ≤ pascal k j := by
  simpa [pascal] using pascal_growth k 0 j (by omega)

theorem pascal_log {j k l : ℕ} (h : j ≤ k) (he : pascal k j = l) :
    j ≤ Nat.log 2 l :=
  Nat.le_log_of_pow_le (by decide) ((pascal_exp h).trans_eq he)

theorem icc_card (a b : ℕ) : (Set.Icc a b).ncard = b+1-a := by
  rw [← Finset.coe_Icc, Set.ncard_coe_Finset, Nat.card_Icc]

def columnKey (p : Pair) : Pair :=
  if p.1 ≤ p.2 then (0,p.1) else (1,p.2)

theorem column_mem {l : ℕ} (p : Pair) (h : p ∈ pairs l) :
    columnKey p ∈ Set.Icc 0 1 ×ˢ Set.Icc 1 (Nat.log 2 l) := by
  obtain ⟨hn, he, hv⟩ := h
  unfold columnKey
  split
  · rename_i h
    exact ⟨⟨le_rfl, Nat.zero_le 1⟩, ⟨le_trans (by decide : 1 ≤ 2) hn,
      pascal_log h ((pascal_symm _ _).trans hv)⟩⟩
  rename_i h
  exact ⟨⟨Nat.zero_le 1, le_rfl⟩, ⟨le_trans (by decide : 1 ≤ 2) he,
    pascal_log (le_of_not_ge h) hv⟩⟩

theorem column_inj (l : ℕ) : Set.InjOn columnKey (pairs l) := by
  rintro ⟨n,e⟩ hn ⟨m,k⟩ hm heq
  simp only [pairs, Set.mem_setOf_eq] at hn hm
  have he := hn.2.2.trans hm.2.2.symm
  simp only [columnKey] at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq, true_and] at heq
  · subst m
    exact Prod.ext rfl ((pascal_right (by omega : 0 < n)).injective he)
  · omega
  · omega
  subst k
  exact Prod.ext ((pascal_left (by omega : 0 < e)).injective he) rfl

theorem ordered_log (l : ℕ) : ordered l ≤ 2 * Nat.log 2 l := by
  have h := Set.ncard_le_ncard_of_injOn columnKey (column_mem (l := l)) (column_inj l)
    ((Set.finite_Icc 0 1).prod (Set.finite_Icc 1 (Nat.log 2 l)))
  rw [Set.ncard_prod, icc_card, icc_card, Nat.add_sub_cancel] at h
  exact h

/-- Only one orientation of a pair is needed for the exceptional support. -/
def half (X : ℕ) : Set Pair :=
  {p | 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ pascal p.2 p.1 ≤ X}

/-- Uniqueness of the power of two and odd part, in the form used below. -/
theorem odd_power {k m r s : ℕ}
    (h : (2*k+1)*2^r = (2*m+1)*2^s) : r = s ∧ k = m := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero => simp only [pow_zero, mul_one] at h; omega
    | succ s => rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h; omega
  | succ r ih =>
    cases s with
    | zero => rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h; omega
    | succ s =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      have := ih (s := s) (by omega)
      omega

/-- Encode the smaller coordinate in a parity bit and a power of two. -/
def sparseKey (p : Pair) : Pair :=
  ((p.1-2)%2, (2*p.2+1) * 2^((p.1-2)/2))

theorem sparse_inj (X : ℕ) : Set.InjOn sparseKey (half X) := by
  rintro ⟨j,k⟩ h ⟨i,m⟩ h' he
  simp only [sparseKey, Prod.mk.injEq] at he ⊢
  have ht := odd_power he.2
  have hj : 2 ≤ j := h.1
  have hi : 2 ≤ i := h'.1
  omega

theorem sparse_bound {j k X : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) (hv : pascal k j ≤ X) :
    (2*k+1) * 2^((j-2)/2) ≤ (8*X+9).sqrt := by
  have hg : 2^(j-2) * pascal k 2 ≤ X := by
    have ht := pascal_growth k 2 (j-2) (by omega)
    rw [Nat.add_sub_of_le hj] at ht
    exact ht.trans hv
  have he : (2*k+1)^2 ≤ 8 * pascal k 2 := by nlinarith [double_pascal k]
  apply Nat.le_sqrt.mpr
  rw [← sq, mul_pow, ← pow_mul]
  calc
    _ ≤ 8 * pascal k 2 * 2^(j-2) :=
      Nat.mul_le_mul he (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 8 * (2^(j-2) * pascal k 2) := by ring
    _ ≤ 8*X + 9 := by omega

def box (X : ℕ) := Set.Icc 0 1 ×ˢ Set.Icc 0 (8*X+9).sqrt

theorem box_finite (X : ℕ) : (box X).Finite :=
  (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

theorem sparse_maps (X : ℕ) : Set.MapsTo sparseKey (half X) (box X) := by
  rintro ⟨j,k⟩ ⟨hj,hk,hv⟩
  exact ⟨⟨Nat.zero_le _, show (j-2)%2 ≤ 1 by omega⟩,
    ⟨Nat.zero_le _, sparse_bound hj hk hv⟩⟩

theorem half_finite (X : ℕ) : (half X).Finite :=
  Set.Finite.of_injOn (sparse_maps X) (sparse_inj X) (box_finite X)

theorem half_card (X : ℕ) : (half X).ncard ≤ 2 * ((8*X+9).sqrt+1) := by
  have h := Set.ncard_le_ncard_of_injOn sparseKey (sparse_maps X) (sparse_inj X)
    (box_finite X)
  rw [box, Set.ncard_prod, icc_card, icc_card] at h
  exact h

def squares (X : ℕ) : Set ℕ := {l | l ≤ X ∧ Q l = 1}

theorem squares_finite (X : ℕ) : (squares X).Finite :=
  (Set.finite_Iic X).subset fun _ h ↦ h.1

theorem squares_card (X : ℕ) : (squares X).ncard ≤ (8*X+9).sqrt+1 := by
  have root (l : ℕ) (hl : l ∈ squares X) :
      (8*l+9).sqrt * (8*l+9).sqrt = 8*l+9 := by
    obtain ⟨r,h⟩ := (Q_square l).mp hl.2
    rw [h, Nat.sqrt_eq]
  have hm : Set.MapsTo (fun l ↦ (8*l+9).sqrt) (squares X) (Set.Icc 0 (8*X+9).sqrt) := by
    intro l hl
    exact ⟨Nat.zero_le _, Nat.sqrt_le_sqrt (by have := hl.1; omega)⟩
  have hi : Set.InjOn (fun l ↦ (8*l+9).sqrt) (squares X) := by
    intro l hl m hm he
    have h := root l hl
    change (8*l+9).sqrt = (8*m+9).sqrt at he
    rw [he, root m hm] at h
    omega
  have ht := Set.ncard_le_ncard_of_injOn _ hm hi (Set.finite_Icc _ _)
  rw [icc_card] at ht
  exact ht

/-- Lengths up to X where the simpler affine and periodic formula is false. -/
def exceptions (X : ℕ) : Set ℕ := {l | 1 ≤ l ∧ l ≤ X ∧ a l ≠ mainTerm l}

theorem exceptions_finite (X : ℕ) : (exceptions X).Finite :=
  (Set.finite_Iic X).subset fun _ h ↦ h.2.1

theorem Q_le (l : ℕ) : Q l ≤ 1 := by
  unfold Q bit
  split <;> decide

theorem support (X : ℕ) :
    exceptions X ⊆ Set.Icc 1 30 ∪ weight '' half X ∪ squares X := by
  rintro l ⟨hl,hX,hne⟩
  by_cases h : l ≤ 30
  · exact .inl (.inl ⟨hl,h⟩)
  by_cases hq : Q l = 1
  · exact .inr ⟨hX,hq⟩
  have hp : 0 < ordered l := by
    have h₁ := Q_le l
    have h₂ := a_formula (show 31 ≤ l by omega)
    unfold formula at h₂
    omega
  obtain ⟨⟨n,e⟩,hpair⟩ := (Set.ncard_pos (pairs_finite l)).mp hp
  obtain ⟨hn, he, hv⟩ := show 2 ≤ n ∧ 2 ≤ e ∧ pascal n e = l from hpair
  left
  right
  by_cases hne' : n ≤ e
  · exact ⟨(n,e), ⟨hn,hne', (pascal_symm _ _).trans_le (hv.trans_le hX)⟩, hv⟩
  exact ⟨(e,n), ⟨he, le_of_not_ge hne', hv.trans_le hX⟩, (pascal_symm _ _).trans hv⟩

/-- Explicit support bound, valid also before the cutoff. -/
theorem exceptional_bound (X : ℕ) :
    (exceptions X).ncard ≤ 33 + 3 * (8*X+9).sqrt := by
  let T := weight '' half X
  have ht : T.Finite := (half_finite X).image _
  have ht' : T.ncard ≤ (half X).ncard := Set.ncard_image_le (half_finite X)
  have h := Set.ncard_le_ncard (support X)
    (((Set.finite_Icc _ _).union ht).union (squares_finite X))
  change (exceptions X).ncard ≤ (Set.Icc 1 30 ∪ T ∪ squares X).ncard at h
  have hu := Set.ncard_union_le (Set.Icc 1 30 ∪ T) (squares X)
  have hv := Set.ncard_union_le (Set.Icc 1 30) T
  rw [icc_card] at hv
  have hs := squares_card X
  have hb := half_card X
  omega

end HilbertModality.Counts
