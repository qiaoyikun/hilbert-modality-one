import HilbertModality.CountFamilies
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Pascal pairs and the square correction

The two indices are ordered. The map from positive pairs to row and column
accounts for the boundary occurrences of an integer in Pascal's triangle.
For one missing quadric we use the exact identity 8ℓ + 9 = (2n + 3)².
-/
noncomputable section
namespace HilbertModality.Counts

/-- The value in Pascal's triangle at row n + e and column e. -/
def pascal (n e : ℕ) := (n+e).choose e

theorem pascal_symm (n e : ℕ) : pascal n e = pascal e n := by
  unfold pascal
  rw [← Nat.choose_symm_add, add_comm n e]

theorem pascal_left {e : ℕ} (he : 0 < e) : StrictMono (fun n ↦ pascal n e) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (n+e).choose e < (n+1+e).choose e
  rw [show n+1+e = n+e+1 by omega, Nat.choose_succ_left _ _ he]
  have := Nat.choose_pos (show e-1 ≤ n+e by omega)
  omega

theorem pascal_right {n : ℕ} (hn : 0 < n) : StrictMono (pascal n) := by
  intro i j h
  rw [pascal_symm n i, pascal_symm n j]
  exact pascal_left hn h

theorem pascal_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) : pascal n i ≤ pascal n j := by
  rw [pascal_symm n i, pascal_symm n j]
  exact Nat.choose_le_choose _ (Nat.add_le_add_right hij n)

@[simp] theorem pascal_one (n : ℕ) : pascal n 1 = n+1 := Nat.choose_one_right _

@[simp] theorem one_pascal (n : ℕ) : pascal 1 n = n+1 := by
  rw [pascal_symm, pascal_one]

theorem pascal_bound (n : ℕ) {e : ℕ} (he : 1 ≤ e) : n+1 ≤ pascal n e := by
  simpa using pascal_mono n he

def pairs (l : ℕ) : Set Pair := {p | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ pascal p.1 p.2 = l}

/-- Ordered pairs with both indices at least two, denoted B(l) in the paper. -/
def ordered (l : ℕ) := (pairs l).ncard

theorem pairs_finite (l : ℕ) : (pairs l).Finite := by
  apply ((Set.finite_Icc 2 l).prod (Set.finite_Icc 2 l)).subset
  rintro ⟨n,e⟩ ⟨hn, he, h⟩
  change 2 ≤ n at hn
  change 2 ≤ e at he
  change pascal n e = l at h
  have h₁ := pascal_bound n (by omega : 1 ≤ e)
  have h₂ := pascal_bound e (by omega : 1 ≤ n)
  rw [pascal_symm] at h₂
  exact ⟨⟨hn, by change n ≤ l; omega⟩, ⟨he, by change e ≤ l; omega⟩⟩

def fullDomain : Set Pair := {p | 1 ≤ p.1 ∧ 1 ≤ p.2}
def weight (p : Pair) := pascal p.1 p.2
def trivialCount (l : ℕ) := bit (2 ≤ l) + bit (3 ≤ l)

theorem full_size (l : ℕ) : Size (atLength fullDomain weight l) (ordered l + trivialCount l) := by
  refine Size.cut (fun p ↦ 2 ≤ p.1 ∧ 2 ≤ p.2) ?_ ?_
  · have h : Size (pairs l) (ordered l) := ⟨pairs_finite l, rfl⟩
    apply h.change _ rfl
    rintro ⟨n,e⟩
    simp only [atLength, fullDomain, pairs, weight, Set.mem_setOf_eq]
    omega
  refine Size.cut (fun p ↦ p.1 = 1) ?_ ?_
  · refine Size.test _ (1,l-1) ?_
    rintro ⟨n,e⟩
    simp only [atLength, fullDomain, weight, Set.mem_setOf_eq, Prod.mk.injEq]
    by_cases h : n = 1
    · subst n
      rw [one_pascal]
      omega
    omega
  refine Size.test _ (l-1,1) ?_
  rintro ⟨n,e⟩
  simp only [atLength, fullDomain, weight, Set.mem_setOf_eq, Prod.mk.injEq]
  by_cases h : e = 1
  · subst e
    rw [pascal_one]
    omega
  omega

/-- Positions in Pascal's triangle, specified by row and column. -/
def positions (l : ℕ) : Set Pair :=
  {p | p.2 ≤ p.1 ∧ p.1.choose p.2 = l}

def M (l : ℕ) := (positions l).ncard

theorem positions_count {l : ℕ} (hl : 2 ≤ l) :
    Size (positions l) (ordered l + trivialCount l) := by
  let u : Pair → Pair := fun p ↦ (p.1+p.2,p.2)
  have hi : Function.Injective u := by
    rintro ⟨n,e⟩ ⟨m,k⟩ he
    simp only [u, Prod.mk.injEq] at *
    omega
  apply ((full_size l).image u hi.injOn).change _ rfl
  rintro ⟨r,e⟩
  constructor
  · rintro ⟨⟨n,k⟩, h, he⟩
    simp only [u, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨Nat.le_add_left _ _, h.2⟩
  rintro ⟨h₁,h₂⟩
  change e ≤ r at h₁
  change r.choose e = l at h₂
  have hp : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.choose_zero_right] at h₂
    omega
  have hr : e < r := by
    by_contra! h
    rw [le_antisymm h h₁, Nat.choose_self] at h₂
    omega
  refine ⟨(r-e,e), ⟨⟨by change 1 ≤ r-e; omega, hp⟩, ?_⟩, ?_⟩
  · simpa [weight, pascal, Nat.sub_add_cancel h₁]
  simp [u, Nat.sub_add_cancel h₁]

theorem M_eq {l : ℕ} (hl : 3 ≤ l) : M l = ordered l + 2 := by
  rw [M, (positions_count (by omega : 2 ≤ l)).card]
  simp [trivialCount, bit, hl, show 2 ≤ l by omega]

/-- The manuscript's square indicator, evaluated by the natural square root. -/
def Q (l : ℕ) := bit ((8*l+9).sqrt * (8*l+9).sqrt = 8*l+9)

theorem Q_square (l : ℕ) : Q l = 1 ↔ IsSquare (8*l+9) := by
  unfold Q bit
  split
  · rename_i h
    exact iff_of_true rfl ⟨_, h.symm⟩
  rename_i h
  refine iff_of_false (by decide) ?_
  rintro ⟨r, he⟩
  exact h (by rw [he, Nat.sqrt_eq])

theorem double_pascal (n : ℕ) : 2 * pascal n 2 = (n+2)*(n+1) := by
  have ht := Nat.choose_succ_right_eq (n+2) 1
  rw [Nat.choose_one_right, show n+2-1 = n+1 by omega] at ht
  rw [mul_comm]
  exact ht

def missing (n : ℕ) := pascal n 2 - 1

theorem missing_square (n : ℕ) : 8 * missing n + 9 = (2*n+3)*(2*n+3) := by
  have h := pascal_bound n (show 1 ≤ 2 by decide)
  have hs : missing n + 1 = pascal n 2 := Nat.sub_add_cancel (by omega)
  have ht := double_pascal n
  rw [← hs] at ht
  nlinarith

theorem missing_size (l : ℕ) :
    Size (atLength (Set.Ici 3) missing l) (bit (9 ≤ l ∧ Q l = 1)) := by
  let r := (8*l+9).sqrt
  apply Size.test _ ((r-3)/2)
  intro n
  constructor
  · rintro ⟨hn, rfl⟩
    change 3 ≤ n at hn
    have h₀ := pascal_left (show 0 < 2 by decide) |>.monotone hn
    have hl : 9 ≤ missing n := Nat.sub_le_sub_right h₀ 1
    have he : r = 2*n+3 := by unfold r; rw [missing_square, Nat.sqrt_eq]
    exact ⟨⟨hl, (Q_square _).mpr ⟨_, missing_square n⟩⟩, by omega⟩
  rintro ⟨⟨hl, hq⟩, rfl⟩
  have hr : r*r = 8*l+9 := by
    obtain ⟨k,hk⟩ := (Q_square l).mp hq
    unfold r
    rw [hk, Nat.sqrt_eq]
  have ho := (Nat.odd_mul.mp (show Odd (r*r) by rw [hr]; exact Nat.odd_iff.mpr (by omega))).1
  have hlo : 9 ≤ r := by nlinarith
  have he : 2*((r-3)/2)+3 = r := by rw [Nat.odd_iff] at ho; omega
  have ht := missing_square ((r-3)/2)
  rw [he, hr] at ht
  exact ⟨show 3 ≤ (r-3)/2 by omega, by omega⟩

end HilbertModality.Counts
