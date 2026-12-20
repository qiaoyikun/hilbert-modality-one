import HilbertModality.Laws
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Tauto

/-!
# Counting distinct Hilbert functions

The counting lemmas keep the finiteness proof with the cardinality. Injectivity handles
indices within one family, and values of a tag distinguish different families.
-/
noncomputable section
namespace HilbertModality.Counts

abbrev Pair := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ

section

/-- A cardinality statement includes finiteness, even for a zero answer. -/
structure Size {α : Type} (S : Set α) (n : ℕ) : Prop where
  finite : S.Finite
  card : S.ncard = n

variable {α β : Type} {S T : Set α} {m n : ℕ}

theorem Size.union (h : Size S m) (k : Size T n) (hd : Disjoint S T) :
    Size (S ∪ T) (m+n) :=
  ⟨h.finite.union k.finite, by rw [Set.ncard_union_eq hd h.finite k.finite, h.card, k.card]⟩

theorem Size.change (h : Size S m) (hs : ∀ x, x ∈ S ↔ x ∈ T) (hn : m = n) :
    Size T n := (Set.ext hs) ▸ hn ▸ h

theorem Size.image (h : Size S m) (u : α → β) (hi : Set.InjOn u S) :
    Size (u '' S) m :=
  ⟨h.finite.image u, (Set.ncard_image_of_injOn hi).trans h.card⟩

theorem Size.cut (p : α → Prop) (h : Size {x | x ∈ S ∧ p x} m)
    (k : Size {x | x ∈ S ∧ ¬p x} n) : Size S (m+n) := by
  apply (h.union k (Set.disjoint_left.mpr fun _ u v ↦ v.2 u.2)).change _ rfl
  intro x
  simp only [Set.mem_union, Set.mem_setOf_eq]
  tauto

/-- Indicator, with values in the natural numbers. -/
def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

theorem Size.test (P : Prop) [Decidable P] (z : α)
    (hp : ∀ x, x ∈ S ↔ P ∧ x = z) : Size S (bit P) := by
  by_cases h : P
  · have he : S = {z} := Set.ext fun x ↦ by simp [hp, h]
    rw [he, bit, if_pos h]
    exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩
  have he : S = ∅ := Set.ext fun x ↦ by simp [hp, h]
  rw [he, bit, if_neg h]
  exact ⟨Set.finite_empty, Set.ncard_empty _⟩

theorem Size.interval (a b : ℕ) (u : ℕ → α) (v : α → ℕ)
    (hin : ∀ i, a ≤ i → i ≤ b → u i ∈ S ∧ v (u i) = i)
    (hout : ∀ x ∈ S, a ≤ v x ∧ v x ≤ b ∧ u (v x) = x)
    (hn : b+1-a = n) : Size S n := by
  have hs : Size (Set.Icc a b) (b+1-a) := by
    refine ⟨Set.finite_Icc _ _, ?_⟩
    rw [← Finset.coe_Icc, Set.ncard_coe_Finset, Nat.card_Icc]
  have hi : Set.InjOn u (Set.Icc a b) := by
    intro i hi j hj he
    exact (hin i hi.1 hi.2).2.symm.trans ((congrArg v he).trans (hin j hj.1 hj.2).2)
  apply (hs.image u hi).change _ hn
  intro x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (hin i hi.1 hi.2).1
  intro hx
  obtain ⟨hi, hj, he⟩ := hout x hx
  exact ⟨v x, ⟨hi, hj⟩, he⟩

end

section

/-- The weight of a Hilbert function is the sum of its entries. -/
def atLength {α : Type} (P : Set α) (w : α → ℕ) (l : ℕ) := {x | x ∈ P ∧ w x = l}

def fiber (P : Set HF) (l : ℕ) := atLength P List.sum l

/-- A family has an exact count at each length and occupies a specified interval
of values of a distinguishing function. This certifies disjointness when adding rows. -/
structure Counted (tag : HF → ℕ) (a b : ℕ) (P : Set HF) (N : ℕ → ℕ) : Prop where
  size : ∀ l, Size (fiber P l) (N l)
  band : ∀ H ∈ P, a ≤ tag H ∧ tag H ≤ b

variable {tag : HF → ℕ} {a b c d : ℕ} {P Q : Set HF} {N K : ℕ → ℕ}

theorem Counted.join (h : Counted tag a b P N) (k : Counted tag c d Q K)
    (sep : b < c := by decide) (hl : a ≤ b := by decide) (hr : c ≤ d := by decide) :
    Counted tag a d (P ∪ Q) (fun l ↦ N l + K l) := by
  constructor
  · intro l
    have hd : Disjoint (fiber P l) (fiber Q l) := by
      apply Set.disjoint_left.mpr
      intro H hp hq
      exact (not_le_of_gt sep) ((k.band H hq.1).1.trans (h.band H hp.1).2)
    apply ((h.size l).union (k.size l) hd).change _ rfl
    intro H
    simp only [fiber, atLength, Set.mem_setOf_eq, Set.mem_union, or_and_right]
  intro H hH
  rcases hH with hp | hq
  · have := h.band H hp
    exact ⟨this.1, this.2.trans (by omega)⟩
  have := k.band H hq
  exact ⟨le_trans (by omega) this.1, this.2⟩

end

/-- Sets of distinct admissible functions with the indicated intrinsic modality. -/
def exactly (r : ℕ) : Set HF := {H | Admissible H ∧ ModalityExactly H r}

def atMostOne : Set HF := {H | Admissible H ∧ ModalityAtMost H 1}

/-- Number of admissible functions of length l and modality one. -/
def g (l : ℕ) := (fiber (exactly 1) l).ncard

/-- Number of admissible functions of length l and modality zero. -/
def f (l : ℕ) := (fiber (exactly 0) l).ncard

/-- Number of admissible functions of length l and modality at most one. -/
def a (l : ℕ) := (fiber atMostOne l).ncard

section

variable {tag : HF → ℕ} {i : ℕ} {N : ℕ → ℕ} {α : Type} {D : Set α} {u : α → HF}

theorem Counted.param (w : α → ℕ)
    (hsize : ∀ l, Size (atLength D w l) (N l))
    (hw : ∀ r ∈ D, (u r).sum = w r)
    (hinj : Set.InjOn u D) (ht : ∀ r ∈ D, tag (u r) = i) :
    Counted tag i i (u '' D) N := by
  constructor
  · intro l
    have hi : Set.InjOn u (atLength D w l) := hinj.mono fun _ h ↦ h.1
    apply ((hsize l).image u hi).change _ rfl
    intro H
    constructor
    · rintro ⟨r, ⟨hr, he⟩, rfl⟩
      exact ⟨⟨r, hr, rfl⟩, (hw _ hr).trans he⟩
    rintro ⟨⟨r, hr, rfl⟩, he⟩
    exact ⟨r, ⟨hr, (hw _ hr).symm.trans he⟩, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  simp [ht r hr]

def point (a l : ℕ) : ℕ := bit (l = a)

def ray (a j l : ℕ) : ℕ := bit (a ≤ l ∧ (l-a) % j = 0)

def stair (a l : ℕ) : ℕ := if a ≤ l then (l-a)/4 + 1 else 0

theorem Counted.fixed (H : HF) (a : ℕ) (hs : H.sum = a := by decide)
    (ht : tag H = i := by decide) : Counted tag i i {H} (point a) := by
  constructor
  · intro l
    apply Size.test (l = a) H
    intro x
    change x ∈ ({H} : Set HF) ∧ x.sum = l ↔ l = a ∧ x = H
    rw [Set.mem_singleton_iff, and_comm (a := l = a)]
    exact and_congr_right fun h ↦ by rw [h, hs, eq_comm]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx, ht]
  exact ⟨le_rfl, le_rfl⟩

theorem Counted.congr {a b : ℕ} {P : Set HF} {K : ℕ → ℕ}
    (h : Counted tag a b P N) (he : ∀ l, N l = K l) : Counted tag a b P K :=
  funext he ▸ h

@[simp] theorem sum_block (a s : ℕ) : (block a s).sum = a*s := by
  simp [block, List.sum_replicate, mul_comm]

theorem inj_of_decode {β : Type} {f : α → β} (read : β → α)
    (h : ∀ x ∈ D, read (f x) = x) : Set.InjOn f D := by
  intro x hx y hy he
  rw [← h x hx, he, h y hy]

end

def tailOf (H : HF) (s : ℕ) : HF := H ++ block 1 s

theorem countTail {tag : HF → ℕ} {i : ℕ} {H : HF} {D : Set ℕ} {a : ℕ} (b : ℕ)
    (hd : ∀ s, s ∈ D ↔ b ≤ s) (hs : H.sum + b = a)
    (ht : ∀ s ∈ D, tag (tailOf H s) = i) :
    Counted tag i i (tailOf H '' D) (ray a 1) := by
  refine Counted.param (fun s ↦ H.sum + s) ?_ ?_ ?_ ht
  · intro l
    refine Size.test _ (l-H.sum) ?_
    intro s
    simp only [atLength, Set.mem_setOf_eq, hd, Nat.mod_one, and_true]
    omega
  · intro s _
    simp [tailOf]
  apply inj_of_decode (fun L ↦ L.length - H.length)
  intro s _
  simp [tailOf, block]

end HilbertModality.Counts
