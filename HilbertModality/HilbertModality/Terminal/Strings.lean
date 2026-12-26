import HilbertModality.Terminal.Images

section SecondEquation

/-!
# A second-order symmetric equation and its recurrence along two chains
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

structure System (A : Module.End ℂ V) (P Q : Bilin V) : Prop where
  swapP : ∀ x y, P x y = P y x
  swapQ : ∀ x y, Q x y = Q y x
  first : ∀ x y, P (A x) y + P x (A y) = Q x y
  second : ∀ x y, Q (A x) y + Q x (A y) = 0

def term (A : Module.End ℂ V) (a : ℂ) (x : V) (i : ℕ) := (factor A a ^ i) x

@[simp] theorem term_zero (A : Module.End ℂ V) (a : ℂ) (x : V) : term A a x 0 = x := rfl

theorem term_succ (A : Module.End ℂ V) (a : ℂ) (x : V) (i : ℕ) :
    term A a x (i+1) = factor A a (term A a x i) := by
  rw [term,pow_succ',Module.End.mul_apply]
  rfl

theorem term_shift (A : Module.End ℂ V) (a : ℂ) (x : V) (i : ℕ) :
    term A a (factor A a x) i = term A a x (i+1) := by
  rw [term,term,pow_succ,Module.End.mul_apply]

theorem term_end {m j : ℕ} (h : term A a x m = 0) (hj : m ≤ j) : term A a x j = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm,term,pow_add,Module.End.mul_apply,show (factor A a ^ m) x = 0 from h,map_zero]

variable (E : System A P Q)
include E

theorem System.shiftP (a b : ℂ) (x y : V) :
    P (factor A a x) y + P x (factor A b y) = Q x y - (a+b)*P x y := by
  simp only [factor_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination E.first x y

theorem System.shiftQ (a b : ℂ) (x y : V) :
    Q (factor A a x) y + Q x (factor A b y) = -(a+b)*Q x y := by
  simp only [factor_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination E.second x y

theorem System.oppositeP (h : a+b = 0) (x y : V) :
    P (factor A a x) y + P x (factor A b y) = Q x y := by
  simpa [h] using E.shiftP a b x y

theorem System.oppositeQ (h : a+b = 0) (x y : V) :
    Q (factor A a x) y = -Q x (factor A b y) :=
  eq_neg_of_add_eq_zero_left (by simpa [h] using E.shiftQ a b x y)

theorem System.boundary (h : a+b = 0) (hp : ∀ i, P (term A a x i) y = 0) (j : ℕ) :
    P x (term A b y (j+1)) = ((j:ℂ)+1)*Q x (term A b y j) := by
  induction j generalizing x with
  | zero =>
    have he := E.oppositeP h x y
    have ht : P (factor A a x) y = 0 := hp 1
    simpa [term_succ,ht] using he
  | succ j ih =>
    have hr : ∀ i, P (term A a (factor A a x) i) y = 0 := by
      intro i
      rw [term_shift,hp]
    have hi := ih hr
    rw [E.oppositeQ h,← term_succ] at hi
    rw [term_succ A b y (j+1),Nat.cast_succ]
    linear_combination E.oppositeP h x (term A b y (j+1)) - hi

theorem System.reflect_zero (h : a+b = 0) (i : ℕ) (x y : V) :
    Q (term A a x i) y = 0 ↔ Q x (term A b y i) = 0 := by
  induction i generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [term_succ,E.oppositeQ h,neg_eq_zero,ih,term_shift]

theorem System.end_zero (h : a+b = 0) (hp : ∀ i, P (term A a x i) y = 0) (j : ℕ)
    (hy : P x (term A b y (j+1)) = 0) : Q (term A a x j) y = 0 := by
  rw [E.boundary h hp] at hy
  exact (E.reflect_zero h _ _ _).mpr ((mul_eq_zero.mp hy).resolve_left (by
    exact_mod_cast Nat.succ_ne_zero j))

theorem System.diagonal (hp : ∀ i, P (term A 0 x i) x = 0) (i : ℕ) :
    Q (term A 0 x i) x = 0 :=
  E.end_zero (add_zero 0) hp i ((E.swapP _ _).trans (hp _))

theorem System.unmatched (hne : a+b ≠ 0) {m n : ℕ}
    (hx : term A a x m = 0) (hy : term A b y n = 0) : P x y = 0 ∧ Q x y = 0 := by
  induction m generalizing x y n with
  | zero =>
    rw [term_zero] at hx
    simp [hx]
  | succ m ih =>
    rw [← term_shift] at hx
    induction n generalizing y with
    | zero =>
      rw [term_zero] at hy
      simp [hy]
    | succ n hj =>
      obtain ⟨h₁,h₂⟩ := ih hx hy
      rw [← term_shift] at hy
      obtain ⟨h₃,h₄⟩ := hj hy
      have hq : Q x y = 0 := by
        have he := E.shiftQ a b x y
        rw [h₂,h₄,add_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hne)
      have hp := E.shiftP a b x y
      rw [h₁,h₃,add_zero,hq,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at hp
      exact ⟨(mul_eq_zero.mp hp).resolve_left hne,hq⟩

end TerminalGeometry.Terminal.Quadrics.Strings

end

end SecondEquation

section JordanFees

/-!
# Coefficients on pairs of Jordan chains

Use a doubled count to treat diagonal blocks uniformly. On opposite
nonzero weights, equal lengths save one coefficient in each direction.
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

structure Block where
  root : ℂ
  len : ℕ

def trim (a : ℂ) (x : Block) : Block :=
  ⟨x.root,if x.root = a then x.len-1 else x.len⟩

def hits (a : ℂ) (x : Block) : ℕ :=
  if x.root = a ∧ 0 < x.len then 1 else 0

def short (a : ℂ) (x : Block) : ℕ :=
  if x.root = a ∧ x.len = 1 then 1 else 0

def fee (x y : Block) : ℕ :=
  if x.root + y.root = 0 then
    2*min x.len y.len - (if x.root ≠ 0 ∧ x.len = y.len then 1 else 0)
  else 0

theorem fee_comm (x y : Block) : fee x y = fee y x := by
  unfold fee
  rw [add_comm y.root,min_comm y.len]
  by_cases h : x.root + y.root = 0
  · have he : y.root = -x.root := eq_neg_of_add_eq_zero_right h
    simp [he,eq_comm]
  simp [h]

theorem fee_zero_left (x y : Block) (h : x.len = 0) : fee x y = 0 := by
  simp [fee,h]

theorem fee_zero_right (x y : Block) (h : y.len = 0) : fee x y = 0 := by
  simp [fee,h]

theorem hits_trim (a : ℂ) (x : Block) :
    hits a x = hits a (trim a x) + short a x := by
  by_cases he : x.root = a
  · simp [hits,trim,short,he]
    split_ifs <;> omega
  simp [hits,trim,short,he]

theorem fee_zero_shift (x y : Block) (hx : 0 < x.len) (hy : 0 < y.len) :
    fee x y = fee (trim 0 x) (trim 0 y) + 2 * (hits 0 x * hits 0 y) := by
  by_cases h : x.root = 0
  · by_cases h' : y.root = 0
    · simp [fee,hits,trim,h,h',hx,hy]
      omega
    simp [fee,hits,trim,h,h']
  by_cases h' : y.root = 0 <;> simp [fee,hits,trim,h,h']

theorem fee_pair_nat (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    2*min i j - (if i = j then 1 else 0) +
      (if i = 1 then 1 else 0)*(if j = 1 then 1 else 0) =
      2*min (i-1) (j-1) - (if i-1 = j-1 then 1 else 0) + 2 := by
  split_ifs <;> omega

def both (a : ℂ) (x : Block) : Block := trim (-a) (trim a x)

theorem fee_pair_shift {a : ℂ} (ha : a ≠ 0) (x y : Block) (hx : 0 < x.len) (hy : 0 < y.len) :
    fee x y + (short a x * short (-a) y + short (-a) x * short a y) =
      fee (both a x) (both a y) + 2 * (hits a x * hits (-a) y + hits (-a) x * hits a y) := by
  have hn : -a ≠ a := fun e ↦ ha (by linear_combination -e/2)
  by_cases h : x.root + y.root = 0
  · have he : y.root = -x.root := eq_neg_of_add_eq_zero_right h
    by_cases h₁ : x.root = a
    · simpa [both,fee,hits,short,trim,he,h₁,ha,hn,hn.symm,hx,hy] using
        fee_pair_nat x.len y.len hx hy
    by_cases h₂ : x.root = -a
    · simpa [both,fee,hits,short,trim,he,h₂,ha,hn,hn.symm,hx,hy] using
        fee_pair_nat x.len y.len hx hy
    have h₃ : -x.root ≠ a := fun e ↦ h₂ (by linear_combination -e)
    simp [fee,both,hits,short,trim,he,h₁,h₂,h₃]
  simp only [both,fee,h,if_false,trim,hits,short]
  by_cases h₁ : x.root = a
  · have h₂ : y.root ≠ -a := fun e ↦ h (by rw [h₁,e,add_neg_cancel])
    simp [h₁,h₂,hn.symm]
  by_cases h₂ : x.root = -a
  · have h₃ : y.root ≠ a := fun e ↦ h (by rw [h₂,e,neg_add_cancel])
    simp [h₂,h₃,hn]
  simp [h₁,h₂]

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanFees

section JordanFamily

/-!
# A generating family of Jordan chains

Only the cyclic spanning property and the geometric multiplicities are
needed. No linear independence assertion is required by the estimates.
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

structure Family (h : Stable A U) where
  I : Type
  [finite : Fintype I]
  block : I → Block
  gen : I → V
  pos : ∀ i, 0 < (block i).len
  mem : ∀ i, gen i ∈ U
  killed : ∀ i, ((factor A (block i).root) ^ (block i).len) (gen i) = 0
  spans : ∀ R : Submodule ℂ V, Stable A R → (∀ i, gen i ∈ R) → U ≤ R
  number : ∀ a, ∑ i, hits a (block i) = nullity (factor (part h) a)

attribute [instance] Family.finite

variable {h : Stable A U}

def cost (F : Family h) := ∑ i, ∑ j, fee (F.block i) (F.block j)

def Tracks (F : Family h) (a : ℂ) (G : Family (h.shifted a)) : Prop :=
  ∀ w : Block → ℕ, (∀ x, x.len = 0 → w x = 0) →
    ∑ i, w (trim a (F.block i)) = ∑ j, w (G.block j)

theorem count_length_one {F : Family h} {G : Family (h.shifted a)} (e : Tracks F a G) :
    (∑ i, short a (F.block i)) + nullity (factor (part (h.shifted a)) a) =
      nullity (factor (part h) a) := by
  rw [← F.number,← G.number,← e (hits a) (fun x h ↦ by simp [hits,h]),add_comm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (hits_trim a _).symm

theorem tracks_sum {F : Family h} {G : Family (h.shifted a)} (e : Tracks F a G)
    (v : Block → Block → ℕ) (hx : ∀ x y, x.len = 0 → v x y = 0)
    (hy : ∀ x y, y.len = 0 → v x y = 0) :
    ∑ i, ∑ j, v (trim a (F.block i)) (trim a (F.block j)) =
      ∑ i, ∑ j, v (G.block i) (G.block j) := by
  have he := e (fun x ↦ ∑ j, v x (G.block j))
    (fun x h ↦ Finset.sum_eq_zero fun j _ ↦ hx x _ h)
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact e (v _) (hy _)

theorem tracks_both {F : Family h} {G : Family (h.shifted a)}
    {L : Family ((h.shifted a).shifted (-a))} (e : Tracks F a G) (f : Tracks G (-a) L) :
    ∑ i, ∑ j, fee (both a (F.block i)) (both a (F.block j)) = cost L := by
  have he : ∀ x : Block, x.len = 0 → (trim (-a) x).len = 0 := by
    intro x hx
    simp [trim,hx]
  exact (tracks_sum e (fun x y ↦ fee (trim (-a) x) (trim (-a) y))
    (fun x _ h ↦ fee_zero_left _ _ (he x h)) (fun _ y h ↦ fee_zero_right _ _ (he y h))).trans
    (tracks_sum f fee fee_zero_left fee_zero_right)

theorem cost_zero {F : Family h} {G : Family (h.shifted 0)} (e : Tracks F 0 G) :
    cost F = cost G + 2*(nullity (factor (part h) 0))^2 := by
  have he := tracks_sum e fee fee_zero_left fee_zero_right
  unfold cost
  rw [← he,sq,← F.number,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ fee_zero_shift _ _ (F.pos i) (F.pos j)

def singles (F : Family h) (a : ℂ) := ∑ i, short a (F.block i)

theorem cost_pair {F : Family h} {G : Family (h.shifted a)}
    {L : Family ((h.shifted a).shifted (-a))} (ha : a ≠ 0)
    (e : Tracks F a G) (f : Tracks G (-a) L) :
    cost F + 2*(singles F a * singles F (-a)) =
      cost L + 4*(nullity (factor (part h) a) * nullity (factor (part h) (-a))) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦
      fee_pair_shift ha (F.block i) (F.block j) (F.pos i) (F.pos j)))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at he
  rw [tracks_both e f,F.number,F.number] at he
  unfold cost at he
  unfold cost singles
  rw [mul_comm (∑ i, short (-a) (F.block i)),mul_comm (nullity (factor (part h) (-a)))] at he
  omega

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanFamily

section SecondRows

/-!
# Propagation of the initial rows over a generating family
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

def row (A : Module.End ℂ V) (P Q : Bilin V) (a : ℂ) (x : V) : Submodule ℂ V where
  carrier := {y | ∀ i, P (term A a x i) y = 0 ∧ Q (term A a x i) y = 0}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro y z hy hz i
    simp [map_add,(hy i).1,(hy i).2,(hz i).1,(hz i).2]
  smul_mem' := by
    intro r y hy i
    simp [map_smul,(hy i).1,(hy i).2]

variable (E : System A P Q)
include E

theorem System.row_shift (hy : y ∈ row A P Q a x) (b : ℂ) :
    factor A b y ∈ row A P Q a x := by
  intro i
  have hp := E.shiftP a b (term A a x i) y
  have hq := E.shiftQ a b (term A a x i) y
  rw [← term_succ,(hy (i+1)).1,(hy i).2,(hy i).1] at hp
  rw [← term_succ,(hy (i+1)).2,(hy i).2] at hq
  exact ⟨by simpa using hp,by simpa using hq⟩

theorem System.row_stable (a : ℂ) (x : V) : Stable A (row A P Q a x) := by
  intro y hy
  simpa [factor_apply] using E.row_shift hy 0

theorem System.reverse_row (hy : y ∈ row A P Q a x) (b : ℂ) :
    x ∈ row A P Q b y := by
  intro i
  have hi : term A b y i ∈ row A P Q a x := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [term_succ]; exact E.row_shift ih b
  rw [E.swapP,E.swapQ]
  exact hi 0

theorem System.rows_determine {h : Stable A ⊤} (F : Family h)
    (hF : ∀ i j, F.gen j ∈ row A P Q (F.block i).root (F.gen i)) :
    ∀ x y, P x y = 0 := by
  have hi (i : F.I) : ⊤ ≤ row A P Q (F.block i).root (F.gen i) :=
    F.spans _ (E.row_stable _ _) (hF i)
  intro x y
  have he : ⊤ ≤ row A P Q 0 x :=
    F.spans _ (E.row_stable _ _) (fun i ↦ E.reverse_row (hi i (Submodule.mem_top (x := x))) 0)
  exact (he (Submodule.mem_top (x := y)) 0).1

theorem System.zero_row (hne : a+b ≠ 0) {m n : ℕ}
    (hx : term A a x m = 0) (hy : term A b y n = 0) : y ∈ row A P Q a x := by
  intro j
  apply E.unmatched hne (m := m) _ hy
  rw [term,term,← Module.End.mul_apply,← pow_add,add_comm,pow_add,Module.End.mul_apply,
    show (factor A a ^ m) x = 0 from hx,map_zero]

end TerminalGeometry.Terminal.Quadrics.Strings

end

end SecondRows

section JordanProbes

/-!
# Probes for a single pair of Jordan chains
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {p q : X →ₗ[ℂ] Bilin V} {m n : ℕ}

def atPair (p : X →ₗ[ℂ] Bilin V) (x y : V) : Dual ℂ X where
  toFun z := p z x y
  map_add' z w := by rw [map_add]; rfl
  map_smul' r z := by rw [map_smul]; rfl

def Tests (A : Module.End ℂ V) (p q : X →ₗ[ℂ] Bilin V) (a : ℂ) (x y : V) (n : ℕ) :=
  ∃ r : ℕ → Dual ℂ X, ∀ z, (∀ k < n, r k z = 0) → y ∈ row A (p z) (q z) a x

variable (E : ∀ z, System A (p z) (q z))
include E

theorem tests_zero (hne : a+b ≠ 0) (hx : term A a x m = 0) (hy : term A b y n = 0) :
    Tests A p q a x y 0 :=
  ⟨fun _ ↦ 0,fun z _ ↦ (E z).zero_row hne hx hy⟩

theorem tests_swap (h : Tests A p q a x y n) (b : ℂ) : Tests A p q b y x n := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun z hz ↦ (E z).reverse_row (hr z hz) b⟩

theorem tests_diagonal (hx : term A 0 x m = 0) : Tests A p q 0 x x m := by
  refine ⟨fun i ↦ atPair p (term A 0 x i) x,fun z hz ↦ ?_⟩
  have hp : ∀ i, p z (term A 0 x i) x = 0 := by
    intro i
    rcases lt_or_ge i m with hi|hi
    · exact hz i hi
    simp [term_end hx hi]
  exact fun i ↦ ⟨hp i,(E z).diagonal hp i⟩

theorem tests_shorter (h : a+b = 0) (hl : m ≤ n)
    (hx : term A a x m = 0) (hy : term A b y n = 0) :
    Tests A p q a x y (fee ⟨a,m⟩ ⟨b,n⟩) := by
  let r : ℕ → Dual ℂ X := fun i ↦
    if i < m then atPair p (term A a x i) y else atPair q (term A a x (i-m)) y
  refine ⟨r,fun z hz ↦ ?_⟩
  simp only [fee,h,if_true,min_eq_left hl] at hz
  have hp : ∀ i, p z (term A a x i) y = 0 := by
    intro i
    rcases lt_or_ge i m with hi|hi
    · have he := hz i (by split_ifs <;> omega)
      rw [show r i = _ from if_pos hi] at he
      exact he
    simp [term_end hx hi]
  intro i
  refine ⟨hp i,?_⟩
  by_cases hi : m ≤ i
  · simp [term_end hx hi]
  by_cases he : a ≠ 0 ∧ m = n
  · by_cases hu : i+1 = n
    · apply (E z).end_zero h hp i
      rw [hu,hy,map_zero]
    have hv := hz (m+i) (by rw [if_pos he]; omega)
    simp only [r,if_neg (by omega : ¬m+i < m),Nat.add_sub_cancel_left] at hv
    exact hv
  have hv := hz (m+i) (by rw [if_neg he]; omega)
  simp only [r,if_neg (by omega : ¬m+i < m),Nat.add_sub_cancel_left] at hv
  exact hv

theorem tests_off (hx : term A a x m = 0) (hy : term A b y n = 0) :
    Tests A p q a x y (fee ⟨a,m⟩ ⟨b,n⟩) := by
  by_cases h : a+b = 0
  · rcases le_total m n with hl|hl
    · exact tests_shorter E h hl hx hy
    rw [fee_comm]
    exact tests_swap E (tests_shorter E (by rwa [add_comm] : b+a = 0) hl hy hx) a
  rw [show fee ⟨a,m⟩ ⟨b,n⟩ = 0 by simp [fee,h]]
  exact tests_zero E h hx hy

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanProbes

section JordanRows

/-!
# Counting the necessary evaluations over all unordered pairs
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {p q : X →ₗ[ℂ] Bilin V} {m n : ℕ}

variable {U : Submodule ℂ V} {h : Stable A U} (F : Family h)

def width [LinearOrder F.I] (i j : F.I) : ℕ :=
  if i < j then fee (F.block i) (F.block j)
  else if i = j ∧ (F.block i).root = 0 then (F.block i).len else 0

theorem width_add [LinearOrder F.I] (i j : F.I) :
    width F i j + width F j i = fee (F.block i) (F.block j) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [width,h,not_lt_of_ge h.le,h.ne.symm]
  · subst j
    by_cases he : (F.block i).root = 0
    · simp [width,fee,he,two_mul]
    have hn : (F.block i).root + (F.block i).root ≠ 0 :=
      fun h ↦ he (by linear_combination h/2)
    simp [width,he,fee,hn]
  simp [width,h,not_lt_of_ge h.le,h.ne.symm,fee_comm (F.block i) (F.block j)]

theorem width_total [LinearOrder F.I] :
    2*(∑ i, ∑ j, width F i j) = cost F := by
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ width_add F i j

variable (E : ∀ z, System A (p z) (q z))
include E

theorem ordered_tests [LinearOrder F.I] (i j : F.I) (he : i ≤ j) :
    Tests A p q (F.block i).root (F.gen i) (F.gen j) (width F i j) := by
  rcases lt_or_eq_of_le he with e|e
  · rw [width,if_pos e]
    exact tests_off E (m := (F.block i).len) (n := (F.block j).len)
      (a := (F.block i).root) (b := (F.block j).root) (F.killed i) (F.killed j)
  subst j
  have hm : term A (F.block i).root (F.gen i) (F.block i).len = 0 := F.killed i
  by_cases hu : (F.block i).root = 0
  · simp only [width,lt_self_iff_false,if_false,hu,and_self,if_true]
    rw [hu] at hm
    exact tests_diagonal E hm
  have hn : (F.block i).root + (F.block i).root ≠ 0 :=
    fun h ↦ hu (by linear_combination h/2)
  simp only [width,lt_self_iff_false,if_false,hu,and_false]
  exact tests_zero E hn hm hm

theorem upper_tests [LinearOrder F.I] (i j : F.I) :
    ∃ r : ℕ → Dual ℂ X, ∀ z, (∀ k < width F i j, r k z = 0) → i ≤ j →
      F.gen j ∈ row A (p z) (q z) (F.block i).root (F.gen i) := by
  by_cases h : i ≤ j
  · obtain ⟨r,hr⟩ := ordered_tests F E i j h
    exact ⟨r,fun z hz _ ↦ hr z hz⟩
  exact ⟨fun _ ↦ 0,fun _ _ he ↦ False.elim (h he)⟩

theorem dimension {h : Stable A ⊤} (G : Family h) (hz : ∀ z, (∀ x y, p z x y = 0) → z = 0) :
    2*finrank ℂ X ≤ cost G := by
  letI := LinearOrder.lift' (Fintype.equivFin G.I) (Fintype.equivFin G.I).injective
  choose r hr using upper_tests G E
  let J := (i : G.I) × (j : G.I) × Fin (width G i j)
  let e : X →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun z t ↦ r t.1 t.2.1 t.2.2 z
      map_add' := fun u v ↦ funext fun t ↦ map_add _ u v
      map_smul' := fun a v ↦ funext fun t ↦ map_smul _ a v }
  have hi : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z he
    have hh (i j : G.I) := hr i j z (fun k hk ↦ congrFun he ⟨i,j,k,hk⟩)
    apply hz z
    apply (E z).rows_determine G
    intro i j
    rcases le_total i j with h|h
    · exact hh i j h
    exact (E z).reverse_row (hh j i h) _
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [← width_total G]
  apply Nat.mul_le_mul_left
  simpa only [J,Module.finrank_pi,Fintype.card_sigma,Fintype.card_fin] using hd

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanRows

section ImageLayers

/-!
# Costs of successive invariant images

In one step a space loses a dimensions inside the plane and b more
outside it. Lifting that plane then needs at most a*b coefficients.
Both the total cost and its symmetry are independent of the order of
the steps.
-/
namespace TerminalGeometry.Coordinates

inductive Layers (u : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil : Layers u 0 0 0
  | step {m q c a b} (h : Layers u m q c) (he : a+b ≤ u) :
      Layers u (m+a) (q+b) (c+a*b)

namespace Layers

variable {u m q c j d : ℕ}

theorem swap (h : Layers u m q c) : Layers u q m c := by
  induction h with
  | nil => exact .nil
  | @step m q c a b h he ih =>
    rw [mul_comm a b]
    exact ih.step (by omega)

theorem cost (h : Layers u m q c) : c + m ≤ m*u := by
  induction h with
  | nil => simp
  | @step m q c a b h he ih =>
    rw [add_mul]
    by_cases ha : a = 0
    · simpa [ha] using ih
    have hb := Nat.mul_le_mul_left a (show b+1 ≤ u by omega)
    rw [mul_add,mul_one] at hb
    omega

theorem remove (h : Layers u m q c) (hm : 0 < m) (hd : q ≤ m+d) :
    ∃ c', Layers u (m-1) (q+1) c' ∧ c ≤ c'+d+1 := by
  induction h with
  | nil => omega
  | @step m q c a b h he ih =>
    by_cases hg : 0 < a ∧ b ≤ a+d
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.1.ne'
      refine ⟨c+a*(b+1),?_,?_⟩
      · rw [show m+a.succ-1=m+a by omega,add_assoc q b 1]
        exact h.step (by omega)
      rw [Nat.succ_mul,mul_add,mul_one]
      omega
    obtain ⟨c',hc',hl⟩ := ih (by omega) (by omega)
    refine ⟨c'+a*b,?_,by omega⟩
    rw [show m+a-1=m-1+a by omega,show q+b+1=q+1+b by omega]
    exact hc'.step he

theorem reduce (h : Layers u m q c) (hj : j ≤ m) (hm : m ≤ q) :
    ∃ c', Layers u j (q+(m-j)) c' ∧ c+j*(q+(m-j)) ≤ m*q+c' := by
  induction m, hj using Nat.le_induction generalizing q c with
  | base =>
    rw [Nat.sub_self,add_zero]
    exact ⟨c,h,by omega⟩
  | succ m hj ih =>
    obtain ⟨c₀,hc₀,he⟩ := h.remove (d := q-(m+1)) (by omega) (by omega)
    rw [Nat.succ_sub_one] at hc₀
    obtain ⟨c',hc',hi⟩ := ih hc₀ (by omega)
    rw [show q+(m.succ-j) = q+1+(m-j) by omega]
    refine ⟨c',hc',?_⟩
    rw [mul_add m,mul_one] at hi
    rw [Nat.succ_mul]
    omega

theorem small (h : Layers u m q c) (hj : j ≤ m) (hm : m ≤ q) :
    c+j*(m+q)+j ≤ m*q+j*u+j^2 := by
  obtain ⟨c',hc',he⟩ := h.reduce hj hm
  have hh := hc'.cost
  rw [show j*(m+q)=j*(q+(m-j))+j^2 by
    rw [sq,← mul_add,show q+(m-j)+j=m+q by omega]]
  omega

theorem saving (h : Layers u m q c) (hj : j ≤ m) (hj' : j ≤ q) :
    c+j*(m+q)+j ≤ m*q+j*u+j^2 := by
  rcases le_total m q with he|he
  · exact h.small hj he
  rw [add_comm m q,mul_comm m q]
  exact h.swap.small hj' he

end Layers

end TerminalGeometry.Coordinates

end ImageLayers

section LeadingLayer

/-!
# Separating the first loss of dimension from the subsequent losses
-/
namespace TerminalGeometry.Coordinates

inductive Leading (u v : ℕ) : ℕ → ℕ → ℕ → Prop
  | step {m q c a b} (h : Layers v m q c) (he : a+b = u) :
      Leading u v (m+a) (q+b) (c+a*b)

namespace Layers
variable {u v m q c : ℕ}

theorem widen (h : Layers v m q c) (hv : v ≤ u) : Layers u m q c := by
  induction h with
  | nil => exact .nil
  | step _ he ih => exact ih.step (he.trans hv)

end Layers

namespace Leading

variable {u v m q c : ℕ}

theorem swap (h : Leading u v m q c) : Leading u v q m c := by
  cases h with
  | @step m q c a b h he =>
    rw [mul_comm a b]
    exact .step h.swap (by omega)

theorem layers (h : Leading u v m q c) (hv : v ≤ u) : Layers u m q c := by
  cases h with
  | step h he => exact .step (h.widen hv) he.le

theorem pair (h : Leading u v m q c) (hm : m = 2) (hv : v ≤ u) :
    c+4 ≤ 2*u ∨ c+2 ≤ u+v := by
  cases h with
  | @step m q c a b h he =>
    have hh := h.cost
    rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl|rfl|rfl
    · rw [show m = 2 by omega] at hh
      rw [zero_mul]
      omega
    · rw [show m = 1 by omega,one_mul] at hh
      rw [one_mul]
      omega
    rw [show m = 0 by omega,zero_mul] at hh
    omega

theorem pencil (h : Leading u v m q c) (hm : min m q = 2) (hv : v ≤ u) :
    c+4 ≤ 2*u ∨ c+2 ≤ u+v := by
  rcases le_total m q with h'|h'
  · exact h.pair ((min_eq_left h').symm.trans hm) hv
  exact h.swap.pair ((min_eq_right h').symm.trans hm) hv

end Leading

end TerminalGeometry.Coordinates

end LeadingLayer

section ImageLift

/-!
# Lifting an invariant image inside a prescribed ambient subspace

If W ≤ X and A W ≤ W, then W lies between A W and
X ∩ A⁻¹(A W). The difference of the endpoint dimensions is
precisely the dimension lost on X.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}


variable (A : Module.End ℂ V)

theorem relative_rank (h : U ≤ X.map A) :
    finrank ℂ (X ⊓ U.comap A : Submodule ℂ V) =
      finrank ℂ U + finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) := by
  have he : (X ⊓ U.comap A).map A = U := by
    apply le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_right)
    intro v hv
    obtain ⟨w,hw,rfl⟩ := h hv
    exact ⟨w,⟨hw,hv⟩,rfl⟩
  have hi : LinearMap.ker A ≤ U.comap A := by
    intro v hv
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hv]
    exact U.zero_mem
  have hr := image_rank A (X ⊓ U.comap A)
  rwa [he,inf_assoc,inf_eq_right.mpr hi,eq_comm] at hr

theorem lift_cost [Fintype ι] (hx : W ≤ X) (hw : W.map A ≤ W) :
    let a := finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V)
    let b := finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) - a
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ a*b ∧
      ∀ σ : ℂ ≃+* ℂ, C.commutes A σ → C.preserves σ X → C.preserves σ (W.map A) →
        (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  have hi : W ≤ X ⊓ (W.map A).comap A :=
    le_inf hx (fun x h ↦ ⟨x,h,rfl⟩)
  obtain ⟨Z,hz,hc,hf⟩ := C.flag_cost hw hi
  refine ⟨Z,hz,?_,fun σ hs hp he ↦ hf σ he ?_⟩
  · rw [relative_rank A (Submodule.map_mono hx),← image_rank A W,
      Nat.add_sub_cancel_left,Nat.add_sub_add_left] at hc
    exact hc
  exact fun v hv ↦ ⟨hp v hv.1,hs.preimage C A he v hv.2⟩

end TerminalGeometry.Coordinates.Transport

end

end ImageLift

section LayerProfile

/-!
# Lifting arbitrary dimension and count restrictions through one linear map
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {K : Subfield ℂ} {A D : Module.End ℂ V}

def Profiled (P : ℕ → ℕ → ℕ → Prop) (K : Subfield ℂ) (X W : Submodule ℂ V) : Prop :=
  ∃ (c : ℕ) (Z : Set ℂ), Z.Finite ∧ Z.ncard ≤ c ∧
    P (finrank ℂ W) (finrank ℂ X - finrank ℂ W) c ∧
    ∀ σ, Fixes K Z σ → C.preserves σ W

theorem profile_lift [Fintype ι] {P Q : ℕ → ℕ → ℕ → Prop}
    (hx : W ≤ X) (hw : W.map A ≤ W)
    (hd : ∀ {m q c a b : ℕ}, P m q c →
      a+b = finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) →
      Q (m+a) (q+b) (c+a*b))
    (hc : ∀ σ, Fixes K ∅ σ → C.commutes A σ)
    (hp : ∀ σ, Fixes K ∅ σ → C.preserves σ X)
    (ih : C.Profiled P K (X.map A) (W.map A)) :
    C.Profiled Q K X W := by
  obtain ⟨c,Z,hz,hs,hl,hf⟩ := ih
  obtain ⟨Y,hy,hy',hg⟩ := C.lift_cost A hx hw
  let a := finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V)
  let d := finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V)
  refine ⟨c + a*(d-a),Z ∪ Y,hz.union hy,(Set.ncard_union_le _ _).trans
    (Nat.add_le_add hs hy'),?_,fun σ he ↦ ?_⟩
  · have ha : a ≤ d := Submodule.finrank_mono (inf_le_inf_right _ hx)
    have hi : finrank ℂ (W.map A) ≤ finrank ℂ (X.map A) :=
      Submodule.finrank_mono (Submodule.map_mono hx)
    have hl' := hd (a := a) (b := d-a) hl (Nat.add_sub_of_le ha)
    have hm : finrank ℂ (W.map A) + a = finrank ℂ W := image_rank A W
    have hn : finrank ℂ (X.map A) + d = finrank ℂ X := image_rank A X
    rwa [hm,show finrank ℂ (X.map A) - finrank ℂ (W.map A) + (d-a) =
      finrank ℂ X - finrank ℂ W by omega] at hl'
  have he' := he.mono (Set.empty_subset _)
  exact hg σ (hc σ he') (hp σ he') (hf σ (he.mono Set.subset_union_left))
    (fun z hz ↦ he.2 z (.inr hz))

end TerminalGeometry.Coordinates.Transport

end

end LayerProfile

section LayeredPlane

/-!
# Lifting a list of costs through one linear map
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {u : ℕ} {K : Subfield ℂ} {A D : Module.End ℂ V}

def Layered (u : ℕ) (K : Subfield ℂ) (X W : Submodule ℂ V) : Prop :=
  C.Profiled (Layers u) K X W

theorem layer_lift [Fintype ι] (hx : W ≤ X) (hw : W.map A ≤ W)
    (hd : finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) ≤ u)
    (hc : ∀ σ, Fixes K ∅ σ → C.commutes A σ)
    (hp : ∀ σ, Fixes K ∅ σ → C.preserves σ X)
    (ih : C.Layered u K (X.map A) (W.map A)) :
    C.Layered u K X W := by
  apply C.profile_lift hx hw _ hc hp ih
  intro _ _ _ _ _ hl he
  exact hl.step (he.le.trans hd)

end TerminalGeometry.Coordinates.Transport

end

end LayeredPlane

section OperatorStep

/-!
# A rank drop on an invariant image

On any nonzero image commuting with D, an eigenvalue of D can be
chosen so that another factor D-t strictly reduces the rank.
-/
noncomputable section
open Module
namespace TerminalGeometry.Coordinates

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A D : Module.End ℂ V}

theorem image_eigenvalue (h : ∀ v, A (D v) = D (A v))
    (hp : 0 < finrank ℂ (LinearMap.range A)) :
    ∃ t : ℂ, D.HasEigenvalue t ∧
      0 < finrank ℂ (LinearMap.range A ⊓ LinearMap.ker (D - t • 1) : Submodule ℂ V) := by
  let S := LinearMap.range A
  have hs : ∀ v ∈ S, D v ∈ S := by
    rintro _ ⟨v,rfl⟩
    exact ⟨D v,h v⟩
  letI : Nontrivial S := Module.finrank_pos_iff.mp hp
  let f : Module.End ℂ S := D.restrict hs
  obtain ⟨t,ht⟩ := f.exists_eigenvalue
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  have he : D v.val = t • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hn : v.val ≠ 0 := fun h0 ↦ hv.2 (Subtype.ext h0)
  have hm : v.val ∈ D.eigenspace t := Module.End.mem_eigenspace_iff.mpr he
  refine ⟨t,Module.End.hasEigenvalue_of_hasEigenvector (x := v.val) ⟨hm,hn⟩,?_⟩
  rw [← Module.End.eigenspace_def,Module.finrank_pos_iff,Submodule.nontrivial_iff_ne_bot]
  exact fun heq ↦ hn (show v.val ∈ (⊥ : Submodule ℂ V) from
    heq ▸ (show v.val ∈ S ⊓ D.eigenspace t from ⟨v.property,hm⟩))

theorem drop_rank (h : ∀ v, A (D v) = D (A v))
    (hp : 0 < finrank ℂ (LinearMap.range A)) :
    ∃ t : ℂ, D.HasEigenvalue t ∧
      finrank ℂ (LinearMap.range ((D-t • 1).comp A)) < finrank ℂ (LinearMap.range A) ∧
      finrank ℂ (LinearMap.range A) ≤
        finrank ℂ (LinearMap.range ((D-t • 1).comp A)) + finrank ℂ (D.eigenspace t) := by
  obtain ⟨t,ht,he⟩ := image_eigenvalue h hp
  refine ⟨t,ht,?_⟩
  rw [LinearMap.range_comp,Module.End.eigenspace_def]
  have hx := Transport.image_rank (D-t • 1) (LinearMap.range A)
  have hy : finrank ℂ (LinearMap.range A ⊓ LinearMap.ker (D-t • 1) : Submodule ℂ V) ≤
      finrank ℂ (LinearMap.ker (D-t • 1)) := Submodule.finrank_mono inf_le_right
  omega

end TerminalGeometry.Coordinates

end

end OperatorStep

section OperatorBalance

/-!
# An operator with large kernel and large image

Assume each eigenspace of D has codimension at least R. A product of
factors D-t can be chosen with both rank and nullity at least k
whenever 2k ≤ R+1. The auxiliary property P records any data that
survive multiplication by such factors.
-/
noncomputable section
open Module
namespace TerminalGeometry.Coordinates

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A D : Module.End ℂ V}

variable {R k : ℕ}

omit [FiniteDimensional ℂ V] in
theorem commute_step (h : ∀ v, A (D v) = D (A v)) (t : ℂ) (v : V) :
    (D-t • 1).comp A (D v) = D ((D-t • 1).comp A v) := by
  simp only [LinearMap.comp_apply,h,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,map_smul]

theorem build_operator
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (P : Module.End ℂ V → Prop) (hone : P 1)
    (hstep : ∀ A, P A → ∀ t, D.HasEigenvalue t → P ((D-t • 1).comp A))
    (hk : k ≤ R) :
    ∃ A, P A ∧ (∀ v, A (D v) = D (A v)) ∧ k ≤ finrank ℂ (LinearMap.ker A) ∧
      R ≤ finrank ℂ (LinearMap.range A) + (k-1) := by
  have hR : R ≤ finrank ℂ V := by have := hd 0; omega
  induction k with
  | zero =>
    refine ⟨1,hone,fun _ ↦ rfl,Nat.zero_le _,?_⟩
    have he : LinearMap.range (1 : Module.End ℂ V) = ⊤ :=
      LinearMap.range_eq_top.mpr (fun v ↦ ⟨v,rfl⟩)
    rw [he,finrank_top]
    exact hR
  | succ k ih =>
    obtain ⟨A,hp,hc,ha,hr⟩ := ih (by omega)
    rcases lt_or_eq_of_le ha with h|h
    · exact ⟨A,hp,hc,h,by omega⟩
    have hA := A.finrank_range_add_finrank_ker
    obtain ⟨t,ht,h₁,h₂⟩ := drop_rank hc (by omega)
    have hs := ((D-t • 1).comp A).finrank_range_add_finrank_ker
    have he := hd t
    exact ⟨_,hstep A hp t ht,commute_step hc t,by omega,by omega⟩

theorem balanced_operator
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (P : Module.End ℂ V → Prop) (hone : P 1)
    (hstep : ∀ A, P A → ∀ t, D.HasEigenvalue t → P ((D-t • 1).comp A))
    (hk : 2*k ≤ R+1) :
    ∃ A, P A ∧ k ≤ finrank ℂ (LinearMap.range A) ∧ k ≤ finrank ℂ (LinearMap.ker A) := by
  obtain ⟨A,hp,_,h₁,h₂⟩ := build_operator hd P hone hstep (show k ≤ R by omega)
  exact ⟨A,hp,by omega,h₁⟩

end TerminalGeometry.Coordinates

end

end OperatorBalance
