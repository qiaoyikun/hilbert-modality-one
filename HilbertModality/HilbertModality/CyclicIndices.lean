import HilbertModality.CyclicVelocities

/-! Small indexing types for explicit tables and a test on triples of secondary generators. -/
noncomputable section
namespace HilbertModality.Tower
open Module Infinitesimal
variable {ι : Type} {ℓ : ι → ℕ} {d : ℕ} {B : Frame ℓ d} {C : ι → ι → Vec d}

inductive Three | x | y | z deriving DecidableEq, Fintype

theorem Three.sum {M : Type} [AddCommMonoid M] (f : Three → M) :
    ∑ i, f i = f .x + f .y + f .z := by
  have he : (Finset.univ : Finset Three) = {.x,.y,.z} := by decide
  rw [he]
  simp [add_assoc]

theorem Shape.three (k s : ℕ) (hk : 2 ≤ k) :
    Shape (narrow k s) (fun i : Three ↦ match i with
      | .x => k+s
      | .y => k
      | .z => 1) (fun _ ↦ 0) := by
  intro t
  simp only [narrow,Three.sum,List.drop_append_eq_append_drop,
    List.length_append,List.sum_append,List.drop_succ_cons,blocksum,firstsum]
  simp [block]
  omega

inductive Four | x | y | z | w deriving DecidableEq, Fintype

theorem Four.sum {M : Type} [AddCommMonoid M] (f : Four → M) :
    ∑ i, f i = f .x + f .y + f .z + f .w := by
  have he : (Finset.univ : Finset Four) = {.x,.y,.z,.w} := by decide
  rw [he]
  simp [add_assoc]

inductive Five | x | y | z | w | u deriving DecidableEq, Fintype

theorem Five.sum {M : Type} [AddCommMonoid M] (f : Five → M) :
    ∑ i, f i = f .x + f .y + f .z + f .w + f .u := by
  have he : (Finset.univ : Finset Five) = {.x,.y,.z,.w,.u} := by decide
  rw [he]
  simp [add_assoc]

inductive Six | x | y | z | w | u | t deriving DecidableEq, Fintype

theorem Six.sum {M : Type} [AddCommMonoid M] (f : Six → M) :
    ∑ i, f i = f .x + f .y + f .z + f .w + f .u + f .t := by
  have he : (Finset.univ : Finset Six) = {.x,.y,.z,.w,.u,.t} := by decide
  rw [he]
  simp [add_assoc]

variable {p : ι}

theorem Pairs.full (h : Pairs B C) (hp : ∀ i, C p i = col B i 1)
    (ht : ∀ i j k, i ≠ p → j ≠ p → k ≠ p → i ≠ k → Triple B C i j k) :
    ∀ i j k, Triple B C i j k := by
  intro i j k
  by_cases hi : i = p
  · subst i
    rw [Triple,hp,h.mul,h.pure hp,Nat.zero_add,Nat.add_zero]
  by_cases hj : j = p
  · subst j
    rw [Triple,h.sym i p,hp,hp,h.mul,h.mul,Nat.zero_add,Nat.add_zero]
  by_cases hk : k = p
  · subst k
    rw [Triple,h.sym j p,hp,h.mul,h.comm,h.pure hp]
  by_cases hu : i = k
  · subst k
    rw [Triple,h.sym i j,h.comm]
  exact ht _ _ _ hi hj hk hu

theorem Pairs.reduce [LinearOrder ι] (h : Pairs B C) (hp : ∀ i, C p i = col B i 1)
    (ht : ∀ i j k, i ≠ p → j ≠ p → k ≠ p → i < k → Triple B C i j k) :
    ∀ i j k, Triple B C i j k := by
  apply h.full hp
  intro i j k hi hj hk hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact ht _ _ _ hi hj hk hl
  rw [Triple,h.sym i j,h.sym j k,h.comm,h.comm _ (C k j)]
  exact (ht k j i hk hj hi hl).symm

/- These tactics expand the finite tables used below. The first checks
symmetry and the column cutoffs. The second checks the triples left by
Pairs.full. The third bounds the filtration degree of each summand.
The generation argument for each table is separate. -/

scoped macro "tower_pairs " table:ident " along " lengths:ident : tactic =>
  `(tactic| (
    constructor
    · intro i j
      cases i <;> cases j <;> rfl
    intro i j
    cases i <;> cases j <;>
      simp only [$table:term,$lengths:term,map_zero,map_add,map_sub,map_smul,shift_col] <;>
      simp (disch := simp only [$lengths:term]; omega) only
        [col_out,smul_zero,zero_add,add_zero,sub_zero]))

scoped macro "tower_triples " table:ident " along " lengths:ident " using " mul:term : tactic =>
  `(tactic| (
    intro i j k hi hj hk hik
    cases i <;> cases j <;> cases k <;> try contradiction
    all_goals
      simp only [Triple,$table:term,map_zero,map_add,map_smul,LinearMap.smul_apply,
        LinearMap.add_apply,LinearMap.zero_apply,$mul:term,shift_col,Nat.zero_add,Nat.add_zero] <;>
      simp (disch := simp only [$lengths:term]; omega) only [col_out,smul_zero,zero_add,add_zero]))

scoped macro "tower_layers " "[" rules:term,* "]" : tactic => do
  let args := rules.getElems
  `(tactic| (
    intro i j
    cases i <;> cases j <;> simp only [$[$args:term],*]
    all_goals
      repeat' first
        | apply Submodule.add_mem
        | apply Submodule.sub_mem
        | apply Submodule.smul_mem _
        | exact Submodule.zero_mem _
        | apply deep
        | simp only [$[$args:term],*]
        | omega))

/-- Polynomial dependence for linear combinations of constant vectors
and the parameter coordinates. -/
scoped macro "tower_linear" : tactic =>
  `(tactic| (
    repeat' first
      | apply PolyVec.const
      | apply PolyVec.add
      | apply PolyVec.smul (PolyOn.coord id _)))

end HilbertModality.Tower
