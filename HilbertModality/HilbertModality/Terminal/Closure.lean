import HilbertModality.AlgebraicSystem
import HilbertModality.Constructible
import HilbertModality.Terminal.LawSpace
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Order.WellFoundedSet

section OrderedColumns

/-!
# Elimination in a finite ordered family of columns

A column can be removed if it lies in the span of its predecessors.
The number of remaining columns depends only on the rank. In particular,
if all eliminations persist and the span stays constant then no further
eliminations are possible.
-/

noncomputable section
open Submodule
namespace TerminalGeometry.Uniform

variable {ι κ V W : Type} [LinearOrder κ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def prior (key : ι → κ) (s : Set ι) (a : ι) := {b ∈ s | key b < key a}

def Redundant (key : ι → κ) (s : Set ι) (v : ι → V) (a : ι) :=
  v a ∈ span ℂ (v '' prior key s a)

variable {key : ι → κ} {s t : Set ι} {v : ι → V}

theorem prune (hs : s.Finite) (ht : t ⊆ s)
    (h : ∀ a ∈ s, a ∉ t → Redundant key s v a) :
    span ℂ (v '' t) = span ℂ (v '' s) := by
  refine le_antisymm (span_mono (Set.image_mono ht)) (span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  by_contra hn
  let u := {b ∈ s | v b ∉ span ℂ (v '' t)}
  obtain ⟨b,⟨hb,hnb⟩,hm⟩ := Set.exists_min_image u key
    (hs.subset (Set.sep_subset _ _)) ⟨a,ha,hn⟩
  have hbt : b ∉ t := fun h' ↦ hnb (subset_span (Set.mem_image_of_mem _ h'))
  suffices span ℂ (v '' prior key s b) ≤ span ℂ (v '' t) from hnb (this (h b hb hbt))
  apply span_le.mpr
  rintro _ ⟨c,⟨hc,hlt⟩,rfl⟩
  exact Classical.byContradiction fun hn' ↦ hlt.not_ge (hm c ⟨hc,hn'⟩)

theorem kept_independent (hk : Function.Injective key) (hs : s.Finite)
    (h : ∀ a ∈ s, ¬ Redundant key s v a) : LinearIndepOn ℂ v s := by
  letI := LinearOrder.lift' key hk
  suffices ∀ u : Finset ι, (↑u : Set ι) ⊆ s → LinearIndepOn ℂ v (↑u : Set ι) by
    simpa only [Set.Finite.coe_toFinset] using this hs.toFinset (by simp)
  intro u
  induction u using Finset.induction_on_max with
  | h0 => simp
  | step a t he ih =>
    rw [Finset.coe_insert,Set.insert_subset_iff]
    rintro ⟨ha,ht⟩
    have hat : a ∉ t := fun h' ↦ (lt_irrefl a) (he a h')
    refine (linearIndepOn_insert hat).mpr ⟨ih ht,fun h' ↦ h a ha ?_⟩
    have hsub : (↑t : Set ι) ⊆ prior key s a := fun b hb ↦ ⟨ht hb,he b hb⟩
    exact span_mono (Set.image_mono hsub) h'


def keep (key : ι → κ) (s : Set ι) (v : ι → V) :=
  {a ∈ s | ¬ Redundant key s v a}

theorem keep_independent (hk : Function.Injective key) (hs : s.Finite) (v : ι → V) :
    LinearIndepOn ℂ v (keep key s v) := by
  apply kept_independent hk (hs.subset (Set.sep_subset _ _))
  intro a ha h
  have hsub : prior key (keep key s v) a ⊆ prior key s a :=
    fun _ hb ↦ ⟨hb.1.1,hb.2⟩
  exact ha.2 (span_mono (Set.image_mono hsub) h)

theorem span_keep (key : ι → κ) (hs : s.Finite) (v : ι → V) :
    span ℂ (v '' keep key s v) = span ℂ (v '' s) :=
  prune (key := key) hs (Set.sep_subset _ _) fun _ ha hn ↦
    Classical.byContradiction fun h ↦ hn ⟨ha,h⟩

theorem ncard_keep (hk : Function.Injective key) (hs : s.Finite) (v : ι → V) :
    (keep key s v).ncard = Module.finrank ℂ (span ℂ (v '' s)) := by
  letI := (hs.subset (show keep key s v ⊆ s from Set.sep_subset _ _)).fintype
  have h : LinearIndependent ℂ ((keep key s v).restrict v) := keep_independent hk hs v
  rw [linearIndependent_iff_card_eq_finrank_span, Set.range_restrict] at h
  rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← span_keep key hs v]
  exact h

theorem redundant_iff_of_span {w : ι → V} (hk : Function.Injective key)
    (hs : s.Finite) (he : span ℂ (v '' s) = span ℂ (w '' s))
    (h : ∀ a ∈ s, Redundant key s v a → Redundant key s w a)
    {a : ι} (ha : a ∈ s) : Redundant key s v a ↔ Redundant key s w a := by
  have hi : keep key s w ⊆ keep key s v :=
    fun b hb ↦ ⟨hb.1,fun hn ↦ hb.2 (h b hb.1 hn)⟩
  have h' := Set.eq_of_subset_of_ncard_le hi
    (by rw [ncard_keep hk hs,ncard_keep hk hs,he]) (hs.subset (Set.sep_subset _ _))
  refine ⟨h a ha,fun hw ↦ ?_⟩
  by_contra hn
  exact (show a ∈ keep key s w by rw [h']; exact ⟨ha,hn⟩).2 hw


/-- If deleting information from columns creates no additional
dependence, the deletion is injective on their span. -/
theorem span_disjoint (hk : Function.Injective key)
    (hs : s.Finite) (v : ι → V) (f : V →ₗ[ℂ] W)
    (h : ∀ a ∈ s, Redundant key s (f ∘ v) a → Redundant key s v a) :
    Disjoint (span ℂ (v '' s)) (LinearMap.ker f) := by
  let t := keep key s (f ∘ v)
  have he : span ℂ (v '' t) = span ℂ (v '' s) :=
    prune (key := key) hs (Set.sep_subset _ _) fun a ha hn ↦
      h a ha (Classical.byContradiction fun h' ↦ hn ⟨ha,h'⟩)
  rw [← he,← Set.range_restrict]
  exact Submodule.range_ker_disjoint (f := f) (v := t.restrict v)
    (keep_independent hk hs (f ∘ v))

end TerminalGeometry.Uniform

end

end OrderedColumns

section HomogeneousColumns

/-!
# Monomials in a list of vectors of a commutative algebra

The span in each degree is the corresponding power of the span
in degree one. Divisibility is the coordinatewise order on exponents.
-/

noncomputable section
open Submodule
open scoped Pointwise
namespace TerminalGeometry.Uniform

variable {ι : Type} [Fintype ι]

def weight (a : ι → ℕ) := ∑ i, a i

def block (ι : Type) [Fintype ι] (n : ℕ) := {a : ι → ℕ | weight a = n}

theorem weight_add (a b : ι → ℕ) : weight (a+b) = weight a + weight b := by
  simp [weight,Finset.sum_add_distrib]

theorem block_finite (ι : Type) [Fintype ι] (n : ℕ) : (block ι n).Finite := by
  apply (Set.Finite.pi' (fun _ : ι ↦ Set.finite_Iic n)).subset
  intro a ha i
  change a i ≤ n
  exact le_trans (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)) (le_of_eq ha)

/-- Dickson's lemma in the form used for the initial monomials. -/
theorem divisors (s : Set (ι → ℕ)) :
    ∃ G : Finset (ι → ℕ), (↑G : Set (ι → ℕ)) ⊆ s ∧ ∀ a ∈ s, ∃ g ∈ G, g ≤ a := by
  let L := {g | Minimal (· ∈ s) g}
  have hL : IsAntichain (· ≤ ·) L :=
    fun _ ha _ hb hne h ↦ hne (le_antisymm h (hb.2 ha.1 h))
  have hf := hL.finite_of_partiallyWellOrderedOn (Pi.isPWO L)
  refine ⟨hf.toFinset,?_,?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact fun _ h ↦ h.1
  intro a ha
  let T := {b ∈ s | b ≤ a}
  have hw := (Pi.isPWO T).isWF
  have hn : T.Nonempty := ⟨a,ha,le_rfl⟩
  refine ⟨hw.min hn,hf.mem_toFinset.mpr ?_,(hw.min_mem hn).2⟩
  refine ⟨(hw.min_mem hn).1,fun b hb hle ↦ ?_⟩
  by_contra h
  exact hw.not_lt_min hn ⟨hb,hle.trans (hw.min_mem hn).2⟩ (lt_of_le_not_ge hle h)

variable {A : Type} [CommMonoid A]

def col (v : ι → A) (a : ι → ℕ) := ∏ i, v i ^ a i

theorem col_add (v : ι → A) (a b : ι → ℕ) :
    col v (a+b) = col v a * col v b := by
  simp [col,pow_add,Finset.prod_mul_distrib]

theorem col_range (v : ι → A) (n : ℕ) :
    col v '' block ι n = Set.range v ^ n := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a,ha,rfl⟩
    rw [← show weight a = n from ha]
    suffices ∀ s : Finset ι, (∏ i ∈ s, v i ^ a i) ∈ Set.range v ^ (∑ i ∈ s, a i) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
      exact Set.mul_mem_mul (Set.pow_mem_pow (Set.mem_range_self i)) ih
  induction n with
  | zero =>
    intro b hb
    rw [pow_zero,Set.mem_one] at hb
    exact ⟨0,by simp [block,weight],by simp [col,hb]⟩
  | succ n ih =>
    rw [pow_succ]
    intro b hb
    obtain ⟨x,hx,_,⟨i,rfl⟩,rfl⟩ := Set.mem_mul.mp hb
    obtain ⟨a,ha,rfl⟩ := ih hx
    refine ⟨a + Pi.single i 1,?_,?_⟩
    · change weight _ = n+1
      rw [weight_add,show weight a = n from ha]
      simp [weight,Pi.single_apply]
    rw [col_add]
    congr 1
    simp [col,Pi.single_apply,apply_ite]

omit [CommMonoid A] in
theorem col_span {R : Type} [CommRing R] [Algebra ℂ R] (v : ι → R) (n : ℕ) :
    span ℂ (col v '' block ι n) = span ℂ (Set.range v) ^ n := by
  rw [col_range,Submodule.span_pow]

end TerminalGeometry.Uniform

end

end HomogeneousColumns

section PairedEvaluation

/-!
# Simultaneous evaluation on a family of points and at a candidate limit

The only possible obstruction to projecting the paired evaluation
algebra injectively onto the first factor is a polynomial vanishing
on the family but not at the proposed limit.
-/

noncomputable section
open Submodule MvPolynomial
namespace TerminalGeometry.Uniform

theorem mem_adjoin_powers {A : Type} [CommRing A] [Algebra ℂ A] {s : Set A}
    (h : 1 ∈ s) {x : A} :
    x ∈ Algebra.adjoin ℂ s ↔ ∃ n : ℕ, x ∈ span ℂ s ^ n := by
  have he : 1 ≤ span ℂ s := Submodule.one_le.mpr (subset_span h)
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1,by rw [pow_one]; exact subset_span hx⟩
    | algebraMap x => exact ⟨0,by rw [pow_zero]; exact mem_one.mpr ⟨x,rfl⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n + m,add_mem (pow_le_pow_right' he (Nat.le_add_right n m) hn)
        (pow_le_pow_right' he (Nat.le_add_left m n) hm)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n + m,by rw [pow_add]; exact mul_mem_mul hn hm⟩
  rintro ⟨n,hn⟩
  suffices span ℂ s ^ n ≤ (Algebra.adjoin ℂ s).toSubmodule from this hn
  clear hn x
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.mpr (Algebra.adjoin ℂ s).one_mem
  | succ n ih =>
    have hs : span ℂ s ≤ (Algebra.adjoin ℂ s).toSubmodule := span_le.mpr Algebra.subset_adjoin
    rw [pow_succ]
    exact mul_le.mpr fun _ ha _ hb ↦ (Algebra.adjoin ℂ s).mul_mem (ih ha) (hs hb)

variable {T J : Type} (u : T → J → ℂ) (y : J → ℂ)

def pair (j : J) : (T → ℂ) × ℂ := (fun t ↦ u t j,y j)

def padded (j : Option J) : (T → ℂ) × ℂ := j.elim 1 (pair u y)

theorem pair_eval (p : MvPolynomial J ℂ) :
    (aeval (pair u y)) p = ((fun t ↦ eval (u t) p),eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,hp,hq]; simp only [map_add]; rfl
  | mul_X p j hp => rw [map_mul,aeval_X,hp]; simp only [map_mul,eval_X]; rfl

theorem padded_adjoin :
    Algebra.adjoin ℂ (Set.range (padded u y)) = (aeval (R := ℂ) (pair u y)).range := by
  rw [← Algebra.adjoin_range_eq_range_aeval]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ ⟨_|j,rfl⟩
    · exact one_mem _
    exact Algebra.subset_adjoin (Set.mem_range_self j)
  rintro _ ⟨j,rfl⟩
  exact ⟨some j,rfl⟩

theorem closure_iff_disjoint :
    y ∈ zeroLocus (vanishingIdeal (Set.range u)) ↔ ∀ n : ℕ,
      Disjoint (span ℂ (Set.range (padded u y)) ^ n)
        (LinearMap.ker (LinearMap.fst ℂ (T → ℂ) ℂ)) := by
  have hone : 1 ∈ Set.range (padded u y) := ⟨none,rfl⟩
  rw [mem_zeroLocus_iff]
  simp only [mem_vanishingIdeal_iff,Set.forall_mem_range,Submodule.disjoint_def,
    LinearMap.mem_ker,LinearMap.fst_apply]
  constructor
  · intro h n z hz he
    have hm := (mem_adjoin_powers hone).mpr ⟨n,hz⟩
    rw [padded_adjoin,AlgHom.mem_range] at hm
    obtain ⟨p,rfl⟩ := hm
    rw [pair_eval] at he ⊢
    exact Prod.ext he (h p (fun t ↦ congrFun he t))
  intro h p hp
  have hm : (aeval (pair u y)) p ∈ Algebra.adjoin ℂ (Set.range (padded u y)) := by
    rw [padded_adjoin]
    exact ⟨p,rfl⟩
  rw [pair_eval,mem_adjoin_powers hone] at hm
  obtain ⟨n,hn⟩ := hm
  exact congrArg Prod.snd (h n _ hn (funext hp))

end TerminalGeometry.Uniform

end

end PairedEvaluation

section EliminationOrder

/-!
# An elimination order within each degree

The first block consists of the auxiliary variables. A zero auxiliary
degree means that a monomial uses only output variables. Ties are
broken by an arbitrary fixed lexicographic ordering of coordinates.
-/

noncomputable section
open Submodule
namespace TerminalGeometry.Uniform

variable {κ ι : Type} [Fintype κ] [Fintype ι]

def aux (a : κ ⊕ ι → ℕ) := ∑ i, a (.inl i)

def orderKey (a : κ ⊕ ι → ℕ) :
    ℕ ×ₗ Lex (Fin (Fintype.card (κ ⊕ ι)) → ℕ) :=
  toLex (aux a,toLex (a ∘ (Fintype.equivFin _).symm))

theorem key_injective : Function.Injective (orderKey (κ := κ) (ι := ι)) := by
  intro a b he
  have h := congrArg (fun z ↦ ofLex (ofLex z).2) he
  exact (Fintype.equivFin (κ ⊕ ι)).symm.surjective.injective_comp_right h

omit [Fintype ι] in
theorem aux_add (a b : κ ⊕ ι → ℕ) : aux (a+b) = aux a + aux b := by
  simp [aux,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem aux_eq_zero {a : κ ⊕ ι → ℕ} : aux a = 0 ↔ ∀ i, a (.inl i) = 0 := by
  simp [aux,Finset.sum_eq_zero_iff]

theorem key_add {a b : κ ⊕ ι → ℕ} (h : orderKey a < orderKey b) (c : κ ⊕ ι → ℕ) :
    orderKey (a+c) < orderKey (b+c) := by
  rw [Prod.Lex.lt_iff] at h ⊢
  simp only [orderKey,ofLex_toLex,aux_add] at h ⊢
  rcases h with h|⟨he,h⟩
  · exact Or.inl (Nat.add_lt_add_right h _)
  refine Or.inr ⟨congrArg (· + aux c) he,?_⟩
  exact add_lt_add_right h (toLex (c ∘ (Fintype.equivFin _).symm))

def before (a : κ ⊕ ι → ℕ) := prior orderKey (block _ (weight a)) a

theorem finite_before (a : κ ⊕ ι → ℕ) : (before a).Finite :=
  (block_finite _ _).subset (Set.sep_subset _ _)

theorem before_aux {a b : κ ⊕ ι → ℕ} (h : b ∈ before a) : aux b ≤ aux a :=
  Prod.Lex.monotone_fst _ _ (le_of_lt h.2)

theorem before_add {a b : κ ⊕ ι → ℕ} (h : b ∈ before a) (c : κ ⊕ ι → ℕ) :
    b + c ∈ before (a + c) := by
  refine ⟨?_,key_add h.2 c⟩
  change weight _ = weight _
  rw [weight_add,weight_add,show weight b = weight a from h.1]

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {v : κ ⊕ ι → R} {a b : κ ⊕ ι → ℕ}

def Marked (v : κ ⊕ ι → R) (a : κ ⊕ ι → ℕ) :=
  col v a ∈ span ℂ (col v '' before a)

theorem Marked.add (h : Marked v a) (c : κ ⊕ ι → ℕ) : Marked v (a+c) := by
  let f := LinearMap.mulRight ℂ (col v c)
  have hf : f '' (col v '' before a) ⊆ col v '' before (a+c) := by
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b+c,before_add hb c,col_add v b c⟩
  have hm : f (col v a) ∈ map f (span ℂ (col v '' before a)) := ⟨_,h,rfl⟩
  rw [map_span] at hm
  unfold Marked
  rw [col_add]
  exact span_mono hf hm

theorem Marked.mono (h : Marked v a) (hle : a ≤ b) : Marked v b := by
  obtain ⟨c,rfl⟩ := exists_add_of_le hle
  exact h.add c


variable {G : Finset (κ ⊕ ι → ℕ)}

/-- A finite list generating precisely the marked monomials. -/
def Generates (v : κ ⊕ ι → R) (G : Finset (κ ⊕ ι → ℕ)) :=
  (∀ g ∈ G, Marked v g) ∧ ∀ a, Marked v a → ∃ g ∈ G, g ≤ a

theorem generators (v : κ ⊕ ι → R) : ∃ G, Generates v G := by
  obtain ⟨G,hG,hm⟩ := divisors {a | Marked v a}
  exact ⟨G,fun _ ha ↦ hG ha,hm⟩

theorem Generates.transfer {w : κ ⊕ ι → R} (h : Generates v G)
    (he : span ℂ (Set.range v) = span ℂ (Set.range w))
    (hp : ∀ g ∈ G, Marked w g) : Generates w G := by
  refine ⟨hp,fun a ha ↦ h.2 a ?_⟩
  have hh : span ℂ (col v '' block _ (weight a)) =
      span ℂ (col w '' block _ (weight a)) := by rw [col_span,col_span,he]
  refine (redundant_iff_of_span key_injective (block_finite _ _) hh ?_
    (show a ∈ block _ (weight a) from rfl)).mpr ha
  intro b hb
  rw [← show weight b = weight a from hb]
  intro h'
  obtain ⟨g,hg,hle⟩ := h.2 b h'
  exact (hp g hg).mono hle

/-- The columns in this block involve only the output variables. -/
def outputs (κ ι : Type) [Fintype κ] [Fintype ι] (n : ℕ) :=
  {a ∈ block (κ ⊕ ι) n | aux a = 0}

theorem outputs_finite (κ ι : Type) [Fintype κ] [Fintype ι] (n : ℕ) :
    (outputs κ ι n).Finite := (block_finite _ _).subset (Set.sep_subset _ _)

theorem before_outputs {n : ℕ} (h : a ∈ outputs κ ι n) :
    prior orderKey (outputs κ ι n) a = before a := by
  have he : weight a = n := h.1
  subst n
  exact Set.Subset.antisymm (fun _ hb ↦ ⟨hb.1.1,hb.2⟩)
    fun _ hb ↦ ⟨⟨hb.1,Nat.eq_zero_of_le_zero ((before_aux hb).trans h.2.le)⟩,hb.2⟩

theorem Generates.output {A : Type} [CommRing A] [Algebra ℂ A] {w : κ ⊕ ι → A}
    (h : Generates v G) (hp : ∀ g ∈ G, aux g = 0 → Marked w g)
    (ha : aux a = 0) (hm : Marked v a) : Marked w a := by
  obtain ⟨g,hg,hle⟩ := h.2 a hm
  have hz : aux g = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.sum_le_sum (fun i _ ↦ hle (.inl i))).trans ha.le)
  exact (hp g hg hz).mono hle

end TerminalGeometry.Uniform

end

end EliminationOrder

section ColumnTests

/-!
# Finite elimination tests for a quotient of two column families

Paired evaluation records a polynomial as a function on the image
together with its value at a proposed limit. Projection to the first
factor should be injective on the span of the output columns in
every degree. A finite list of marked columns suffices to test this.
-/

noncomputable section
open Submodule
namespace TerminalGeometry.Uniform

variable {κ ι : Type} [Fintype κ] [Fintype ι]
  {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]

theorem output_span (v : κ ⊕ ι → R) (n : ℕ) :
    span ℂ (col v '' outputs κ ι n) = span ℂ (Set.range (v ∘ Sum.inr)) ^ n := by
  rw [← col_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a,⟨ha,hz⟩,rfl⟩
    have h := aux_eq_zero.mp hz
    refine ⟨a ∘ Sum.inr,?_,?_⟩
    · change weight a = n at ha
      rw [weight,Fintype.sum_sum_type,show ∑ i, a (.inl i) = 0 from hz,zero_add] at ha
      exact ha
    unfold col
    rw [Fintype.prod_sum_type (f := fun i : κ ⊕ ι ↦ v i ^ a i)]
    simp [h,Function.comp_def]
  rintro ⟨a,ha,rfl⟩
  refine ⟨Sum.elim (fun _ ↦ 0) a,⟨?_,aux_eq_zero.mpr (fun _ ↦ rfl)⟩,?_⟩
  · change weight a = n at ha
    change weight _ = n
    simpa [weight,Fintype.sum_sum_type] using ha
  unfold col
  rw [Fintype.prod_sum_type]
  simp [Function.comp_def]

variable {v : κ ⊕ ι → R} {w : κ ⊕ ι → A}
  {G : Finset (κ ⊕ ι → ℕ)}

def Passes (w : κ ⊕ ι → A) (G : Finset (κ ⊕ ι → ℕ)) :=
  ∀ g ∈ G, aux g = 0 → Marked w g

theorem Generates.test_iff (hg : Generates v G)
    (f : A →ₗ[ℂ] R) (hf : f ∘ col w = col v) :
    Passes w G ↔ ∀ n : ℕ,
      Disjoint (span ℂ (Set.range (w ∘ Sum.inr)) ^ n) (LinearMap.ker f) := by
  simp_rw [← output_span]
  constructor
  · intro hp n
    apply span_disjoint key_injective (outputs_finite _ _ _) _ f
    intro a ha
    rw [hf,Redundant,Redundant,before_outputs ha]
    exact hg.output hp ha.2
  intro hd g hG hz
  have gm : g ∈ outputs κ ι (weight g) := ⟨rfl,hz⟩
  have hs : before g ⊆ outputs κ ι (weight g) := by
    rw [← before_outputs gm]
    exact Set.sep_subset _ _
  have hm : f (col w g) ∈ map f (span ℂ (col w '' before g)) := by
    rw [map_span,Set.image_image,← Function.comp_def (f := f),hf]
    rw [← Function.comp_apply (f := f),hf]
    exact hg.1 g hG
  obtain ⟨z,hzm,he⟩ := Submodule.mem_map.mp hm
  have hzg : z = col w g :=
    LinearMap.injOn_of_disjoint_ker (Set.Subset.refl _) (hd _)
      (span_mono (Set.image_mono hs) hzm) (subset_span (Set.mem_image_of_mem _ gm)) he
  subst z
  exact hzm

end TerminalGeometry.Uniform

end

end ColumnTests

section LinearFamily

/-!
# Elimination for the images of a fixed family of linear maps

For each source point x the functions on T are the entries of the
matrices, the constant 1, and the coordinates of F(t)x. Their span
does not depend on x. Neither a topology nor coordinates on T are
required.
-/

noncomputable section
open HilbertModality Submodule MvPolynomial
namespace TerminalGeometry.Uniform

abbrev Maps (T I J : Type) := T → (I → ℂ) →ₗ[ℂ] (J → ℂ)

abbrev Index (I J : Type) := I × J ⊕ Option J

variable {T I J : Type} [Fintype I] [Fintype J] (F : Maps T I J)

def entries (ij : I × J) (t : T) := F t (Pi.basisFun ℂ I ij.1) ij.2

def values (x : I → ℂ) : Index I J → T → ℂ :=
  Sum.elim (entries F) (fun j ↦ j.elim 1 (fun j t ↦ F t x j))

def joined (x : I → ℂ) (y : J → ℂ) : Index I J → (T → ℂ) × ℂ :=
  Sum.elim (fun ij ↦ (entries F ij,0)) (padded (fun t ↦ F t x) y)

omit [Fintype J] in
theorem expands (x : I → ℂ) (j : J) :
    (fun t ↦ F t x j) = ∑ i : I, x i • entries F (i,j) := by
  funext t
  have he := congrArg (fun u ↦ F t u j) ((Pi.basisFun ℂ I).sum_repr x)
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.basisFun_repr,
    entries] using he.symm

omit [Fintype J] in
private theorem span_le_values (x y : I → ℂ) :
    span ℂ (Set.range (values F x)) ≤ span ℂ (Set.range (values F y)) := by
  rw [span_le,Set.range_subset_iff]
  rintro (ij|_|j)
  · exact subset_span (show entries F ij ∈ Set.range (values F y) from ⟨.inl ij,rfl⟩)
  · exact subset_span (show (1 : T → ℂ) ∈ Set.range (values F y) from ⟨.inr none,rfl⟩)
  change (fun t ↦ F t x j) ∈ span ℂ (Set.range (values F y))
  rw [expands]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (subset_span
    (show entries F (i,j) ∈ Set.range (values F y) from ⟨.inl (i,j),rfl⟩))

omit [Fintype J] in
theorem span_values (x y : I → ℂ) :
    span ℂ (Set.range (values F x)) = span ℂ (Set.range (values F y)) :=
  le_antisymm (span_le_values F x y) (span_le_values F y x)

omit [Fintype J] in
theorem values_poly (t : T) (i : Index I J) : PolyOn id (fun x ↦ values F x i t) := by
  rcases i with ij|_|j
  · exact PolyOn.const id _
  · exact PolyOn.const id _
  refine (PolyOn.sum (f := fun x i ↦ x i * entries F (i,j) t)
    fun i ↦ (PolyOn.coord id i).mul (PolyOn.const id _)).congr fun x ↦ ?_
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun (expands F x j).symm t

theorem project_joined (x : I → ℂ) (y : J → ℂ) :
    (LinearMap.fst ℂ (T → ℂ) ℂ) ∘ col (joined F x y) = col (values F x) := by
  let e := AlgHom.fst ℂ (T → ℂ) ℂ
  have hf (i : Index I J) : e (joined F x y i) = values F x i := by
    rcases i with _|_|_ <;> rfl
  funext a
  change e (col (joined F x y) a) = col (values F x) a
  simp only [col,map_prod,map_pow,hf]

theorem test_closure {x : I → ℂ} {G : Finset (Index I J → ℕ)}
    (hg : Generates (values F x) G) (y : J → ℂ) :
    Passes (joined F x y) G ↔ y ∈ zeroLocus (vanishingIdeal (Set.range (fun t ↦ F t x))) := by
  rw [hg.test_iff (LinearMap.fst ℂ (T → ℂ) ℂ) (project_joined F x y),closure_iff_disjoint]
  rfl

end TerminalGeometry.Uniform

end

end LinearFamily

section ConstructibleColumns

/-!
# Constructibility of each individual elimination

Membership in a span of functions is tested with a finite vector
of coefficients. For fixed coefficients in the enlarged affine
space, equality of functions imposes polynomial identities, one
per evaluation. Arbitrary intersections of zero sets are algebraic.
-/

noncomputable section
open HilbertModality Submodule
namespace TerminalGeometry.Uniform

variable {I B T R : Type} [Fintype I] [CommRing R] [Algebra ℂ R]

omit [Fintype I] in
private theorem poly_col [Fintype B] (v : (I → ℂ) → B → R) (e : R →ₐ[ℂ] ℂ)
    (h : ∀ i, PolyOn id (fun x ↦ e (v x i))) (a : B → ℕ) :
    PolyOn id (fun x ↦ e (col (v x) a)) := by
  choose p hp using h
  refine ⟨∏ i, (p i) ^ (a i),fun x ↦ ?_⟩
  simp only [col,map_prod,map_pow,hp]

omit [Fintype I] in
private theorem span_equations {s : Set B} [Fintype s] (a : B) (e : R →ₐ[ℂ] ℂ)
    (v : (I → ℂ) → B → R) (h : ∀ i, PolyOn id (fun x ↦ e (v x i))) :
    AlgebraicSet {z : I ⊕ s → ℂ |
      e (∑ b : s, z (.inr b) • v (z ∘ Sum.inl) b.val) = e (v (z ∘ Sum.inl) a)} := by
  have he (i : B) : PolyOn id (fun z : I ⊕ s → ℂ ↦ e (v (z ∘ Sum.inl) i)) := by
    obtain ⟨p,hp⟩ := h i
    exact (PolyOn.eval (y := fun z : I ⊕ s → ℂ ↦ z ∘ Sum.inl)
      (x := id) (fun _ ↦ PolyOn.coord id _) p).congr fun _ ↦ (hp _).symm
  simp only [map_sum,map_smul,smul_eq_mul]
  exact algebraic_equation (PolyOn.sum (f := fun (z : I ⊕ s → ℂ) (b : s) ↦ z (.inr b) * e (v (z ∘ Sum.inl) b.val))
    fun b ↦ (PolyOn.coord id _).mul (he _)) (he a)

theorem constructible_span {s : Set B} (hs : s.Finite) (a : B)
    (e : T → R →ₐ[ℂ] ℂ) (hi : ∀ x y, (∀ t, e t x = e t y) → x = y)
    (v : (I → ℂ) → B → R) (h : ∀ t i, PolyOn id (fun x ↦ e t (v x i))) :
    ConstructibleSet {x | v x a ∈ span ℂ (v x '' s)} := by
  letI := hs.fintype
  have he : AlgebraicSet {z : I ⊕ s → ℂ |
      ∑ b : s, z (.inr b) • v (z ∘ Sum.inl) b.val = v (z ∘ Sum.inl) a} := by
    convert algebraic_forall (P := fun z : I ⊕ s → ℂ ↦ fun t ↦
      e t (∑ b : s, z (.inr b) • v (z ∘ Sum.inl) b.val) = e t (v (z ∘ Sum.inl) a))
      (fun t ↦ span_equations a (e t) v (h t)) using 1
    ext z
    exact ⟨fun he _ ↦ congrArg _ he,hi _ _⟩
  convert he.constructible.project using 1
  ext x
  change v x a ∈ span ℂ (v x '' s) ↔ ∃ c : s → ℂ, ∑ i, c i • v x i.val = v x a
  rw [← Set.range_restrict,mem_span_range_iff_exists_fun]
  rfl

variable {κ ι : Type} [Fintype κ] [Fintype ι]

theorem constructible_marked (e : T → R →ₐ[ℂ] ℂ)
    (hi : ∀ x y, (∀ t, e t x = e t y) → x = y) (v : (I → ℂ) → κ ⊕ ι → R)
    (h : ∀ t i, PolyOn id (fun x ↦ e t (v x i))) (a : κ ⊕ ι → ℕ) :
    ConstructibleSet {x | Marked (v x) a} :=
  constructible_span (finite_before a) a e hi (fun x ↦ col (v x))
    fun t ↦ poly_col v (e t) (h t)


omit [Fintype I] in
theorem constructible_finite_all {D : Type} {s : Finset D} {P : (I → ℂ) → D → Prop}
    (h : ∀ i ∈ s, ConstructibleSet {x | P x i}) :
    ConstructibleSet {x | ∀ i ∈ s, P x i} := by
  convert constructible_iInter (fun i : s ↦ h i.val i.property) using 1
  ext x
  simp

omit [Fintype I] in
theorem constructible_finite_some {D : Type} {s : Finset D} {P : (I → ℂ) → D → Prop}
    (h : ∀ i ∈ s, ConstructibleSet {x | P x i}) :
    ConstructibleSet {x | ∃ i ∈ s, P x i} := by
  convert constructible_iUnion (fun i : s ↦ h i.val i.property) using 1
  ext x
  simp

end TerminalGeometry.Uniform

end

end ConstructibleColumns

section ConstructibleCompact

/-!
# Countable covers by constructible sets

Projection preserves nonempty intersections of directed decreasing
families in the following sense. Over a common point of the projections,
the fibers are finite or cofinite in a complex line. This proves the
finite subcover property for countable constructible covers.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Uniform

variable {α : Type} [SemilatticeSup α] [Nonempty α]

private theorem finite_member {X : Type} {S : α → Set X} (ha : Antitone S)
    (hn : ∀ i, (S i).Nonempty) {j} (hj : (S j).Finite) : ∃ x, ∀ i, x ∈ S i := by
  by_contra! h
  choose f hf using h
  obtain ⟨i,hi⟩ := (hj.image f).exists_le
  obtain ⟨x,hx⟩ := hn (i ⊔ j)
  have he : x ∈ S j := ha le_sup_right hx
  exact hf x (ha (le_trans (hi _ (Set.mem_image_of_mem f he)) le_sup_left) hx)

variable [Countable α]

private theorem line {S : α → Set ℂ} (ha : Antitone S) (hn : ∀ i, (S i).Nonempty)
    (hd : ∀ i, (S i).Finite ∨ (S i)ᶜ.Finite) : ∃ x, ∀ i, x ∈ S i := by
  by_cases h : ∃ i, (S i).Finite
  · obtain ⟨i,hi⟩ := h
    exact finite_member ha hn hi
  push_neg at h
  have hc := Set.countable_iUnion fun i ↦ ((hd i).resolve_left (h i)).countable
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  by_contra! he
  exact Set.not_countable_univ (hc.mono fun x _ ↦
    Set.mem_iUnion.mpr (he x))

private def Property (α ι : Type) [SemilatticeSup α] :=
  ∀ S : α → Set (ι → ℂ), Antitone S → (∀ i, ConstructibleSet (S i)) →
    (∀ i, (S i).Nonempty) → ∃ x, ∀ i, x ∈ S i

omit [Nonempty α] [Countable α] in
private theorem relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : Property α ι) : Property α κ := by
  intro S ha hc hn
  let f (x : ι → ℂ) := x ∘ e.symm
  have hf (i : α) : ConstructibleSet (f ⁻¹' S i) :=
    (hc i).preimage (f := f) (fun t ↦ PolyOn.coord id (e.symm t))
  have hm : Antitone (fun i ↦ f ⁻¹' S i) :=
    fun _ _ hi ↦ Set.preimage_mono (ha hi)
  have he (i : α) : (f ⁻¹' S i).Nonempty := by
    obtain ⟨x,hx⟩ := hn i
    exact ⟨x ∘ e, show f (x ∘ e) ∈ S i by simpa [f,Function.comp_def]⟩
  obtain ⟨x,hx⟩ := ih _ hm hf he
  exact ⟨f x,hx⟩


private theorem intersections (ι : Type) [Fintype ι] : Property α ι := by
  refine Fintype.induction_empty_option (P := fun κ _ ↦ Property α κ) ?_ ?_ ?_ ι
  · intro κ ν _ e ih
    letI := Fintype.ofEquiv ν e.symm
    exact relabel e ih
  · intro S ha _ hn
    exact finite_member ha hn (Set.toFinite (S (Classical.arbitrary α)))
  intro κ _ ih
  let e : κ ⊕ Unit ≃ Option κ :=
    ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
  apply relabel e
  intro S ha hc hn
  let f (z : κ ⊕ Unit → ℂ) := z ∘ Sum.inl
  have hp (i : α) : ConstructibleSet (f '' S i) :=
    (hc i).image (f := f) fun t ↦ PolyOn.coord id _
  obtain ⟨x,hx⟩ := ih _ (fun _ _ h ↦ Set.image_mono (ha h)) hp
    (fun i ↦ (hn i).image f)
  have hf (i : α) : (lineFiber (S i) x).Nonempty := by
    obtain ⟨z,hz,he⟩ := hx i
    refine ⟨z (.inr ()),?_⟩
    change Line.join x _ ∈ S i
    rw [← he, show Line.join (f z) (z (.inr ())) = z by funext t; rcases t with _|⟨⟩ <;> rfl]
    exact hz
  obtain ⟨t,ht⟩ := line (S := fun i ↦ lineFiber (S i) x) (fun _ _ h _ hz ↦ ha h hz)
    hf (fun i ↦ Parameters.fiber_dichotomy (hc i) _)
  exact ⟨Line.join x t,ht⟩

omit [SemilatticeSup α] [Nonempty α] in
/-- Every countable cover of complex affine space by constructible sets
admits a finite subcover. -/
theorem finite_cover {ι : Type} [Fintype ι] {U : α → Set (ι → ℂ)}
    (hc : ∀ a, ConstructibleSet (U a)) (hu : ∀ x, ∃ a, x ∈ U a) :
    ∃ S : Finset α, ∀ x, ∃ a ∈ S, x ∈ U a := by
  classical
  let V (s : Finset α) := {x | ∀ a ∈ s, x ∉ U a}
  have hV (s : Finset α) : ConstructibleSet (V s) := by
    convert constructible_iInter (fun a : s ↦ (hc a.val).compl) using 1
    ext x
    simp [V]
  have hm : Antitone V := fun _ _ h _ hx a ha ↦ hx a (h ha)
  by_contra! h
  obtain ⟨x,hx⟩ := intersections ι V hm hV h
  obtain ⟨a,ha⟩ := hu x
  exact hx {a} a (Finset.mem_singleton_self _) ha

end TerminalGeometry.Uniform

end

end ConstructibleCompact

section UniformPatches

/-!
# A finite constructible cover with prescribed leading monomials

The coefficient functions supplied by the auxiliary variables keep
the rank constant in every degree. On a patch one need only require
the marked generators to remain marked.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Uniform

variable {T I J : Type} [Fintype I] [Fintype J] (F : Maps T I J)

def realized (F : Maps T I J) :=
  {G : Finset (Index I J → ℕ) | ∃ x, Generates (values F x) G}

def patch (G : Finset (Index I J → ℕ)) :=
  {x | ∀ g ∈ G, Marked (values F x) g}

theorem patch_iff {G : Finset (Index I J → ℕ)} (hG : G ∈ realized F) (x : I → ℂ) :
    x ∈ patch F G ↔ Generates (values F x) G := by
  obtain ⟨y,hy⟩ := hG
  exact ⟨hy.transfer (span_values F y x),fun h ↦ h.1⟩

theorem constructible_patch (G : Finset (Index I J → ℕ)) :
    ConstructibleSet (patch F G) := by
  refine constructible_finite_all (s := G) (P := fun x g ↦ Marked (values F x) g)
    fun g _ ↦ ?_
  exact constructible_marked (Pi.evalAlgHom ℂ (fun _ : T ↦ ℂ))
    (fun _ _ h ↦ funext h) (values F) (values_poly F) g

theorem finite_patches :
    ∃ S : Finset (realized F), ∀ x, ∃ G ∈ S, x ∈ patch F G.val := by
  apply finite_cover (U := fun G : realized F ↦ patch F G.val)
    (fun G ↦ constructible_patch F G.val)
  intro x
  obtain ⟨G,hG⟩ := generators (values F x)
  exact ⟨⟨G,x,hG⟩,hG.1⟩

def evaluate : Option T → ((T → ℂ) × ℂ) →ₐ[ℂ] ℂ
  | none => AlgHom.snd ℂ (T → ℂ) ℂ
  | some t => (Pi.evalAlgHom ℂ (fun _ : T ↦ ℂ) t).comp (AlgHom.fst ℂ (T → ℂ) ℂ)

theorem evaluate_ext (x y : (T → ℂ) × ℂ) (h : ∀ t, evaluate t x = evaluate t y) :
    x = y := Prod.ext (funext fun t ↦ h (some t)) (h none)

omit [Fintype J] in
theorem joined_poly (t : Option T) (i : Index I J) :
    PolyOn id (fun z : I ⊕ J → ℂ ↦ evaluate t (joined F (z ∘ Sum.inl) (z ∘ Sum.inr) i)) := by
  cases t with
  | none =>
    rcases i with _|_|j
    · exact PolyOn.const id _
    · exact PolyOn.const id _
    exact PolyOn.coord id (Sum.inr j : I ⊕ J)
  | some t =>
    obtain ⟨p,hp⟩ := values_poly F t i
    refine (PolyOn.eval (y := fun z : I ⊕ J → ℂ ↦ z ∘ Sum.inl)
      (x := id) (fun _ ↦ PolyOn.coord id _) p).congr fun z ↦ ?_
    rw [← show values F (z ∘ Sum.inl) i t =
      MvPolynomial.eval (z ∘ Sum.inl) p from hp _]
    rcases i with _|_|_ <;> rfl

theorem constructible_passes (G : Finset (Index I J → ℕ)) :
    ConstructibleSet {z : I ⊕ J → ℂ | Passes (joined F (z ∘ Sum.inl) (z ∘ Sum.inr)) G} := by
  unfold Passes
  apply constructible_finite_all
  intro g _
  by_cases hg : aux g = 0
  · simp only [hg,true_implies]
    exact constructible_marked evaluate evaluate_ext
      (fun z : I ⊕ J → ℂ ↦ joined F (z ∘ Sum.inl) (z ∘ Sum.inr)) (joined_poly F) g
  simpa only [hg,false_implies,Set.setOf_true] using
    (constructible_univ (ι := I ⊕ J))


open MvPolynomial

/-- The graph of membership in the closure of each individual image.
The family of linear maps need not be algebraic in t. -/
theorem constructible_closure :
    ConstructibleSet {z : I ⊕ J → ℂ | z ∘ Sum.inr ∈ zeroLocus
      (vanishingIdeal (Set.range (fun t ↦ F t (z ∘ Sum.inl))))} := by
  obtain ⟨S,hS⟩ := finite_patches F
  let P (z : I ⊕ J → ℂ) (G : realized F) :=
    z ∘ Sum.inl ∈ patch F G.val ∧ Passes (joined F (z ∘ Sum.inl) (z ∘ Sum.inr)) G.val
  have hp (G : realized F) : ConstructibleSet {z | P z G} :=
    ((constructible_patch F G.val).preimage (f := fun z : I ⊕ J → ℂ ↦ z ∘ Sum.inl)
      (fun _ ↦ PolyOn.coord id _)).inter (constructible_passes F G.val)
  convert constructible_finite_some (s := S) (P := P) (fun G _ ↦ hp G) using 1
  ext z
  constructor
  · intro h
    obtain ⟨G,hG,hp⟩ := hS (z ∘ Sum.inl)
    exact ⟨G,hG,hp,(test_closure F ((patch_iff F G.property _).mp hp) _).mpr h⟩
  rintro ⟨G,_,hG,hy⟩
  exact (test_closure F ((patch_iff F G.property _).mp hG) _).mp hy

end TerminalGeometry.Uniform

end

end UniformPatches

section OrbitClosureGraph

/-!
# The Zariski closure of a varying orbit

Transport by each fixed basis change is linear on the entire tensor
space. The closure below is taken in the second variable only.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Uniform

variable {d : ℕ}

def lawEquiv (d : ℕ) : Law d ≃ₗ[ℂ] (LawIndex d → ℂ) where
  toFun := lawCoordinates
  invFun := lawOfCoordinates
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := lawOfCoordinates_lawCoordinates
  right_inv := lawCoordinates_lawOfCoordinates

def change (d : ℕ) : Maps (Vec d ≃ₗ[ℂ] Vec d) (LawIndex d) (LawIndex d) :=
  fun g ↦ (((lawEquiv d).symm.trans (g.arrowCongr (g.arrowCongr g))).trans (lawEquiv d)).toLinearMap

theorem change_range (x : LawIndex d → ℂ) :
    Set.range (fun g ↦ change d g x) = lawCoordinates '' lawOrbit (lawOfCoordinates x) := by
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,transport_mem g (lawOfCoordinates x),rfl⟩
  rintro ⟨b,⟨g,hg⟩,rfl⟩
  refine ⟨g,?_⟩
  change lawCoordinates (transport g (lawOfCoordinates x)) = lawCoordinates b
  apply congrArg lawCoordinates
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]

def degenerations (d : ℕ) : Fibers.Relation (LawIndex d) (LawIndex d) :=
  fun x ↦ {y | Degenerates (lawOfCoordinates x) (lawOfCoordinates y)}

theorem change_closure (x : LawIndex d → ℂ) :
    zeroLocus (vanishingIdeal (Set.range (fun g ↦ change d g x))) = degenerations d x := by
  rw [change_range]
  ext y
  simp only [degenerations,Set.mem_setOf_eq,Degenerates,lawClosure,equations,
    Set.mem_preimage,lawCoordinates_lawOfCoordinates]

theorem degeneration_graph (d : ℕ) :
    ConstructibleSet (Fibers.graph (degenerations d)) := by
  simpa only [change_closure] using constructible_closure (change d)

end TerminalGeometry.Uniform

end

end OrbitClosureGraph

section ClassRelations

/-!
# Constructible relations on isomorphism classes

A relation is constructible when the set of *all* pairs of tables
representing it is constructible. Thus arbitrary choices of a single
representative per class never enter the definition.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Moduli

abbrev Tensor (H : HF) := LawIndex (radicalDim H)
abbrev Table (H : HF) := Tensor H → ℂ

variable {H K : HF}

/-- A table of the radical in some basis. -/
def Encodes (x : Table H) (a : Classes H) : Prop :=
  ∃ b : Locus H, lawCoordinates b.val = x ∧ ofLaw b = a

theorem encodes_law (b : Locus H) : Encodes (lawCoordinates b.val) (ofLaw b) :=
  ⟨b,rfl,rfl⟩

theorem encodes_rep (a : Classes H) : Encodes (lawCoordinates (rep a).val) a :=
  ⟨_,rfl,ofLaw_rep a⟩

variable {x : Table H} {y : Table K} {a a' : Classes H} {b : Classes K}

theorem Encodes.unique (h : Encodes x a) (h' : Encodes x a') : a = a' := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  exact congrArg ofLaw (Subtype.ext (lawCoordinates_injective (hu.trans hv.symm)))

theorem tables_iff (S : Set (Classes H)) (x : Table H) :
    x ∈ lawCoordinates '' Presentation.laws S ↔ ∃ a ∈ S, Encodes x a := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    let b : Locus H := ⟨u,Presentation.laws_subset S hu⟩
    exact ⟨ofLaw b,(Presentation.mem_laws S b).mp hu,encodes_law b⟩
  rintro ⟨_,h,⟨u,rfl,rfl⟩⟩
  exact ⟨_,(Presentation.mem_laws S u).mpr h,rfl⟩

theorem Encodes.mem_iff (ha : Encodes x a) (S : Set (Classes H)) :
    x ∈ lawCoordinates '' Presentation.laws S ↔ a ∈ S := by
  rw [tables_iff]
  exact ⟨fun ⟨_,h,he⟩ ↦ ha.unique he ▸ h,fun h ↦ ⟨a,h,ha⟩⟩

def pairLaws (R : Classes H → Classes K → Prop) : Fibers.Relation (Tensor H) (Tensor K) :=
  fun x ↦ {y | ∃ a b, Encodes x a ∧ Encodes y b ∧ R a b}

def ConstructibleRel (R : Classes H → Classes K → Prop) :=
  ConstructibleSet (Fibers.graph (pairLaws R))

theorem pair_iff (R : Classes H → Classes K → Prop) (ha : Encodes x a) (hb : Encodes y b) :
    y ∈ pairLaws R x ↔ R a b := by
  constructor
  · rintro ⟨c,d,hc,hd,h⟩
    rwa [ha.unique hc,hb.unique hd]
  exact fun h ↦ ⟨a,b,ha,hb,h⟩

theorem of_affine {P : Table H → Table K → Prop}
    {R : Classes H → Classes K → Prop}
    (hc : ConstructibleSet {z : Tensor H ⊕ Tensor K → ℂ | P (z ∘ Sum.inl) (z ∘ Sum.inr)})
    (hp : ∀ u : Locus H, ∀ v : Locus K,
      P (lawCoordinates u.val) (lawCoordinates v.val) ↔ R (ofLaw u) (ofLaw v)) :
    ConstructibleRel R := by
  have h1 := (constructible_X H).preimage (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)
  have h2 := (constructible_X K).preimage (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inr)
    (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleRel
  convert h1.inter (h2.inter hc) using 1
  ext z
  constructor
  · rintro ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,h⟩
    refine ⟨⟨_,u.property,hu⟩,⟨_,v.property,hv⟩,?_⟩
    exact (show P (z ∘ Sum.inl) (z ∘ Sum.inr) by rw [← hu,← hv]; exact (hp u v).mpr h)
  rintro ⟨⟨u,hu,h1⟩,⟨v,hv,h2⟩,h⟩
  refine ⟨_,_,⟨⟨u,hu⟩,h1,rfl⟩,⟨⟨v,hv⟩,h2,rfl⟩,(hp _ _).mp ?_⟩
  change P (lawCoordinates u) (lawCoordinates v)
  rw [h1,h2]
  exact h

end TerminalGeometry.Moduli

end

end ClassRelations

section RelationCalculus

/-!
# Boolean operations, composition and projection for class relations
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Moduli

variable {H K L : HF} {R S : Classes H → Classes K → Prop}

theorem ConstructibleRel.pull (h : ConstructibleRel R) {ι : Type}
    (f : (ι → ℂ) → Table H) (g : (ι → ℂ) → Table K)
    (hf : ∀ i, PolyOn id (fun z ↦ f z i)) (hg : ∀ i, PolyOn id (fun z ↦ g z i)) :
    ConstructibleSet {z | g z ∈ pairLaws R (f z)} := by
  exact ConstructibleSet.preimage h (f := fun z ↦ Sum.elim (f z) (g z))
    (by rintro (i|j); exact hf i; exact hg j)

theorem ConstructibleRel.flip (h : ConstructibleRel R) :
    ConstructibleRel (fun y x ↦ R x y) := by
  apply of_affine (P := fun y x ↦ y ∈ pairLaws R x)
  · exact h.pull (fun z ↦ z ∘ Sum.inr) (fun z ↦ z ∘ Sum.inl)
      (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  exact fun a b ↦ pair_iff R (encodes_law b) (encodes_law a)

theorem ConstructibleRel.diff (h : ConstructibleRel R) (k : ConstructibleRel S) :
    ConstructibleRel (fun x y ↦ R x y ∧ ¬ S x y) := by
  apply of_affine (P := fun x y ↦ y ∈ pairLaws R x ∧ y ∉ pairLaws S x)
    (ConstructibleSet.diff h k)
  exact fun a b ↦ and_congr (pair_iff R (encodes_law a) (encodes_law b))
    (not_congr (pair_iff S (encodes_law a) (encodes_law b)))

theorem ConstructibleRel.inter (h : ConstructibleRel R) (k : ConstructibleRel S) :
    ConstructibleRel (fun x y ↦ R x y ∧ S x y) := by
  apply of_affine (P := fun x y ↦ y ∈ pairLaws R x ∧ y ∈ pairLaws S x)
    (ConstructibleSet.inter h k)
  exact fun a b ↦ and_congr (pair_iff R (encodes_law a) (encodes_law b))
    (pair_iff S (encodes_law a) (encodes_law b))

theorem ConstructibleRel.comp {Q : Classes K → Classes L → Prop}
    (h : ConstructibleRel R) (k : ConstructibleRel Q) :
    ConstructibleRel (fun x z ↦ ∃ y, R x y ∧ Q y z) := by
  let A := (Tensor H ⊕ Tensor L) ⊕ Tensor K
  let x (z : A → ℂ) (i : Tensor H) := z (.inl (.inl i))
  let y (z : A → ℂ) (i : Tensor K) := z (.inr i)
  let u (z : A → ℂ) (i : Tensor L) := z (.inl (.inr i))
  have h1 := h.pull x y (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have h2 := k.pull y u (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleRel
  convert (h1.inter h2).project using 1
  ext z
  constructor
  · rintro ⟨a,c,ha,hc,b,hab,hbc⟩
    exact ⟨_,⟨a,b,ha,encodes_rep b,hab⟩,b,c,encodes_rep b,hc,hbc⟩
  rintro ⟨_,⟨a,b,ha,hb,hab⟩,c,d,hc,hd,hcd⟩
  obtain rfl := hb.unique hc
  exact ⟨a,d,ha,hd,b,hab,hcd⟩

theorem ConstructibleRel.section_right (h : ConstructibleRel R) (a : Classes H) :
    Constructible {b | R a b} := by
  let f (_ : Table K) := lawCoordinates (rep a).val
  unfold Constructible
  convert h.pull f id (fun _ ↦ PolyOn.const id _) (fun _ ↦ PolyOn.coord id _) using 1
  ext x
  rw [tables_iff]
  exact ⟨fun ⟨b,hab,hb⟩ ↦ ⟨a,b,encodes_rep a,hb,hab⟩,
    fun ⟨_,b,ha,hb,hab⟩ ↦ ⟨b,ha.unique (encodes_rep a) ▸ hab,hb⟩⟩

theorem ConstructibleRel.preimage (h : ConstructibleRel R) {U : Set (Classes K)}
    (k : Constructible U) : Constructible {a | ∃ b ∈ U, R a b} := by
  have hU := ConstructibleSet.preimage k (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inr)
    (fun _ ↦ PolyOn.coord id _)
  unfold Constructible
  convert (ConstructibleSet.inter h hU).project using 1
  ext x
  rw [tables_iff]
  constructor
  · rintro ⟨a,⟨b,hb,hab⟩,ha⟩
    exact ⟨_,⟨a,b,ha,encodes_rep b,hab⟩,((encodes_rep b).mem_iff U).mpr hb⟩
  rintro ⟨_,⟨a,b,ha,hb,hab⟩,hU⟩
  exact ⟨a,⟨b,(hb.mem_iff U).mp hU,hab⟩,ha⟩

end TerminalGeometry.Moduli

end

end RelationCalculus

section HasseRelation

/-!
# Constructibility of the specialization and cover relations

For every Hilbert function, the graph of each of the three relations
is constructible on pairs of radical tables. The direction in each
case is source to specialization.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Moduli

variable {H K : HF}

theorem ConstructibleRel.congr {R S : Classes H → Classes K → Prop} (h : ConstructibleRel R)
    (he : ∀ a b, R a b ↔ S a b) : ConstructibleRel S :=
  (show R = S from funext fun a ↦ funext fun b ↦ propext (he a b)) ▸ h

theorem specialization_graph (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ b ≤ a) := by
  refine of_affine (P := fun x y ↦ y ∈ Uniform.degenerations _ x)
    (Uniform.degeneration_graph _) ?_
  intro u v
  simp only [Uniform.degenerations,Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates,
    ofLaw_le_iff]

theorem isomorphism_graph (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ a = b) :=
  ((specialization_graph H).flip.inter (specialization_graph H)).congr
    fun _ _ ↦ le_antisymm_iff.symm

theorem strict_specialization_graph (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ b < a) :=
  ((specialization_graph H).diff (specialization_graph H).flip).congr
    fun _ _ ↦ lt_iff_le_not_ge.symm

/-- The full graph is constructible even when both projections have
positive-dimensional families of classes as fibers. -/
theorem hasse_graph (H : HF) : ConstructibleRel (Arrow (P := Classes H)) := by
  have h := strict_specialization_graph H
  apply (h.diff (h.comp h)).congr
  intro a b
  exact ⟨fun ⟨hlt,hn⟩ ↦ ⟨hlt,fun c hbc hca ↦ hn ⟨c,hca,hbc⟩⟩,
    fun ha ↦ ⟨ha.1,fun ⟨_,hca,hbc⟩ ↦ ha.2 hbc hca⟩⟩

theorem constructible_targets (a : Classes H) : Constructible {b | Arrow a b} :=
  (hasse_graph H).section_right a

theorem constructible_sources (b : Classes H) : Constructible {a | Arrow a b} :=
  (hasse_graph H).flip.section_right b

theorem constructible_generizations (b : Classes H) : Constructible (Set.Ici b) :=
  (specialization_graph H).flip.section_right b

theorem constructible_above (b : Classes H) : Constructible (Set.Ioi b) :=
  (strict_specialization_graph H).flip.section_right b

end TerminalGeometry.Moduli

end

end HasseRelation

section BoundaryComponents

/-!
# Each outgoing Hasse arrow labels a component of the orbit boundary

It suffices to assume that the given vertex has finitely many outgoing
arrows. We count the components with their source orbit remembered.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Moduli

variable {H : HF}

abbrev Targets (a : Classes H) := {b : Classes H // Arrow a b}

theorem max_target {a : Classes H} (b : Set.Iio a) :
    IsMax b ↔ Arrow a b.val := by
  rw [isMax_iff_forall_not_lt]
  exact ⟨fun h ↦ ⟨b.property,fun z hb hz ↦ h ⟨z,hz⟩ hb⟩,
    fun h z hz ↦ h.2 hz z.property⟩

def targetMaxima (a : Classes H) : Targets a ≃ {b : Set.Iio a // IsMax b} where
  toFun b := ⟨⟨b.val,b.property.1⟩,(max_target _).mpr b.property⟩
  invFun b := ⟨b.val.val,(max_target _).mp b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_targets_iff (a : Classes H) :
    Finite (Targets a) ↔
      ∀ U ∈ irreducibleComponents (Set.Iio a), ∃ b : Set.Iio a, closure {b} = U := by
  rw [← finite_maxima_iff]
  exact (targetMaxima a).finite_iff

def targetComponents (a : Classes H) [Finite (Targets a)] :
    Targets a ≃ ↥(irreducibleComponents (Set.Iio a)) := by
  haveI := Finite.of_equiv _ (targetMaxima a)
  exact (targetMaxima a).trans (maximalComponents _)

theorem targetComponents_apply (a : Classes H) [Finite (Targets a)] (b : Targets a) :
    (targetComponents a b).val = {z : Set.Iio a | z.val ≤ b.val} := rfl

def lawBoundary (a : Classes H) := LawSpace.classOf ⁻¹' Set.Iio a

def idealBoundary (a : Classes H) := Presentation.classOf ⁻¹' Set.Iio a

theorem lawBoundary_eq (a : Classes H) :
    lawBoundary a = closure (LawSpace.classOf ⁻¹' {a}) \ (LawSpace.classOf ⁻¹' {a}) := by
  rw [← closure_laws,closure_singleton]
  ext b
  change b.classOf < a ↔ b.classOf ≤ a ∧ b.classOf ≠ a
  exact lt_iff_le_and_ne

theorem idealBoundary_eq (a : Classes H) :
    idealBoundary a = closure (Presentation.fiber a) \ Presentation.fiber a := by
  ext K
  rw [Set.mem_diff,Presentation.mem_orbit_closure]
  change Presentation.classOf K < a ↔ Presentation.classOf K ≤ a ∧ Presentation.classOf K ≠ a
  exact lt_iff_le_and_ne

def targetLaws (a : Classes H) [Finite (Targets a)] :
    Targets a ≃ ↥(irreducibleComponents (lawBoundary a)) :=
  (targetComponents a).trans (lawSubsetComponents _).symm

def targetIdeals (a : Classes H) [Finite (Targets a)] :
    Targets a ≃ ↥(irreducibleComponents (idealBoundary a)) :=
  (targetComponents a).trans (idealSubsetComponents _).symm

theorem targetLaws_apply (a : Classes H) [Finite (Targets a)] (b : Targets a) :
    (targetLaws a b).val = {z : lawBoundary a | z.val.classOf ≤ b.val} := rfl

theorem targetIdeals_apply (a : Classes H) [Finite (Targets a)] (b : Targets a) :
    (targetIdeals a b).val = {z : idealBoundary a | Presentation.classOf z.val ≤ b.val} := rfl

end TerminalGeometry.Moduli

end

end BoundaryComponents

section MaximalStrata

/-!
# Cardinality of the maximal classes of a constructible union of orbits

In an infinite set of maximal classes, a highest infinite stratum
is still constructible. Applied to an orbit boundary, this gives a
dichotomy for the number of immediate degenerations.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Moduli

variable {H : HF} {S T : Set (Classes H)}

/-- Maximal classes, viewed inside the ambient space. -/
def maxima (S : Set (Classes H)) := {a | Maximal (· ∈ S) a}

def maximaEquiv (S : Set (Classes H)) : ↥(maxima S) ≃ {a : S // IsMax a} where
  toFun a := ⟨⟨a.val,a.property.1⟩,fun b h ↦ a.property.2 b.property h⟩
  invFun a := ⟨a.val.val,a.val.property,fun b hb h ↦ a.property (b := ⟨b,hb⟩) h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On a fixed stratum remove precisely the closures of higher maxima. -/
theorem maxima_stratum (S : Set (Classes H)) (j : ℕ) :
    maxima S ∩ stratum H j = (S ∩ stratum H j) \
      ⋃ a ∈ {a ∈ maxima S | j < orbitDimension a}, Set.Iic a := by
  ext a
  constructor
  · rintro ⟨ha,hj⟩
    refine ⟨⟨ha.1,hj⟩,fun h ↦ ?_⟩
    obtain ⟨b,⟨hb,hb'⟩,hab⟩ := Set.mem_iUnion₂.mp h
    have e : a = b := le_antisymm hab (ha.2 hb.1 hab)
    exact hb'.ne (hj.symm.trans (congrArg orbitDimension e))
  rintro ⟨⟨ha,hj⟩,h⟩
  refine ⟨⟨ha,fun b hb hab ↦ ?_⟩,hj⟩
  by_contra hba
  obtain ⟨c,hc,hbc⟩ := relative_above (⟨b,hb⟩ : S)
  have hac : a < c.val := lt_of_lt_of_le (lt_of_le_not_ge hab hba) hbc
  exact h (Set.mem_iUnion₂.mpr ⟨c.val,⟨((maximaEquiv S).symm ⟨c,hc⟩).property,
    lt_of_eq_of_lt hj.symm (dimension_strictMono H hac)⟩,hac.le⟩)

theorem infinite_maxima_stratum (hs : Constructible S) (hi : (maxima S).Infinite) :
    ∃ j, Constructible (maxima S ∩ stratum H j) ∧ (maxima S ∩ stratum H j).Infinite := by
  obtain ⟨j,hj,h⟩ := extreme_dim hi id
  refine ⟨j,?_,hj⟩
  rw [maxima_stratum]
  exact (hs.inter (constructible_stratum H j)).diff (constructible_closed
    (h.isClosed_biUnion fun a _ ↦ by rw [← closure_singleton]; exact isClosed_closure))


theorem maxima_continuum (hs : Constructible S) (hi : Infinite {a : S // IsMax a}) :
    Nonempty ({a : S // IsMax a} ≃ ℂ) := by
  obtain ⟨_,hc,hu⟩ := infinite_maxima_stratum hs
    (Set.infinite_coe_iff.mp ((maximaEquiv S).infinite_iff.mpr hi))
  obtain ⟨e⟩ := continuum_of_subset Set.inter_subset_left (hc.continuum hu)
  exact ⟨(maximaEquiv S).symm.trans e⟩

theorem target_set (a : Classes H) :
    maxima (Set.Iio a) = {b | Arrow a b} := by
  ext b
  exact ⟨fun h ↦ (max_target (⟨b,h.1⟩ : Set.Iio a)).mp
    ((maximaEquiv _ ⟨b,h⟩).property),fun h ↦
    ((maximaEquiv (Set.Iio a)).symm ((targetMaxima a) ⟨b,h⟩)).property⟩

theorem targets_continuum (a : Classes H) [Infinite (Targets a)] :
    Nonempty (Targets a ≃ ℂ) := by
  obtain ⟨e⟩ := maxima_continuum (constructible_closed (boundary_closed a))
    ((targetMaxima a).infinite_iff.mp inferInstance)
  exact ⟨(targetMaxima a).trans e⟩

theorem targets_iff_no_dense (a : Classes H) :
    Nonempty (Targets a ≃ ℂ) ↔
      ∃ U ∈ irreducibleComponents (Set.Iio a), ∀ b : Set.Iio a, closure {b} ≠ U := by
  have h : Nonempty (Targets a ≃ ℂ) ↔ ¬ Finite (Targets a) :=
    ⟨fun he ↦ not_finite_iff_infinite.mpr (he.some.infinite_iff.mpr inferInstance),
      fun hn ↦ @targets_continuum H a (not_finite_iff_infinite.mp hn)⟩
  simp only [h,finite_targets_iff,not_forall,not_exists,exists_prop,ne_eq]

theorem excess_in_boundary {a : Classes H} {j : ℕ} (hi : S.Infinite)
    (hs : S ⊆ stratum H j) (hb : S ⊆ Set.Iio a) :
    j + 2 ≤ orbitDimension a := by
  have h := lt_of_le_of_lt ((positive_excess hi hs).trans (lawDim_mono (laws_mono hb)))
    (law_boundary_dim a)
  rw [orbitDimension_spec] at h
  exact Nat.succ_le_of_lt (lt_of_not_ge (fun hu ↦ h.not_ge (natDim_le_natDim.mpr hu)))

/-- In particular the codimension-one part of any boundary consists of
only finitely many orbits. -/
theorem finite_drop_one (a : Classes H) :
    {b ∈ Set.Iio a | orbitDimension b + 1 = orbitDimension a}.Finite := by
  by_contra hn
  obtain ⟨j,h⟩ := infinite_stratum hn
  have hd := excess_in_boundary (a := a) h Set.inter_subset_right (fun _ hb ↦ hb.1.1)
  obtain ⟨b,⟨_,he⟩,(hj : orbitDimension b = j)⟩ := h.nonempty
  omega

/-- The infinite case is witnessed by a constructible set of covers,
all of the same dimension drop, necessarily at least two. -/
theorem continuum_drop (a : Classes H) [Infinite (Targets a)] :
    ∃ j, j + 2 ≤ orbitDimension a ∧
      Constructible ({b | Arrow a b} ∩ stratum H j) ∧
      Nonempty (↥({b | Arrow a b} ∩ stratum H j) ≃ ℂ) := by
  obtain ⟨j,hc,hi⟩ := infinite_maxima_stratum (constructible_closed (boundary_closed a))
    (Set.infinite_coe_iff.mp ((maximaEquiv _).infinite_iff.mpr
      ((targetMaxima a).infinite_iff.mp inferInstance)))
  rw [target_set] at hc hi
  exact ⟨j,excess_in_boundary hi Set.inter_subset_right (fun _ hb ↦ hb.1.1),hc,hc.continuum hi⟩

end TerminalGeometry.Moduli

end

end MaximalStrata

section OpenClasses

/-!
# Open orbits in a boundary

An individual arrow represents a boundary component exactly when
its target orbit is open in the boundary. This applies to every drop
of one, without assuming that the source has finite outdegree.
-/

noncomputable section
open HilbertModality Topology
namespace TerminalGeometry

/-- A locally closed point in a space with finitely many components
is open precisely when it is the generic point of a component. -/
theorem open_point_iff {X : Type*} [TopologicalSpace X] {x : X}
    (hf : (irreducibleComponents X).Finite) (hl : IsLocallyClosed ({x} : Set X)) :
    IsOpen ({x} : Set X) ↔ closure {x} ∈ irreducibleComponents X := by
  constructor
  · intro ho
    refine ⟨isIrreducible_singleton.closure,?_⟩
    intro U hU hi y hy
    rw [mem_closure_iff]
    intro V hv hy'
    obtain ⟨z,_,hz,hz'⟩ := hU.2 _ _ hv ho ⟨y,hy,hy'⟩ ⟨x,hi (subset_closure rfl),rfl⟩
    exact ⟨z,hz,hz'⟩
  intro hc
  obtain ⟨A,B,ha,hb,hx⟩ := hl
  let F := irreducibleComponents X \ {closure {x}}
  have hf' : F.Finite := hf.diff
  have h : IsClosed (⋃ V ∈ F, V) := hf'.isClosed_biUnion (fun V hV ↦
    isClosed_of_mem_irreducibleComponents _ hV.1)
  suffices {x} = A ∩ (⋃ V ∈ F, V)ᶜ by rw [this]; exact ha.inter h.isOpen_compl
  ext y
  constructor
  · intro hxy
    have e : y = x := hxy
    subst y
    have hx' : x ∈ A ∩ B := hx ▸ Set.mem_singleton x
    refine ⟨hx'.1,fun h ↦ ?_⟩
    obtain ⟨U,⟨hu,hn⟩,hy⟩ := Set.mem_iUnion₂.mp h
    have hi := closure_minimal (Set.singleton_subset_iff.mpr hy)
      (isClosed_of_mem_irreducibleComponents U hu)
    exact hn (Set.Subset.antisymm (hc.2 hu.1 hi) hi)
  rintro ⟨hy,h⟩
  have he : irreducibleComponent y = closure {x} := by
    by_contra hn
    exact h (Set.mem_iUnion₂.mpr ⟨_,⟨irreducibleComponent_mem_irreducibleComponents y,hn⟩,
      mem_irreducibleComponent⟩)
  rw [hx]
  exact ⟨hy,closure_minimal (hx.symm ▸ Set.inter_subset_right) hb (he ▸ mem_irreducibleComponent)⟩

namespace Moduli

variable {H : HF} {S : Set (Classes H)}

theorem open_class_iff (a : S) :
    IsOpen ({a} : Set S) ↔ Set.Iic a ∈ irreducibleComponents S := by
  rw [← relative_closure]
  apply open_point_iff (components_finite S)
  have he : ({a} : Set S) = Subtype.val ⁻¹' {a.val} := by
    ext b
    exact Subtype.ext_iff
  rw [he]
  exact (locallyClosed a.val).preimage continuous_subtype_val

theorem open_classes_finite (S : Set (Classes H)) :
    {a : S | IsOpen ({a} : Set S)}.Finite := by
  letI := (components_finite S).to_subtype
  let f : {a : S // IsOpen ({a} : Set S)} → ↥(irreducibleComponents S) :=
    fun a ↦ ⟨Set.Iic a.val,(open_class_iff a.val).mp a.property⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f
    (fun _ _ h ↦ Subtype.ext (Set.Iic_injective (congrArg Subtype.val h))))

theorem irreducible_iff_prime (S : Set (Classes H)) :
    IsIrreducible S ↔ (equations (Presentation.laws S)).IsPrime := by
  rw [← irreducible_preimage (quotient_laws H) (open_laws H) law_fiber,
    LawSpace.irreducible,LawSpace.val_image]

theorem open_of_full_dim (a : S) (hd : lawDim (Presentation.laws S) ≤ lawDim (orbit a.val)) :
    IsOpen ({a} : Set S) := by
  refine (open_class_iff a).mpr ⟨relative_irreducible a,?_⟩
  intro U hu hi
  let T := Subtype.val '' U
  have hp : (equations (Presentation.laws T)).IsPrime :=
    (irreducible_iff_prime T).mp (hu.image _ continuous_subtype_val.continuousOn)
  have ha : a.val ∈ T := Set.mem_image_of_mem _ (hi (le_refl a))
  have he : Presentation.laws T ⊆ lawClosure (orbit a.val) := by
    by_contra hn
    have hs : T ⊆ S := Subtype.coe_image_subset _ _
    exact (lawDim_lt_of_prime hp ((orbit_in_laws ha).trans (subset_lawClosure _)) hn).not_ge
      ((lawDim_mono (laws_mono hs)).trans hd)
  intro b hb
  obtain ⟨c,hc⟩ := LawSpace.surjective H b.val
  show b.val ≤ a.val
  rw [← Set.mem_Iic,← closure_singleton,← hc,mem_closure,Presentation.laws_singleton]
  apply he
  apply (Presentation.mem_laws _ c.locus).mpr
  show c.classOf ∈ T
  rw [hc]
  exact Set.mem_image_of_mem _ hb


theorem open_drop_one {a : Classes H} (b : Set.Iio a)
    (hd : orbitDimension a = orbitDimension b.val + 1) :
    IsOpen ({b} : Set (Set.Iio a)) := by
  apply open_of_full_dim
  obtain ⟨n,hn⟩ := lawDim_eq_nat (show (Presentation.laws (Set.Iio a)).Nonempty from
    ⟨_,orbit_in_laws b.property (lawOrbit_refl (rep b.val).val)⟩)
  rw [hn,orbitDimension_spec,natDim_le_natDim]
  have h := (law_boundary_dim a).not_ge
  rw [hn,orbitDimension_spec,hd,natDim_le_natDim] at h
  omega

theorem boundary_components_of_open {a : Classes H} (b : Set.Iio a)
    (ho : IsOpen ({b} : Set (Set.Iio a))) :
    Arrow a b.val ∧
    {z : lawBoundary a | z.val.classOf ≤ b.val} ∈ irreducibleComponents (lawBoundary a) ∧
    {z : idealBoundary a | Presentation.classOf z.val ≤ b.val} ∈
      irreducibleComponents (idealBoundary a) := by
  have hc := (open_class_iff b).mp ho
  exact ⟨(max_target b).mp (relative_max b hc),
    ((lawSubsetComponents _).symm ⟨_,hc⟩).property,
    ((idealSubsetComponents _).symm ⟨_,hc⟩).property⟩

/-- A codimension-one target represents a component in both models
even if the source also has infinitely many other targets. -/
theorem drop_one_both {a b : Classes H} (h : b ≤ a)
    (hd : orbitDimension a = orbitDimension b + 1) :
    Arrow a b ∧
    {z : lawBoundary a | z.val.classOf ≤ b} ∈ irreducibleComponents (lawBoundary a) ∧
    {z : idealBoundary a | Presentation.classOf z.val ≤ b} ∈
      irreducibleComponents (idealBoundary a) :=
  boundary_components_of_open (⟨b,(arrow_of_drop h hd).1⟩ : Set.Iio a) (open_drop_one _ hd)

theorem all_open_iff (S : Set (Classes H)) :
    (∀ a : S, IsMax a → IsOpen ({a} : Set S)) ↔ Finite {a : S // IsMax a} := by
  constructor
  · intro h
    exact Set.finite_coe_iff.mpr ((open_classes_finite S).subset (fun _ ha ↦ h _ ha))
  intro hf a ha
  exact (open_class_iff a).mpr ((relative_component_iff a).mpr ha)

/-- One immediate target which fails to have open orbit in the
boundary forces continuum many immediate targets. -/
theorem targets_iff_nonopen (a : Classes H) :
    Nonempty (Targets a ≃ ℂ) ↔
      ∃ b : Set.Iio a, Arrow a b.val ∧ ¬ IsOpen ({b} : Set (Set.Iio a)) := by
  rw [targets_iff_no_dense]
  have h := (all_open_iff (Set.Iio a)).trans (finite_maxima_iff _)
  simpa only [max_target,not_forall,not_exists,exists_prop,ne_eq] using (not_congr h).symm

end Moduli
end TerminalGeometry

end

end OpenClasses

section FullFamilies

/-!
# Dense families and greatest vertices in an irreducible locus
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF}

theorem dense_in_iff {S T : Set (Classes H)} (hs : S ⊆ T) (ht : IsIrreducible T) :
    T ⊆ closure S ↔ familyDimension S = familyDimension T := by
  constructor
  · intro hc
    have he := Set.Subset.antisymm (closure_mono hs) (closure_minimal hc isClosed_closure)
    rw [← familyDimension_closure S,he,familyDimension_closure]
  intro he
  have hp := (Moduli.irreducible_iff_prime _).mp ht
  have hin : laws T ⊆ lawClosure (laws S) := by
    by_contra hn
    have hl := lawDim_lt_of_prime hp ((Moduli.laws_mono hs).trans (subset_lawClosure _)) hn
    rw [family_shift,family_shift,he] at hl
    exact lt_irrefl _ hl
  intro a ha
  obtain ⟨b,rfl⟩ := LawSpace.surjective H a
  exact (Moduli.mem_closure _ b).mpr (hin ((mem_laws _ b.locus).mpr ha))

variable (hi : IsIrreducible (Set.univ : Set (Classes H))) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)

include hi hd

theorem greatest_iff (a : Classes H) : IsTop a ↔ fiberDimension a = d := by
  have h := dense_in_iff (Set.subset_univ {a}) hi
  rw [Moduli.closure_singleton,family_singleton,hd,natDim_injective.eq_iff] at h
  exact (show IsTop a ↔ Set.univ ⊆ Set.Iic a from
    ⟨fun ht y _ ↦ ht y,fun hs y ↦ hs (Set.mem_univ y)⟩).trans h

theorem greatest_exists_iff : (∃ a : Classes H, IsTop a) ↔ maxFiber H = d := by
  have hn : Nonempty (Classes H) := ⟨hi.1.choose⟩
  constructor
  · rintro ⟨a,ha⟩
    exact le_antisymm (maxFiber_bound hn hd)
      (((greatest_iff hi hd a).mp ha).symm.trans_le (le_maxFiber a))
  intro he
  obtain ⟨a,ha⟩ := topLevel_nonempty hn
  exact ⟨a,(greatest_iff hi hd a).mpr ((show fiberDimension a = _ from ha).trans he)⟩

end TerminalGeometry.Presentation

end

end FullFamilies
