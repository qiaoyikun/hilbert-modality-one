import HilbertModality.Terminal.Closure
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin

section ConjugateOrder

/-!
# Field automorphisms of the specialization poset

Twisting every entry of a radical table is independent of the choice
of the table. The induced permutation preserves and reflects orbit
closure, by transporting the coefficients of each equation.
-/

noncomputable section
open HilbertModality MvPolynomial TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable (σ : ℂ ≃+* ℂ) {d : ℕ} {H : HF}

theorem conjugate_cancel (b : Law d) : conjugate σ.symm (conjugate σ b) = b := by
  apply lawCoordinates_injective
  rw [coord_conjugate,coord_conjugate]
  funext i
  exact σ.symm_apply_apply _

private theorem pull_equation {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    σ.symm (eval (σ ∘ x) p) = eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) p) := by
  rw [eval_map,← RingEquiv.coe_toRingHom σ.symm,eval₂_comp]
  rw [show (σ.symm : ℂ →+* ℂ) ∘ σ ∘ x = x from funext fun i ↦ σ.symm_apply_apply _]

theorem conjugate_specialization {a b : Law d} (h : Degenerates a b) :
    Degenerates (conjugate σ a) (conjugate σ b) := by
  refine mem_lawClosure.mpr fun p hp ↦ σ.symm.injective ?_
  rw [map_zero,coord_conjugate,pull_equation]
  apply mem_lawClosure.mp h
  refine mem_equations.mpr fun c hc ↦ ?_
  rw [← pull_equation,← coord_conjugate,mem_equations.mp hp _ (conjugate_orbit σ hc),map_zero]

theorem conjugate_specialization_iff (a b : Law d) :
    Degenerates (conjugate σ a) (conjugate σ b) ↔ Degenerates a b :=
  ⟨fun h ↦ by simpa only [conjugate_cancel] using conjugate_specialization σ.symm h,
    conjugate_specialization σ⟩

def twistClass (a : Classes H) : Classes H :=
  ofLaw ⟨conjugate σ (rep a).val,conjugate_locus σ (rep a).property⟩

theorem twistClass_law (b : Locus H) :
    twistClass σ (ofLaw b) = ofLaw (H := H) ⟨conjugate σ b.val,conjugate_locus σ b.property⟩ :=
  (ofLaw_eq_iff _ _).mpr (conjugate_orbit σ (lawOrbit_symm (rep_ofLaw_orbit b)))

theorem twistClass_cancel (a : Classes H) :
    twistClass σ.symm (twistClass σ a) = a := by
  obtain ⟨b,rfl⟩ := ofLaw_surjective H a
  rw [twistClass_law,twistClass_law]
  exact congrArg ofLaw (Subtype.ext (conjugate_cancel σ _))

def twistOrder (H : HF) : Classes H ≃o Classes H where
  toFun := twistClass σ
  invFun := twistClass σ.symm
  left_inv := twistClass_cancel σ
  right_inv := twistClass_cancel σ.symm
  map_rel_iff' := by
    intro a b
    change ofLaw _ ≤ ofLaw _ ↔ a ≤ b
    rw [ofLaw_le_iff,le_iff]
    exact conjugate_specialization_iff _ _ _

theorem twist_encodes {x : Table H} {a : Classes H} (h : Encodes x a) :
    Encodes (σ ∘ x) (twistOrder σ H a) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨_,coord_conjugate σ u.val,(twistClass_law σ u).symm⟩


theorem twist_arrow (a b : Classes H) :
    Arrow (twistOrder σ H a) (twistOrder σ H b) ↔ Arrow a b :=
  apply_covBy_apply_iff (twistOrder σ H)

theorem encodes_iff_tables {x : Table H} {a : Classes H} :
    Encodes x a ↔ x ∈ tablesOf a := by
  rw [tablesOf_eq]
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨u.val,(eq_ofLaw_iff _ u).mp rfl,rfl⟩
  rintro ⟨b,hb,rfl⟩
  let u : Locus H := ⟨b,orbit_subset a hb⟩
  exact ⟨u,rfl,((eq_ofLaw_iff a u).mpr hb).symm⟩

variable {σ} {k : Subfield ℂ} {B : Set ℂ}

theorem Fixes.class_of_table (hσ : Fixes k B σ) {x : Table H} {a : Classes H}
    (hx : Encodes x a) (hb : Set.range x ⊆ B) : twistOrder σ H a = a := by
  have h := twist_encodes σ hx
  rw [show σ ∘ x = x from funext fun i ↦ hσ.2 _ (hb (Set.mem_range_self i))] at h
  exact h.unique hx

theorem Fixes.dimension (hσ : Fixes k B σ) (a : Classes H) :
    orbitDimension (twistOrder σ H a) = orbitDimension a := by
  let S := stratum H (orbitDimension a)
  have hx := ((encodes_rep a).mem_iff S).mpr (show a ∈ S from rfl)
  apply ((twist_encodes σ (encodes_rep a)).mem_iff S).mp
  unfold S at *
  rw [laws_stratum] at hx ⊢
  exact locus_stable k H _ σ (hσ.mono (Set.empty_subset _)) _ hx

end TerminalGeometry.Parameters

end

end ConjugateOrder

section DefinedWitness

/-!
# Small witnesses for constructible conditions on classes

For a constructible set of classes preserved by all automorphisms over
k and B, nonemptiness gives a witness using at most the transcendence
degree of B. At algebraic parameters one gets an algebraic witness.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {H : HF} {S : Set (Classes H)}

def FixedFamily (k : Subfield ℂ) (B : Set ℂ) (S : Set (Classes H)) : Prop :=
  ∀ σ, Fixes k B σ → ∀ a ∈ S, twistOrder σ H a ∈ S

theorem FixedFamily.stable (h : FixedFamily k B S) :
    Stable k B (lawCoordinates '' Presentation.laws S) := by
  intro σ hσ x hx
  obtain ⟨a,ha,he⟩ := (tables_iff S x).mp hx
  exact ((twist_encodes σ he).mem_iff S).mpr (h σ hσ a ha)

theorem FixedFamily.witness (h : FixedFamily k B S) (hb : B.Finite)
    (hc : Constructible S) (hn : S.Nonempty) :
    ∃ a ∈ S, count k a ≤ trSize k B := by
  obtain ⟨b,hb'⟩ := hn
  have he := ((encodes_rep b).mem_iff S).mpr hb'
  obtain ⟨x,hx,hl⟩ := h.stable.algebraic_point hc ⟨_,he⟩
  obtain ⟨a,ha,hy⟩ := (tables_iff _ _).mp hx
  exact ⟨a,ha,(count_le_table k (encodes_iff_tables.mp hy)).trans
    (trSize_le_of_subset k hb hl)⟩

theorem FixedFamily.algebraic_witness (h : FixedFamily k B S) (hb : B.Finite)
    (ha : B ⊆ fieldOf k ∅) (hc : Constructible S) (hn : S.Nonempty) :
    ∃ a ∈ S, count k a = 0 := by
  obtain ⟨a,hs,hc⟩ := h.witness hb hc hn
  exact ⟨a,hs,Nat.eq_zero_of_le_zero
    ((hc.trans (trSize_le_of_subset k Set.finite_empty ha)).trans_eq (trSize_empty k))⟩

theorem parameters_for_tuple {ι : Type*} [Finite ι] (x : ι → Classes H)
    (hx : ∀ i, count k (x i) = 0) :
    ∃ B : Set ℂ, B.Finite ∧ B ⊆ fieldOf k ∅ ∧
      ∀ σ, Fixes k B σ → ∀ i, twistOrder σ H (x i) = x i := by
  choose t ht ha using fun i ↦ count_zero_table k (hx i)
  let B := ⋃ i, Set.range (t i)
  refine ⟨B,Set.finite_iUnion (fun i ↦ Set.finite_range _),?_,?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hz
    exact (mem_algebraic_iff k).mpr (ha i j)
  intro σ hσ i
  exact hσ.class_of_table (encodes_iff_tables.mpr (ht i)) (Set.subset_iUnion (fun i ↦ Set.range (t i)) i)

end TerminalGeometry.Parameters

end

end DefinedWitness

section MinimumTable

/-!
# Minimum coordinates of a class

A table on a finite section over the base field is algebraic over
every other table of its class. This gives a single choice that
minimizes the number of parameters after adding any further finite
list of parameters to the base.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {a : Classes H} {x y : Table H} {B C : Set ℂ}

/-- The entries of a minimum table are algebraic over the entries
of every other radical table of the same algebra. -/
structure MinimumTable (k : Subfield ℂ) (a : Classes H) (x : Table H) : Prop where
  mem : x ∈ tablesOf a
  small : ∀ y ∈ tablesOf a, Set.range x ⊆ fieldOf k (Set.range y)

theorem rel_table (k : Subfield ℂ) (hx : x ∈ tablesOf a) :
    rel (radicalDim H) x = tablesOf a :=
  (law_invariant k _).same _ _ hx

theorem minimum_table (k : Subfield ℂ) (a : Classes H) :
    ∃ x, MinimumTable k a x := by
  obtain ⟨_,ht,x,hx,ha,_⟩ := representative k (a := a) (j := orbitDimension a) rfl
  refine ⟨x,ha,fun y hy ↦ ?_⟩
  have he := (law_invariant k _).over_point y
  rw [rel_table k hy] at he
  exact coordinates_algebraic he ht.stable (ht.finite _) ⟨ha,hx⟩


theorem fieldOf_le (h : B ⊆ fieldOf k C) : fieldOf k B ≤ fieldOf k C := by
  change (fieldOf k B : Set ℂ) ⊆ fieldOf k C
  rw [fieldOf_eq,fieldOf_eq]
  rw [fieldOf_eq] at h
  exact Matroid.closure_subset_closure_of_subset_closure h

theorem MinimumTable.field_le (hx : MinimumTable k a x) (hy : y ∈ tablesOf a) :
    fieldOf k (Set.range x) ≤ fieldOf k (Set.range y) :=
  fieldOf_le (hx.small _ hy)

theorem MinimumTable.rank_le (hx : MinimumTable k a x) (hy : y ∈ tablesOf a)
    (hB : B.Finite) :
    trSize k (B ∪ Set.range x) ≤ trSize k (B ∪ Set.range y) := by
  apply trSize_le_of_subset k (hB.union (Set.finite_range y))
  exact Set.union_subset (Set.subset_union_left.trans (subset_fieldOf k _))
    (fun _ h ↦ fieldOf_mono k Set.subset_union_right (hx.small _ hy h))

theorem MinimumTable.rank (hx : MinimumTable k a x) :
    trSize k (Set.range x) = count k a := by
  obtain ⟨y,hy,he⟩ := (count_isLeast k a).1
  exact le_antisymm ((trSize_le_of_subset k (Set.finite_range y) (hx.small y hy)).trans_eq he)
    (count_le_table k hx.mem)

theorem MinimumTable.add_rankAt (hx : MinimumTable k a x)
    (hy : y ∈ tablesOf a) :
    count k a + rankAt k (Set.range x) y = trSize k (Set.range y) := by
  rw [← hx.rank,rankAt_add k (Set.finite_range x)]
  exact le_antisymm (trSize_le_of_subset k (Set.finite_range y)
    (Set.union_subset (hx.small _ hy) (subset_fieldOf k _)))
    (trSize_mono k ((Set.finite_range x).union (Set.finite_range y)) Set.subset_union_right)

end TerminalGeometry.Parameters

end

end MinimumTable

section TableSpectrum

/-!
# All transcendence degrees of tables in one orbit

The smaller endpoint is the parameter count of the class.
The upper bound adds the dimension of the orbit, with a further
restriction from the transcendence degree of ℂ over the base.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {a : Classes H} {x : Table H} {n : ℕ}

/-- The upper endpoint before imposing the ambient transcendence degree. -/
def tableMax (k : Subfield ℂ) (a : Classes H) := count k a + orbitDimension a

theorem table_dim (a : Classes H) :
    affineDim (tablesOf a) = natDim (orbitDimension a) := by
  rw [tablesOf_eq]
  exact orbitDimension_spec a

variable (k : Subfield ℂ)

theorem table_increments_over {B : Set ℂ} (hB : B.Finite)
    (ha : ∃ x ∈ tablesOf a, Set.range x ⊆ B) (n : ℕ) :
    n ≤ orbitDimension a ∧ Available k (trSize k B + n) ↔
      ∃ y ∈ tablesOf a, rankAt k B y = n := by
  obtain ⟨x,hx,he⟩ := ha
  have hr := law_invariant k (radicalDim H)
  have hs : Stable k B (rel (radicalDim H) x) :=
    fun σ hσ ↦ hr.over_point x σ (hσ.mono he)
  have ht := hs.truncated hB (hr.fiber x) n
  rwa [rel_table k hx,table_dim,natDim_le_natDim] at ht

theorem relative_table_over (hx : x ∈ tablesOf a) (n : ℕ) :
    n ≤ orbitDimension a ∧ Available k (trSize k (Set.range x) + n) ↔
      ∃ y ∈ tablesOf a, rankAt k (Set.range x) y = n :=
  table_increments_over k (Set.finite_range x) ⟨x,hx,Set.Subset.rfl⟩ n

theorem table_over (a : Classes H) (n : ℕ) :
    (∃ y ∈ tablesOf a, trSize k (Set.range y) = n) ↔
      n ∈ Set.Icc (count k a) (tableMax k a) ∧ Available k n := by
  obtain ⟨x,hx⟩ := minimum_table k a
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,trSize_available k (Set.finite_range y)⟩
    rw [← hx.add_rankAt hy]
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
      ((relative_table_over k hx.mem _).mpr ⟨y,hy,rfl⟩).1 _⟩
  rintro ⟨⟨h1,h2⟩,hav⟩
  unfold tableMax at h2
  obtain ⟨y,hy,he⟩ := (relative_table_over k hx.mem (n - count k a)).mp
    ⟨by omega,by rwa [hx.rank,Nat.add_sub_of_le h1]⟩
  exact ⟨y,hy,by rw [← hx.add_rankAt hy,he,Nat.add_sub_of_le h1]⟩

variable [Countable k]

theorem table_increments {B : Set ℂ} (hB : B.Finite)
    (ha : ∃ x ∈ tablesOf a, Set.range x ⊆ B) (n : ℕ) :
    n ≤ orbitDimension a ↔ ∃ y ∈ tablesOf a, rankAt k B y = n := by
  rw [← table_increments_over k hB ha, and_iff_left (available_countable k _)]

theorem relative_table_spectrum (hx : x ∈ tablesOf a) (n : ℕ) :
    n ≤ orbitDimension a ↔ ∃ y ∈ tablesOf a, rankAt k (Set.range x) y = n :=
  table_increments k (Set.finite_range x) ⟨x,hx,Set.Subset.rfl⟩ n

theorem table_spectrum (a : Classes H) (n : ℕ) :
    (∃ y ∈ tablesOf a, trSize k (Set.range y) = n) ↔
      n ∈ Set.Icc (count k a) (tableMax k a) := by
  rw [table_over k a, and_iff_left (available_countable k _)]

theorem tableMax_isGreatest (a : Classes H) :
    IsGreatest {n | ∃ x ∈ tablesOf a, trSize k (Set.range x) = n} (tableMax k a) :=
  ⟨(table_spectrum k _ _).mpr ⟨Nat.le_add_right _ _,le_rfl⟩,
    fun n hn ↦ ((table_spectrum k a n).mp hn).2⟩

end TerminalGeometry.Parameters

end

end TableSpectrum

section FixedDimension

/-!
# Dimension of a family stable over a subfield

All members may be unmarked. There is no equidimensionality
assumption on their orbits. The upper bound on each count plus
orbit dimension holds even when the base is uncountable.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {H : HF} {S : Set (Classes H)}
  {a : Classes H}

theorem FixedFamily.table_bound (h : FixedFamily k ∅ S) (hc : Constructible S)
    (ha : a ∈ S) :
    natDim (tableMax k a) ≤ lawDim (Presentation.laws S) := by
  let j := orbitDimension a
  let U := S ∩ Moduli.stratum H j
  let V := lawCoordinates '' Presentation.laws U
  have hb : FixedFamily k ∅ U := fun σ hσ b he ↦
    ⟨h σ hσ b he.1,(hσ.dimension b).trans he.2⟩
  have hu : ConstructibleSet V := hc.inter (constructible_stratum H j)
  have hrel (x : Table H) (hx : x ∈ V) :
      rel (radicalDim H) x ⊆ V ∧ affineDim (rel (radicalDim H) x) = natDim j := by
    obtain ⟨b,hb,he⟩ := (tables_iff U x).mp hx
    rw [rel_table k (encodes_iff_tables.mp he),table_dim]
    exact ⟨fun y hy ↦ ((encodes_iff_tables.mpr hy).mem_iff U).mpr hb,congrArg natDim hb.2⟩
  have hx := ((encodes_rep a).mem_iff U).mpr (show a ∈ U from ⟨ha,rfl⟩)
  obtain ⟨y,hy,hd,_⟩ := (law_invariant k _).least_rank hu hb.stable
    (fun x h ↦ (hrel x h).1) (fun x h ↦ (hrel x h).2) hx
  have hy' : y ∈ tablesOf a := hy
  have hv : V ⊆ lawCoordinates '' Presentation.laws S := by
    intro z hz
    obtain ⟨b,hb,he⟩ := (tables_iff U z).mp hz
    exact (he.mem_iff _).mpr hb.1
  rw [tableMax,Nat.add_comm]
  exact (natDim_le_natDim.mpr (Nat.add_le_add_left (count_le_table k hy') j)).trans
    (hd.trans (affineDim_mono hv))

variable [Countable k]

theorem FixedFamily.dim_iff (h : FixedFamily k ∅ S) (hc : Constructible S) (n : ℕ) :
    natDim n ≤ lawDim (Presentation.laws S) ↔ ∃ a ∈ S, n ≤ tableMax k a := by
  constructor
  · intro hn
    obtain ⟨x,hx,he⟩ := (h.stable.dimension hc n).mp hn
    obtain ⟨a,ha,hm⟩ := (tables_iff _ _).mp hx
    exact ⟨a,ha,(tableMax_isGreatest k a).2 (show n ∈ _ from
      ⟨x,encodes_iff_tables.mp hm,he⟩)⟩
  rintro ⟨a,ha,hn⟩
  exact (natDim_le_natDim.mpr hn).trans (h.table_bound hc ha)

theorem FixedFamily.dim_eq (h : FixedFamily k ∅ S) (hc : Constructible S) (hn : S.Nonempty) :
    ∃ a ∈ S, lawDim (Presentation.laws S) = natDim (tableMax k a) ∧
      ∀ b ∈ S, tableMax k b ≤ tableMax k a := by
  obtain ⟨j,hj⟩ := lawDim_eq_nat (laws_nonempty hn)
  obtain ⟨b,hb,he⟩ := (h.dim_iff hc j).mp hj.ge
  have heq := le_antisymm (hj.le.trans (natDim_le_natDim.mpr he)) (h.table_bound hc hb)
  exact ⟨b,hb,heq,fun c h' ↦ natDim_le_natDim.mp ((h.table_bound hc h').trans_eq heq)⟩

end TerminalGeometry.Parameters

end

end FixedDimension

section VectorCode

/-!
# A polynomial encoding of finite sets of vectors

The inner indeterminate records coordinates in a fixed order. The outer
indeterminate records the vectors without choosing an order on them.
-/

noncomputable section
open Polynomial
namespace TerminalGeometry.Codes

variable {K L : Type*} [Field K] [Field L] {ι : Type} [Fintype ι]

def pos (i : ι) : ℕ := (Fintype.equivFin ι i).val

theorem pos_inj : Function.Injective (pos (ι := ι)) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

def vector (x : ι → K) : K[X] := ∑ i, C (x i) * X ^ pos i

@[simp] theorem coeff_vector (x : ι → K) (i : ι) :
    (vector x).coeff (pos i) = x i := by
  rw [vector,finset_sum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (coeff_C_mul_X_pow _ _ _).trans (if_pos rfl)
  intro j _ hj
  exact (coeff_C_mul_X_pow _ _ _).trans (if_neg (fun h ↦ hj (pos_inj h.symm)))

theorem vector_injective : Function.Injective (vector (ι := ι) (K := K)) := by
  intro x y h
  exact funext fun i ↦ by simpa using congrArg (fun p : K[X] ↦ p.coeff (pos i)) h

theorem map_vector (σ : K →+* L) (x : ι → K) :
    (vector x).map σ = vector (σ ∘ x) := by
  simp [vector,Polynomial.map_sum]

def pack (s : Finset (ι → K)) : K[X][X] := ∏ x ∈ s, (X - C (vector x))

theorem pack_monic (s : Finset (ι → K)) : (pack s).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

theorem pack_degree (s : Finset (ι → K)) : (pack s).natDegree = s.card := by
  rw [pack,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem pack_root (s : Finset (ι → K)) (x : ι → K) :
    (pack s).eval (vector x) = 0 ↔ x ∈ s := by
  simp [pack,Polynomial.eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,vector_injective.eq_iff]

theorem pack_injective : Function.Injective (pack (ι := ι) (K := K)) := by
  intro s t h
  ext x
  rw [← pack_root,← pack_root,h]


theorem vector_degree (x : ι → K) : (vector x).natDegree ≤ Fintype.card ι - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (Fintype.equivFin ι i).isLt)

theorem inner_degree (s : Finset (ι → K)) (j : ℕ) :
    ((pack s).coeff j).natDegree ≤ s.card * (Fintype.card ι - 1) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [pack,Finset.prod_empty,coeff_one]
    split <;> simp
  | @insert x s hx ih =>
    rw [show pack (insert x s) = pack s * (X - C (vector x)) by
      rw [pack,Finset.prod_insert hx,mul_comm,pack],Finset.card_insert_of_notMem hx,
      Nat.add_mul,one_mul,mul_sub,coeff_sub,coeff_mul_C]
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ (natDegree_mul_le.trans (Nat.add_le_add (ih _) (vector_degree _)))
    cases j with
    | zero => simp
    | succ j => rw [coeff_mul_X]; exact (ih j).trans (Nat.le_add_right _ _)

def mapVector (σ : K →+* L) : (ι → K) ↪ (ι → L) :=
  ⟨fun x ↦ σ ∘ x, fun _ _ h ↦ funext fun i ↦ σ.injective (congrFun h i)⟩

theorem pack_map (σ : K →+* L) (s : Finset (ι → K)) :
    (pack s).map (mapRingHom σ) = pack (s.map (mapVector σ)) := by
  rw [pack,pack,Polynomial.map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact congrArg (fun p : L[X] ↦ X - C p) (map_vector σ i)

end TerminalGeometry.Codes

end

end VectorCode

section PolyPack

/-!
# Polynomial dependence of the invariant on a listing of the finite set
-/

noncomputable section
open HilbertModality Polynomial
namespace TerminalGeometry.Codes

variable {Ω ι κ α : Type} {u : Ω → α → ℂ} [Fintype ι]

theorem poly_vector {v : Ω → ι → ℂ} (h : ∀ i, PolyOn u (fun t ↦ v t i)) (j : ℕ) :
    PolyOn u (fun t ↦ (vector (v t)).coeff j) := by
  simp only [vector,finset_sum_coeff,coeff_C_mul_X_pow]
  apply PolyOn.sum
  intro i
  by_cases hi : j = pos i
  · simp only [if_pos hi]
    exact h i
  simp only [if_neg hi]
  exact PolyOn.const _ _

theorem poly_product {p q : Ω → ℂ[X]} (h : ∀ i, PolyOn u (fun t ↦ (p t).coeff i))
    (g : ∀ i, PolyOn u (fun t ↦ (q t).coeff i)) (j : ℕ) :
    PolyOn u (fun t ↦ (p t * q t).coeff j) := by
  have hs := PolyOn.sum (x := u)
    (f := fun t (i : ↥(Finset.antidiagonal j)) ↦ (p t).coeff i.val.1 * (q t).coeff i.val.2)
    (fun i ↦ (h _).mul (g _))
  apply hs.congr
  intro t
  rw [coeff_mul]
  exact Finset.sum_coe_sort (Finset.antidiagonal j) (fun i ↦ (p t).coeff i.1 * (q t).coeff i.2)

def block (s : Finset κ) (v : κ → ι → ℂ) : ℂ[X][X] :=
  ∏ i ∈ s, (Polynomial.X - C (vector (v i)))

theorem poly_block {v : Ω → κ → ι → ℂ} (h : ∀ i j, PolyOn u (fun t ↦ v t i j))
    (s : Finset κ) (m n : ℕ) :
    PolyOn u (fun t ↦ ((block s (v t)).coeff m).coeff n) := by
  classical
  induction s using Finset.induction_on generalizing m n with
  | empty =>
    simp only [block,Finset.prod_empty]
    exact PolyOn.const _ _
  | @insert i s hi ih =>
    have he (t) : block (insert i s) (v t) = block s (v t) * (Polynomial.X - C (vector (v t i))) := by
      rw [block,Finset.prod_insert hi,mul_comm,block]
    simp only [he,mul_sub,coeff_sub,coeff_mul_C]
    apply PolyOn.sub
    · cases m with
      | zero => simp; exact PolyOn.const _ _
      | succ m => simp only [coeff_mul_X]; exact ih m n
    exact poly_product (ih m) (poly_vector (h i)) n


theorem pack_listing {S : Set (ι → ℂ)} (hf : S.Finite) [Fintype κ] {v : κ → ι → ℂ}
    (hi : Function.Injective v) (hr : Set.range v = S) :
    pack hf.toFinset = block Finset.univ v := by
  classical
  have he : hf.toFinset = Finset.univ.image v := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset,Finset.coe_image,Finset.coe_univ,Set.image_univ,hr]
  rw [pack,he,Finset.prod_image hi.injOn]
  rfl

end TerminalGeometry.Codes

end

end PolyPack

section SeparatedPoints

/-!
# Finite sets of separated witnesses in an affine fibre

The forbidden relation may be equality of points or isomorphism of
algebra structures. This distinction matters when counting orbits.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Uniform

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}
  {D : Fibers.Relation κ κ}

theorem pull {α : Type} (h : ConstructibleSet (Fibers.graph R))
    (f : (α → ℂ) → ι → ℂ) (g : (α → ℂ) → κ → ℂ)
    (hf : ∀ i, PolyOn id (fun z ↦ f z i)) (hg : ∀ i, PolyOn id (fun z ↦ g z i)) :
    ConstructibleSet {z | g z ∈ R (f z)} :=
  h.preimage (f := fun z ↦ Sum.elim (f z) (g z))
    (by rintro (i|j); exact hf i; exact hg j)

def separated (R : Fibers.Relation ι κ) (D : Fibers.Relation κ κ) (n : ℕ) (x : ι → ℂ) :=
  ∃ v : Fin n × κ → ℂ,
    (∀ i, (fun k ↦ v (i,k)) ∈ R x) ∧
    ∀ i j, i ≠ j → (fun k ↦ v (j,k)) ∉ D (fun k ↦ v (i,k))

theorem separated_def (h : ConstructibleSet (Fibers.graph R))
    (hd : ConstructibleSet (Fibers.graph D)) (n : ℕ) :
    ConstructibleSet {x | separated R D n x} := by
  let A := ι ⊕ Fin n × κ
  let x (z : A → ℂ) := z ∘ Sum.inl
  let v (i : Fin n) (z : A → ℂ) (k : κ) := z (.inr (i,k))
  have hp (i) := pull h x (v i) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have hq (i j : Fin n) : ConstructibleSet {z | i ≠ j → v j z ∉ D (v i z)} := by
    by_cases he : i = j
    · simpa only [he,ne_eq,not_true_eq_false,false_implies,Set.setOf_true] using
        (constructible_univ (ι := A))
    simp only [he,ne_eq,not_false_eq_true,true_implies]
    exact (pull hd (v i) (v j) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)).compl
  have hh := ((constructible_iInter hp).inter (constructible_iInter
    (fun i ↦ constructible_iInter (hq i)))).project
  convert hh using 1
  ext u
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,separated]
  rfl

end TerminalGeometry.Uniform

end

end SeparatedPoints

section AffineSizes

/-!
# A uniform cardinal bound for finite fibres of an affine relation
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Uniform

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}

theorem diagonal (κ : Type) [Fintype κ] :
    ConstructibleSet (Fibers.graph (ι := κ) (κ := κ) (fun x ↦ {x})) := by
  convert constructible_iInter (fun i : κ ↦ constructible_eq
      (PolyOn.coord (id : (κ ⊕ κ → ℂ) → _) (.inr i)) (PolyOn.coord id (.inl i))) using 1
  ext z
  rw [Set.mem_iInter]
  exact funext_iff

theorem at_least (h : ConstructibleSet (Fibers.graph R)) (n : ℕ) :
    ConstructibleSet {x | Nonempty (Fin n ↪ R x)} := by
  convert separated_def h (diagonal κ) n using 1
  ext x
  constructor
  · rintro ⟨f⟩
    exact ⟨fun p ↦ (f p.1).val p.2,fun i ↦ (f i).property,
      fun i j hij he ↦ hij (f.injective (Subtype.ext (Eq.symm he)))⟩
  rintro ⟨v,hv,he⟩
  let f : Fin n → R x := fun i ↦ ⟨_,hv i⟩
  refine ⟨f,?_⟩
  intro i j hij
  by_contra h
  exact he i j h (congrArg (fun y : R x ↦ y.val) hij.symm)

theorem embedding_iff {A : Type*} {S : Set A} (hs : S.Finite) (n : ℕ) :
    Nonempty (Fin n ↪ S) ↔ n ≤ S.ncard := by
  letI := hs.fintype
  change _ ↔ n ≤ Nat.card S
  rw [Nat.card_eq_fintype_card]
  exact ⟨fun ⟨e⟩ ↦ by simpa using Fintype.card_le_of_embedding e,fun h ↦
    Function.Embedding.nonempty_of_card_le (by simpa using h)⟩

theorem at_most (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite) (n : ℕ) :
    ConstructibleSet {x | (R x).ncard ≤ n} := by
  convert (at_least h (n+1)).compl using 1
  ext x
  rw [Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_setOf_eq,embedding_iff (hf x)]
  omega

theorem finite_bound (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite) :
    ∃ N : ℕ, ∀ x, (R x).ncard ≤ N := by
  obtain ⟨s,hs⟩ := finite_cover (at_most h hf) (fun x ↦ ⟨(R x).ncard,Nat.le_refl _⟩)
  obtain ⟨N,hN⟩ := s.finite_toSet.bddAbove
  refine ⟨N,fun x ↦ ?_⟩
  obtain ⟨n,hn,hx⟩ := hs x
  exact le_trans hx (hN hn)

end TerminalGeometry.Uniform

end

end AffineSizes

section EnumerateFibre

/-!
# Constructible listings of the points of a finite fibre

A list is exhaustive if it consists of distinct points of the fibre
and the fibre has at most as many points as the list.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Uniform

variable {ι κ α : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}
  {n : ℕ}

theorem range_count {A : Type} {v : Fin n → A} (hi : Function.Injective v) :
    (Set.range v).ncard = n := by
  rw [← Set.image_univ,Set.ncard_image_of_injective _ hi,Set.ncard_univ,Nat.card_fin]

theorem exists_listing {A : Type} {S : Set A} (hs : S.Finite) :
    ∃ v : Fin S.ncard → A, Function.Injective v ∧ Set.range v = S := by
  letI := hs.fintype
  let e := Fintype.equivFinOfCardEq (show Fintype.card S = S.ncard from
    (Nat.card_eq_fintype_card (α := S)).symm)
  exact ⟨Subtype.val ∘ e.symm,Subtype.val_injective.comp e.symm.injective,
    (e.symm.surjective.range_comp _).trans Subtype.range_val⟩

theorem listing (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (x : (α → ℂ) → ι → ℂ) (v : (α → ℂ) → Fin n → κ → ℂ)
    (hx : ∀ i, PolyOn id (fun z ↦ x z i))
    (hv : ∀ i j, PolyOn id (fun z ↦ v z i j)) :
    ConstructibleSet {z | Function.Injective (v z) ∧ Set.range (v z) = R (x z)} := by
  have he (i j : Fin n) : ConstructibleSet {z | v z i = v z j → i = j} := by
    by_cases hij : i = j
    · simpa only [hij,imp_true_iff,Set.setOf_true] using (constructible_univ (ι := α))
    simp only [hij,imp_false]
    exact (pull (diagonal κ) (fun z ↦ v z j) (fun z ↦ v z i) (hv j) (hv i)).compl
  have hm (i) := pull h x (fun z ↦ v z i) hx (hv i)
  have hn := (at_most h hf n).preimage (f := x) hx
  convert ((constructible_iInter (fun i ↦ constructible_iInter (he i))).inter
    ((constructible_iInter hm).inter hn)) using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
  constructor
  · rintro ⟨hi,hr⟩
    rw [← hr,range_count hi]
    exact ⟨fun _ _ ↦ @hi _ _,Set.mem_range_self,le_rfl⟩
  rintro ⟨hi,hm,hn⟩
  have hu : Function.Injective (v z) := fun _ _ ↦ hi _ _
  exact ⟨hu,Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hm)
    (hn.trans_eq (range_count hu).symm) (hf _)⟩

end TerminalGeometry.Uniform

end

end EnumerateFibre

section FiniteSetGraph

/-!
# The graph of a polynomial encoding of a finite constructible fibre
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Codes

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]
  {R : Fibers.Relation ι κ}

def listed (R : Fibers.Relation ι κ) (p q : J → ℕ) (n : ℕ) (x : ι → ℂ) : Set (J → ℂ) :=
  {y | ∃ v : Fin n → κ → ℂ, (Function.Injective v ∧ Set.range v = R x) ∧
    ∀ j, y j = ((block Finset.univ v).coeff (p j)).coeff (q j)}

theorem listed_def (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (p q : J → ℕ) (n : ℕ) :
    ConstructibleSet (Fibers.graph (listed R p q n)) := by
  let A := (ι ⊕ J) ⊕ Fin n × κ
  let x (z : A → ℂ) (i : ι) := z (.inl (.inl i))
  let v (z : A → ℂ) (i : Fin n) (j : κ) := z (.inr (i,j))
  have hv (i j) : PolyOn id (fun z ↦ v z i j) := PolyOn.coord id _
  have hl := Uniform.listing h hf x v (fun _ ↦ PolyOn.coord id _) hv
  have he (j : J) := constructible_eq
    (PolyOn.coord id (Sum.inl (Sum.inr j))) (poly_block hv Finset.univ (p j) (q j))
  convert (hl.inter (constructible_iInter he)).project using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨fun r ↦ w r.1 r.2,hw,he⟩
  rintro ⟨w,hw,he⟩
  exact ⟨fun i j ↦ w (i,j),hw,he⟩

def packed (R : Fibers.Relation ι κ) (hf : ∀ x, (R x).Finite) (p q : J → ℕ)
    (x : ι → ℂ) (j : J) : ℂ :=
  ((pack (hf x).toFinset).coeff (p j)).coeff (q j)

theorem packed_graph (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (p q : J → ℕ) :
    ConstructibleSet (Fibers.graph (fun x ↦ {packed R hf p q x})) := by
  obtain ⟨B,hB⟩ := Uniform.finite_bound h hf
  convert constructible_iUnion (fun n : Fin (B+1) ↦ listed_def h hf p q n.val) using 1
  ext z
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  rw [Set.mem_iUnion]
  change y = packed R hf p q x ↔ ∃ n : Fin (B+1), y ∈ listed R p q n.val x
  constructor
  · intro he
    obtain ⟨v,hi,hr⟩ := Uniform.exists_listing (hf x)
    refine ⟨⟨_,Nat.lt_succ_of_le (hB x)⟩,v,⟨hi,hr⟩,fun j ↦ ?_⟩
    rw [he,packed,pack_listing (hf x) hi hr]
  rintro ⟨n,v,⟨hi,hr⟩,he⟩
  funext j
  rw [packed,pack_listing (hf x) hi hr,he]

end TerminalGeometry.Codes

end

end FiniteSetGraph

section ConstructibleMap

/-!
# Maps between affine spaces with constructible graph
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  {f : (ι → ℂ) → κ → ℂ} {g : (α → ℂ) → β → ℂ}

def ConstructibleMap (f : (ι → ℂ) → κ → ℂ) : Prop :=
  ConstructibleSet (Fibers.graph fun x ↦ {f x})

theorem ConstructibleMap.preimage (hf : ConstructibleMap f) {S : Set (κ → ℂ)}
    (hs : ConstructibleSet S) : ConstructibleSet (f ⁻¹' S) := by
  have ht := hs.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap at hf
  convert (hf.inter ht).project using 1
  ext x
  change f x ∈ S ↔ ∃ y, y = f x ∧ y ∈ S
  simp

theorem ConstructibleMap.image (hf : ConstructibleMap f) {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) : ConstructibleSet (f '' S) := by
  have ht := hs.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap at hf
  convert (hf.inter ht).image (f := fun z ↦ z ∘ Sum.inr) (fun _ ↦ PolyOn.coord id _) using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.elim x (f x),⟨rfl,hx⟩,rfl⟩
  rintro ⟨z,⟨he,hx⟩,rfl⟩
  exact ⟨_,hx,Eq.symm he⟩

def parallel (f : (ι → ℂ) → κ → ℂ) (g : (α → ℂ) → β → ℂ)
    (z : ι ⊕ α → ℂ) := Sum.elim (f (z ∘ Sum.inl)) (g (z ∘ Sum.inr))

theorem ConstructibleMap.prod (hf : ConstructibleMap f) (hg : ConstructibleMap g) :
    ConstructibleMap (parallel f g) := by
  let A := (ι ⊕ α) ⊕ (κ ⊕ β)
  have h1 := Uniform.pull hf (fun (z : A → ℂ) i ↦ z (.inl (.inl i)))
    (fun z i ↦ z (.inr (.inl i))) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have h2 := Uniform.pull hg (fun (z : A → ℂ) i ↦ z (.inl (.inr i)))
    (fun z i ↦ z (.inr (.inr i))) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap
  convert h1.inter h2 using 1
  ext z
  constructor
  · intro h
    change z ∘ Sum.inr = parallel f g (z ∘ Sum.inl) at h
    exact ⟨funext fun i ↦ congrFun h (.inl i),funext fun i ↦ congrFun h (.inr i)⟩
  rintro ⟨h1,h2⟩
  apply Set.mem_singleton_iff.mpr
  funext i
  cases i with
  | inl i => exact congrFun h1 i
  | inr i => exact congrFun h2 i

end TerminalGeometry

end

end ConstructibleMap

section UniformPlanes

/-!
# A finite list of rational planes cutting every fibre

The list works even for a family that is not defined over the prime
field. Only the individual planes have to be rational. Constructibility
of the test for a successful cut lets us pass from one plane per fibre
to a finite list.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

abbrev RationalPlane (κ : Type) := κ → Option ↥(⊥ : Subfield ℂ)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}

theorem cut_locus (h : ConstructibleSet (Fibers.graph R)) {C : Set (κ → ℂ)}
    (hc : ConstructibleSet C) :
    ConstructibleSet {x | (R x ∩ C).Nonempty ∧ (R x ∩ C).Finite} := by
  have ht := graph_cut h hc
  convert (Fibers.decomposition _ ht).stratum 0 using 1
  ext x
  exact ⟨fun hx ↦ (finite_fiber_iff ht hx.1).mp hx.2,fun hx ↦
    let hn := Fibers.nonempty_of_dim (show affineDim (R x ∩ C) = natDim 0 from hx).ge
    ⟨hn,(finite_fiber_iff ht hn).mpr hx⟩⟩

theorem finite_planes (h : ConstructibleSet (Fibers.graph R)) :
    ∃ u : Finset (RationalPlane κ), ∀ x, (R x).Nonempty →
      ∃ p ∈ u, (R x ∩ plane p).Nonempty ∧ (R x ∩ plane p).Finite := by
  haveI := prime_countable
  let U (p : RationalPlane κ) :=
    {x | (R x ∩ plane p).Nonempty ∧ (R x ∩ plane p).Finite} ∪
    {x | (R x).Nonempty}ᶜ
  have he : ConstructibleSet {x | (R x).Nonempty} := h.project
  have hu (p : RationalPlane κ) : ConstructibleSet (U p) :=
    (cut_locus h (plane_def p)).union he.compl
  have ha (x) : ∃ p, x ∈ U p := by
    by_cases hn : (R x).Nonempty
    · have hs : ConstructibleSet (R x) :=
        h.preimage (f := Sum.elim x) (by rintro (i|j); exact PolyOn.const _ _; exact PolyOn.coord id _)
      obtain ⟨p,hp⟩ := plane_cut ⊥ hs hn
      exact ⟨p,Or.inl hp⟩
    exact ⟨fun _ ↦ none,Or.inr hn⟩
  obtain ⟨u,hU⟩ := Uniform.finite_cover hu ha
  refine ⟨u,fun x hx ↦ ?_⟩
  obtain ⟨p,hp,hm⟩ := hU x
  exact ⟨p,hp,hm.resolve_right fun h' ↦ h' hx⟩

end TerminalGeometry.Parameters

end

end UniformPlanes

section GlobalSection

/-!
# A simultaneous finite section for all equivalence classes

Take every point on a listed plane if its class meets that plane
finitely, and discard that intersection otherwise. The output is a set
of points, so coincidences on different planes are counted only once.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {R : Fibers.Relation ι ι}

def selected (R : Fibers.Relation ι ι) (u : Finset (RationalPlane ι)) :=
  ⋃ p : u, sectionSet R Set.univ (plane p.val)

theorem mem_selected (h : Invariant k R) (u : Finset (RationalPlane ι))
    {x y : ι → ℂ} (hy : y ∈ R x) :
    y ∈ selected R u ↔ ∃ p ∈ u, y ∈ plane p ∧ (R x ∩ plane p).Finite := by
  rw [selected,Set.mem_iUnion]
  constructor
  · rintro ⟨p,_,hp,hf⟩
    rw [h.same _ _ hy] at hf
    exact ⟨_,p.property,hp,hf⟩
  rintro ⟨p,hp,he,hf⟩
  exact ⟨⟨p,hp⟩,trivial,he,by change (R y ∩ plane p).Finite; rwa [h.same _ _ hy]⟩

theorem selected_finite (h : Invariant k R) (u : Finset (RationalPlane ι)) (x : ι → ℂ) :
    (R x ∩ selected R u).Finite := by
  rw [selected,Set.inter_iUnion]
  exact Set.finite_iUnion fun p ↦ section_finite h _ _ x

variable [Fintype ι]

theorem selected_section (h : Invariant k R) (u : Finset (RationalPlane ι)) :
    Section k R Set.univ (selected R u) := by
  refine ⟨Set.subset_univ _,constructible_iUnion (fun p : u ↦
    h.section_def constructible_univ (plane_def p.val)),?_,selected_finite h u⟩
  intro σ hσ x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨p,h.section_stable (S := Set.univ) (fun _ _ _ _ ↦ trivial)
    (plane_stable bot_le p.val) σ hσ x hp⟩

/-- A rational section and a uniform fibre bound. -/
structure Multisection (R : Fibers.Relation ι ι) where
  planes : Finset (RationalPlane ι)
  bound : ℕ
  hits : ∀ x, (R x ∩ selected R planes).Nonempty
  size : ∀ x, (R x ∩ selected R planes).ncard ≤ bound

theorem Invariant.multisection (h : Invariant k R) : Nonempty (Multisection R) := by
  obtain ⟨u,hu⟩ := finite_planes h.graph
  obtain ⟨B,hB⟩ := Uniform.finite_bound (graph_cut h.graph (selected_section h u).constructible)
    (selected_finite h u)
  refine ⟨u,B,fun x ↦ ?_,hB⟩
  obtain ⟨p,hp,⟨y,hy,hy'⟩,hf⟩ := hu x ⟨x,h.refl x⟩
  exact ⟨y,hy,(mem_selected h u hy).mpr ⟨p,hp,hy',hf⟩⟩

end TerminalGeometry.Parameters

end

end GlobalSection

section ChangeBase

/-!
# Changing the base for coordinate rank

Passing from k to the relative algebraic closure of k(B) subtracts
exactly the rank of B from the rank of the joint coordinate set.
-/

noncomputable section
namespace TerminalGeometry.Parameters

variable {k L : Subfield ℂ} {B C : Set ℂ}

private theorem adjoin_as_subring (k : Subfield ℂ) (B : Set ℂ) :
    (Algebra.adjoin k B).toSubring = Subring.closure ((k : Set ℂ) ∪ B) := by
  rw [Algebra.adjoin_eq_ring_closure]
  have he : Set.range (algebraMap k ℂ) = (k : Set ℂ) := Subtype.range_val
  rw [he]

theorem fieldOf_over (h : k ≤ L) (C : Set ℂ) :
    fieldOf L C = fieldOf k ((L : Set ℂ) ∪ C) := by
  have he : (Algebra.adjoin L C).toSubring =
      (Algebra.adjoin k ((L : Set ℂ) ∪ C)).toSubring := by
    rw [adjoin_as_subring,adjoin_as_subring,← Set.union_assoc,
      Set.union_eq_self_of_subset_left (show (k : Set ℂ) ⊆ L from h)]
  ext z
  rw [mem_fieldOf,mem_fieldOf]
  change IsAlgebraic (Algebra.adjoin L C).toSubring z ↔
    IsAlgebraic (Algebra.adjoin k ((L : Set ℂ) ∪ C)).toSubring z
  rw [he]

theorem fieldOf_tower (k : Subfield ℂ) (B C : Set ℂ) :
    fieldOf (fieldOf k B) C = fieldOf k (B ∪ C) := by
  rw [fieldOf_over (base_le k B)]
  apply SetLike.coe_injective
  rw [fieldOf_eq,fieldOf_eq,fieldOf_eq,Matroid.closure_union_closure_left_eq]


theorem trSize_tower (k : Subfield ℂ) (hb : B.Finite) (hc : C.Finite) :
    trSize k B + trSize (fieldOf k B) C = trSize k (B ∪ C) := by
  induction C, hc using Set.Finite.induction_on with
  | empty => simp
  | @insert z C _ hc ih =>
    rw [Set.union_insert]
    by_cases hz : z ∈ fieldOf (fieldOf k B) C
    · rw [trSize_insert_eq _ hc hz,ih]
      rw [fieldOf_tower] at hz
      rw [trSize_insert_eq _ (hb.union hc) hz]
    rw [trSize_insert_new _ hc hz,← Nat.add_assoc,ih]
    rw [fieldOf_tower] at hz
    rw [trSize_insert_new _ (hb.union hc) hz]

theorem rankAt_eq {ι : Type} [Finite ι] (k : Subfield ℂ) (hb : B.Finite) (x : ι → ℂ) :
    rankAt k B x = trSize (fieldOf k B) (Set.range x) :=
  Nat.add_left_cancel ((rankAt_add k hb x).trans
    (trSize_tower k hb (Set.finite_range x)).symm)

end TerminalGeometry.Parameters

end

end ChangeBase

section AlgebraicBase

/-!
# Algebraically closed subfields of the complex numbers

The relative closure used in the parameter count is Mathlib's
relative algebraic closure of the field generated by the parameters.
-/

noncomputable section
namespace TerminalGeometry.Parameters

variable {k L : Subfield ℂ} {B : Set ℂ}

theorem closed_iff (L : Subfield ℂ) : IsAlgClosed L ↔ fieldOf L ∅ = L := by
  rw [← IsAlgClosed.algebraicClosure_eq_bot_iff L ℂ]
  constructor
  · intro h
    apply le_antisymm _ (base_le _ _)
    intro z hz
    have he : z ∈ algebraicClosure L ℂ :=
      mem_algebraicClosure_iff.mpr ((mem_algebraic_iff L).mp hz)
    rw [h] at he
    obtain ⟨x,rfl⟩ := IntermediateField.mem_bot.mp he
    exact x.property
  intro h
  apply bot_unique
  intro z hz
  have hm : z ∈ fieldOf L ∅ := (mem_algebraic_iff L).mpr (mem_algebraicClosure_iff.mp hz)
  rw [h] at hm
  exact IntermediateField.mem_bot.mpr ⟨⟨z,hm⟩,rfl⟩

instance fieldOf_isAlgClosed (k : Subfield ℂ) (B : Set ℂ) : IsAlgClosed (fieldOf k B) :=
  (closed_iff _).mpr (by rw [fieldOf_tower,Set.union_empty])

theorem fieldOf_le_closed [IsAlgClosed L] (hk : k ≤ L) (h : B ⊆ L) :
    fieldOf k B ≤ L := by
  have he : fieldOf k (L : Set ℂ) = L := by
    simpa only [Set.union_empty] using
      (fieldOf_over hk ∅).symm.trans ((closed_iff L).mp inferInstance)
  exact (fieldOf_mono k h).trans_eq he

end TerminalGeometry.Parameters

end

end AlgebraicBase
