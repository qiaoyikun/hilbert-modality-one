import HilbertModality.FiberDimension
import HilbertModality.FiberInduction
import HilbertModality.LineFiber
import HilbertModality.Terminal.Classes
import HilbertModality.Transversal
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matroid.Rank.ENat
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Normal.Basic

section ComplexRank

/-!
# Parameter fields of finite tuples of complex numbers

The rank is the size of a transcendence basis chosen from the entries.
The field includes all complex numbers algebraic over those entries.
-/

noncomputable section
open AlgebraicIndependent Cardinal
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ) {B C : Set ℂ} {z : ℂ}

/-- The relative algebraic closure of the field generated over k by B.
Algebraicity can equivalently be tested over the subring k[B]. -/
def fieldOf (B : Set ℂ) : Subfield ℂ where
  toSubring := (Subalgebra.algebraicClosure (Algebra.adjoin k B) ℂ).toSubring
  inv_mem' := by
    intro x hx
    change x⁻¹ ∈ Subalgebra.algebraicClosure (Algebra.adjoin k B) ℂ
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (IsAlgebraic.inv_iff.mpr
      ((Subalgebra.mem_algebraicClosure _ _).mp hx))

theorem mem_fieldOf : z ∈ fieldOf k B ↔ IsAlgebraic (Algebra.adjoin k B) z :=
  Subalgebra.mem_algebraicClosure _ _

theorem fieldOf_eq (B : Set ℂ) : (fieldOf k B : Set ℂ) = (matroid k ℂ).closure B :=
  matroid_closure_eq.symm

theorem subset_fieldOf (B : Set ℂ) : B ⊆ fieldOf k B := by
  rw [fieldOf_eq]
  exact (matroid k ℂ).subset_closure B (Set.subset_univ _)

theorem base_le (B : Set ℂ) : k ≤ fieldOf k B := by
  intro z hz
  apply (mem_fieldOf k).mpr
  exact isAlgebraic_algebraMap
    (⟨z,Subalgebra.algebraMap_mem (Algebra.adjoin k B) (⟨z,hz⟩ : k)⟩ : Algebra.adjoin k B)

theorem adjoin_countable [Countable k] (hB : B.Countable) :
    Countable (Algebra.adjoin k B) := by
  letI : Countable (IntermediateField.adjoin k B) :=
    mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le k B).trans
      (max_le (max_le (mk_le_aleph0_iff.mpr inferInstance) hB.le_aleph0) le_rfl))
  exact (Subalgebra.inclusion_injective
    (IntermediateField.algebra_adjoin_le_adjoin k B)).countable

theorem field_countable [Countable k] (hB : B.Countable) :
    (fieldOf k B : Set ℂ).Countable := by
  letI := adjoin_countable k hB
  exact (Algebraic.countable (Algebra.adjoin k B) ℂ).mono fun _ h ↦ (mem_fieldOf k).mp h

/-- Transcendence degree for finite sets of coordinates. -/
def trSize (B : Set ℂ) : ℕ := ((matroid k ℂ).eRk B).toNat

@[simp] theorem trSize_empty : trSize k ∅ = 0 := by simp [trSize]

private theorem finite_rank (hB : B.Finite) : (matroid k ℂ).eRk B ≠ ⊤ :=
  ((matroid k ℂ).eRk_le_encard B).trans_lt hB.encard_lt_top |>.ne

theorem trSize_le (hB : B.Finite) : trSize k B ≤ B.ncard :=
  ENat.toNat_le_toNat ((matroid k ℂ).eRk_le_encard _) hB.encard_lt_top.ne

theorem trSize_le_of_subset (hC : C.Finite) (h : B ⊆ fieldOf k C) :
    trSize k B ≤ trSize k C := by
  rw [fieldOf_eq] at h
  exact ENat.toNat_le_toNat (((matroid k ℂ).eRk_mono h).trans_eq
    ((matroid k ℂ).eRk_closure_eq C)) (finite_rank k hC)

theorem trSize_mono (hC : C.Finite) (h : B ⊆ C) : trSize k B ≤ trSize k C :=
  trSize_le_of_subset k hC (h.trans (subset_fieldOf k C))

theorem trSize_insert (hB : B.Finite) (z : ℂ) :
    trSize k (insert z B) ≤ trSize k B + 1 := by
  have h := ENat.toNat_le_toNat ((matroid k ℂ).eRk_insert_le_add_one z B)
    (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (finite_rank k hB),by simp⟩).ne
  rwa [ENat.toNat_add (finite_rank k hB) (by simp), ENat.toNat_one] at h

theorem trSize_insert_eq (hB : B.Finite) (hz : z ∈ fieldOf k B) :
    trSize k (insert z B) = trSize k B :=
  le_antisymm (trSize_le_of_subset k hB (Set.insert_subset hz (subset_fieldOf k B)))
    (trSize_mono k (hB.insert z) (Set.subset_insert ..))

theorem trSize_insert_new (hB : B.Finite) (hz : z ∉ fieldOf k B) :
    trSize k (insert z B) = trSize k B + 1 := by
  have h : z ∈ (matroid k ℂ).E \ (matroid k ℂ).closure B :=
    ⟨Set.mem_univ _,by rwa [← fieldOf_eq]⟩
  rw [trSize,Matroid.eRk_insert_eq_add_one h,ENat.toNat_add (finite_rank k hB) (by simp),
    ENat.toNat_one,trSize]

theorem select_basis (hB : B.Finite) :
    ∃ S ⊆ B, S.Finite ∧ S.ncard = trSize k B ∧ fieldOf k S = fieldOf k B := by
  obtain ⟨S,h⟩ := (matroid k ℂ).exists_isBasis B (Set.subset_univ _)
  refine ⟨S,h.subset,hB.subset h.subset,congrArg ENat.toNat h.encard_eq_eRk,?_⟩
  exact SetLike.coe_injective (by rw [fieldOf_eq,fieldOf_eq,h.closure_eq_closure])

end TerminalGeometry.Parameters

end

end ComplexRank

section ExtendScalarsAut

/-!
# Extending isomorphisms of polynomial rings inside ℂ

Isomorphisms between polynomial rings on transcendence bases lift to
the algebraic closure. We use this both for changing coefficients and
for matching two bases.
-/

noncomputable section
namespace TerminalGeometry.Parameters

open MvPolynomial

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra R ℂ]

theorem extend_polynomial_equiv {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w)
    (e : MvPolynomial ι R ≃+* MvPolynomial κ R) :
    ∃ σ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι R, σ (aeval v p) = aeval w (e p) := by
  let S := Algebra.adjoin R (Set.range v)
  let T := Algebra.adjoin R (Set.range w)
  let f := hv.1.aevalEquiv.toRingEquiv
  let g := hw.1.aevalEquiv.toRingEquiv
  let a : S ≃+* T := (f.symm.trans e).trans g
  letI : IsAlgClosure S ℂ := ⟨inferInstance,hv.isAlgebraic⟩
  letI : IsAlgClosure T ℂ := ⟨inferInstance,hw.isAlgebraic⟩
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ a
  have he (x : S) : σ (algebraMap S ℂ x) = algebraMap T ℂ (a x) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ a x
  have hf (p) : algebraMap S ℂ (f p) = aeval v p := hv.1.algebraMap_aevalEquiv _
  have hg (p) : algebraMap T ℂ (g p) = aeval w p := hw.1.algebraMap_aevalEquiv _
  refine ⟨σ,fun p ↦ ?_⟩
  rw [← hf,he,← hg]
  change algebraMap T ℂ (g (e (f.symm (f p)))) = _
  rw [f.symm_apply_apply]

theorem extend_coefficients {K : Type} [Field K] [Algebra K ℂ] (e : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (e x) := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨σ,hσ⟩ := extend_polynomial_equiv hT hT (mapEquiv T e)
  exact ⟨σ,fun x ↦ by simpa using hσ (C x)⟩

theorem match_basis {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) (p : ι ≃ κ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x : R, σ (algebraMap R ℂ x) = algebraMap R ℂ x) ∧
      ∀ i, σ (v i) = w (p i) := by
  obtain ⟨σ,hσ⟩ := extend_polynomial_equiv hv hw (renameEquiv R p).toRingEquiv
  refine ⟨σ,fun x ↦ ?_,fun i ↦ ?_⟩
  · simpa using hσ (C x)
  simpa using hσ (X i)

end TerminalGeometry.Parameters

end

end ExtendScalarsAut

section ComplexAut

/-!
# Moving a transcendental coordinate

Any two transcendental elements over the same subfield are conjugate.
If such an element exists the set of them has cardinality continuum,
regardless of the cardinality of the subfield.
-/

noncomputable section
open Cardinal
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ) (B : Set ℂ)

/-- Automorphisms fixing k and each given parameter. -/
def Fixes (σ : ℂ ≃+* ℂ) : Prop := (∀ z ∈ k, σ z = z) ∧ ∀ z ∈ B, σ z = z

variable {k B}

theorem Fixes.symm {σ : ℂ ≃+* ℂ} (h : Fixes k B σ) : Fixes k B σ.symm :=
  ⟨fun z hz ↦ σ.symm_apply_eq.mpr (h.1 z hz).symm,
   fun z hz ↦ σ.symm_apply_eq.mpr (h.2 z hz).symm⟩

theorem Fixes.union {C : Set ℂ} {σ : ℂ ≃+* ℂ} (h : Fixes k B σ) (hc : ∀ z ∈ C, σ z = z) :
    Fixes k (B ∪ C) σ :=
  ⟨h.1,fun z hz ↦ hz.elim (h.2 z) (hc z)⟩

theorem Fixes.mono {C : Set ℂ} {σ : ℂ ≃+* ℂ} (h : Fixes k B σ) (hc : C ⊆ B) :
    Fixes k C σ := ⟨h.1,fun z hz ↦ h.2 z (hc hz)⟩

theorem conjugate_transcendentals {z w : ℂ} (hz : z ∉ fieldOf k B) (hw : w ∉ fieldOf k B) :
    ∃ σ, Fixes k B σ ∧ σ z = w := by
  classical
  let R := Algebra.adjoin k B
  have hi {x : ℂ} (hx : x ∉ fieldOf k B) : AlgebraicIndepOn R id {x} := by
    apply (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set ℂ))).mpr
    exact fun h ↦ hx ((mem_fieldOf k).mpr h)
  obtain ⟨S,hzS,hS⟩ := exists_isTranscendenceBasis_superset (hi hz)
  obtain ⟨T,hwT,hT⟩ := exists_isTranscendenceBasis_superset (hi hw)
  obtain ⟨p⟩ := Cardinal.eq.mp (hS.cardinalMk_eq hT)
  let i : S := ⟨z,hzS rfl⟩
  let j : T := ⟨w,hwT rfl⟩
  obtain ⟨σ,hσ,h⟩ := match_basis hS hT (p.trans (Equiv.swap (p i) j))
  refine ⟨σ,⟨fun x hx ↦ hσ ⟨x,R.algebraMap_mem (⟨x,hx⟩ : k)⟩,
    fun x hx ↦ hσ ⟨x,Algebra.subset_adjoin hx⟩⟩,?_⟩
  exact (h i).trans (congrArg Subtype.val (Equiv.swap_apply_left (p i) j))

theorem complement_equiv {F : Subfield ℂ} {z : ℂ} (hz : z ∉ F) :
    Nonempty (ℂ ≃ ↥((F : Set ℂ)ᶜ)) := by
  let f : F → ↥((F : Set ℂ)ᶜ) := fun x ↦ ⟨z + x.val,fun h ↦ hz (by
    simpa using F.sub_mem h x.property)⟩
  have h : Function.Injective f :=
    fun _ _ e ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val e))
  have he := mk_le_of_injective h
  apply Cardinal.eq.mp
  exact (mk_sum_compl (F : Set ℂ)).symm.trans
    (add_eq_right ((aleph0_le_mk F).trans he) he)

/-- A transcendental coordinate has continuum many conjugates. -/
theorem many_conjugates {z : ℂ} (hz : z ∉ fieldOf k B) :
    ∃ T : Set ℂ, Nonempty (ℂ ≃ T) ∧ ∀ t ∈ T, ∃ σ, Fixes k B σ ∧ σ z = t :=
  ⟨_,complement_equiv hz,fun _ ht ↦ conjugate_transcendentals hz ht⟩

theorem algebraic_of_countable {T : Set ℂ}
    (ht : T.Countable) {z : ℂ} (h : ∀ σ, Fixes k B σ → σ z ∈ T) :
    z ∈ fieldOf k B := by
  by_contra hn
  obtain ⟨S,⟨e⟩,hs⟩ := many_conjugates hn
  have he : S ⊆ T := by
    intro t hT
    obtain ⟨σ,hσ,rfl⟩ := hs _ hT
    exact h σ hσ
  letI : Countable S := (ht.mono he).to_subtype
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact not_countable e.injective.countable

theorem algebraic_of_finite {T : Set ℂ} (ht : T.Finite)
    {z : ℂ} (h : ∀ σ, Fixes k B σ → σ z ∈ T) : z ∈ fieldOf k B :=
  algebraic_of_countable ht.countable h

end TerminalGeometry.Parameters

end

end ComplexAut

section ExtendEmbedding

/-!
# Extending algebraic embeddings to automorphisms of ℂ

First lift inside the relative algebraic closure. Its automorphisms
extend through a transcendence basis to the whole field.
-/

noncomputable section
namespace TerminalGeometry.Parameters

theorem lift_embedding {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {E : IntermediateField K L} [Algebra.IsAlgebraic K E]
    (φ : E →ₐ[K] L) :
    ∃ e : (algebraicClosure K L) ≃ₐ[K] (algebraicClosure K L),
      ∀ x : E, ∃ y : algebraicClosure K L, (y : L) = x ∧ (e y : L) = φ x := by
  let A := algebraicClosure K L
  have h : E ≤ A := by
    intro x hx
    let y : E := ⟨x,hx⟩
    have hy : IsAlgebraic K y := Algebra.IsAlgebraic.isAlgebraic y
    have hz : IsAlgebraic K x := hy.algHom E.val
    exact mem_algebraicClosure_iff.mpr hz
  letI : Algebra E A := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  let f : E →ₐ[K] A := φ.codRestrict A.toSubalgebra fun x ↦
    mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom φ (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x))
  let g := f.liftNormal A
  let e := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  refine ⟨e,fun x ↦ ⟨algebraMap E A x,rfl,?_⟩⟩
  have hx : e (algebraMap E A x) = f x := (f.liftNormal_commutes A x).trans (by rfl)
  rw [hx]
  rfl

variable {k : Subfield ℂ}

theorem extend_embedding {E : IntermediateField k ℂ} [Algebra.IsAlgebraic k E]
    (φ : E →ₐ[k] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, Fixes k ∅ σ ∧ ∀ x : E, σ x = φ x := by
  let A := algebraicClosure k ℂ
  obtain ⟨e,he⟩ := lift_embedding φ
  obtain ⟨σ,hσ⟩ := extend_coefficients e.toRingEquiv
  refine ⟨σ,⟨fun x hx ↦ ?_,fun _ hx ↦ hx.elim⟩,fun x ↦ ?_⟩
  · have hx' := hσ (algebraMap k A ⟨x,hx⟩)
    change σ x = algebraMap A ℂ (e (algebraMap k A ⟨x,hx⟩)) at hx'
    rw [e.commutes] at hx'
    exact hx'
  obtain ⟨y,hy,hye⟩ := he x
  exact (congrArg σ hy.symm).trans ((hσ y).trans hye)

end TerminalGeometry.Parameters

end

end ExtendEmbedding

section TranscendenceLimit

/-!
# How many parameters are available over a subfield of ℂ?

A finite parameter set can be extended by a transcendental number
precisely when its rank is strictly below the transcendence degree of
ℂ. In this case the number can avoid any prescribed finite set.
-/

noncomputable section
open AlgebraicIndependent Cardinal
open scoped ENat
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {m n : ℕ}

/-- The ambient field has room for n independent parameters over k. -/
def Available (k : Subfield ℂ) (n : ℕ) : Prop := (n : Cardinal) ≤ Algebra.trdeg k ℂ

theorem Available.mono (h : Available k n) (hm : m ≤ n) : Available k m :=
  (Nat.cast_le.mpr hm).trans h

@[simp] theorem available_zero (k : Subfield ℂ) : Available k 0 := by
  simp [Available]

theorem available_countable (k : Subfield ℂ) [Countable k] (n : ℕ) : Available k n := by
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis k ℂ
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hT (mk_le_aleph0_iff.mpr inferInstance) aleph0_lt_mk
  rw [Available,← hT.cardinalMk_eq_trdeg,← he]
  exact (nat_lt_aleph0 n).le.trans (aleph0_le_mk ℂ)

theorem available_iff : Available k n ↔ (n : ℕ∞) ≤ (matroid k ℂ).eRank := by
  rw [Available,← Cardinal.natCast_le_toENat_iff,← matroid_cRank_eq, Matroid.toENat_cRank_eq]

theorem trSize_cast (k : Subfield ℂ) (hB : B.Finite) :
    (trSize k B : ℕ∞) = (matroid k ℂ).eRk B :=
  ENat.coe_toNat (((matroid k ℂ).eRk_le_encard B).trans_lt hB.encard_lt_top).ne

theorem trSize_available (k : Subfield ℂ) (hB : B.Finite) : Available k (trSize k B) := by
  rw [available_iff,trSize_cast k hB]
  exact Matroid.eRk_le_eRank _ _

theorem available_succ_iff (hB : B.Finite) :
    Available k (trSize k B + 1) ↔ ∃ z, z ∉ fieldOf k B := by
  constructor
  · intro h
    by_contra! he
    have hc : (matroid k ℂ).E ⊆ (matroid k ℂ).closure B := by
      rw [← fieldOf_eq]
      exact fun x _ ↦ he x
    have hd := (matroid k ℂ).eRk_mono hc
    rw [Matroid.eRk_ground, Matroid.eRk_closure_eq, ← trSize_cast k hB] at hd
    have hle := (available_iff.mp h).trans hd
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp hle)
  rintro ⟨z,hz⟩
  rw [← trSize_insert_new k hB hz]
  exact trSize_available k (hB.insert z)

theorem Available.avoid (hB : B.Finite) (ha : Available k (trSize k B + 1))
    {T : Set ℂ} (hT : T.Finite) : ∃ z ∉ T, z ∉ fieldOf k B := by
  obtain ⟨z,hz⟩ := (available_succ_iff hB).mp ha
  obtain ⟨e⟩ := complement_equiv hz
  have hi := Set.infinite_coe_iff.mp (e.infinite_iff.mp inferInstance)
  obtain ⟨y,hy,ht⟩ := hi.exists_notMem_finite hT
  exact ⟨y,ht,hy⟩

end TerminalGeometry.Parameters

end

end TranscendenceLimit

section InvariantFibers

/-!
# Constructible sets and their one-coordinate fibers

Stability under field automorphisms is all the descent data used by
the dimension argument. It passes to the loci of finite nonempty and
infinite fibers of a projection.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {B : Set ℂ}
  {S : Set (ι ⊕ Unit → ℂ)} {x : ι → ℂ} {z : ℂ}

/-- Invariance under field automorphisms fixing k and the parameters B. -/
def Stable (k : Subfield ℂ) (B : Set ℂ) (T : Set (ι → ℂ)) : Prop :=
  ∀ σ, Fixes k B σ → ∀ x ∈ T, σ ∘ x ∈ T

theorem Stable.iff {T : Set (ι → ℂ)} (h : Stable k B T) {σ : ℂ ≃+* ℂ}
    (hs : Fixes k B σ) : σ ∘ x ∈ T ↔ x ∈ T := by
  refine ⟨fun hx ↦ ?_,h σ hs x⟩
  have he : σ.symm ∘ σ ∘ x = x := funext fun _ ↦ σ.symm_apply_apply _
  exact he ▸ h σ.symm hs.symm _ hx

theorem Stable.line (h : Stable k B S) {σ : ℂ ≃+* ℂ} (hs : Fixes k B σ) :
    lineFiber S (σ ∘ x) = σ '' lineFiber S x := by
  ext t
  obtain ⟨s,rfl⟩ := σ.surjective t
  rw [Set.mem_image]
  simp only [σ.injective.eq_iff, exists_eq_right]
  change Line.join (σ ∘ x) (σ s) ∈ S ↔ Line.join x s ∈ S
  rw [show Line.join (σ ∘ x) (σ s) = σ ∘ Line.join x s by funext i; cases i <;> rfl]
  exact h.iff hs

def finiteBase (S : Set (ι ⊕ Unit → ℂ)) :=
  {x | (lineFiber S x).Nonempty ∧ (lineFiber S x).Finite}

def largeBase (S : Set (ι ⊕ Unit → ℂ)) := {x | (lineFiber S x).Infinite}

theorem Stable.finiteBase (h : Stable k B S) : Stable k B (finiteBase S) := by
  intro σ hs x hx
  change (lineFiber S _).Nonempty ∧ (lineFiber S _).Finite
  rw [h.line hs]
  exact ⟨hx.1.image _,hx.2.image _⟩

theorem Stable.largeBase (h : Stable k B S) : Stable k B (largeBase S) := by
  intro σ hs x hx
  change (lineFiber S _).Infinite
  rw [h.line hs]
  exact Set.Infinite.image σ.injective.injOn hx

theorem fiber_dichotomy [Fintype ι] (hs : ConstructibleSet S) (x : ι → ℂ) :
    (lineFiber S x).Finite ∨ (lineFiber S x)ᶜ.Finite := by
  apply hs.induction_on (P := fun T ↦ (lineFiber T x).Finite ∨ (lineFiber T x)ᶜ.Finite)
  · intro f
    obtain ⟨p,hp⟩ := Line.polynomial f
    by_cases h : Line.specialize p x = 0
    · right
      apply Set.finite_empty.subset
      intro y hy
      apply False.elim
      apply hy
      change MvPolynomial.eval (Line.join x y) f = 0
      rw [hp,h,Polynomial.eval_zero]
    left
    exact (Polynomial.finite_setOf_isRoot h).subset fun y hy ↦ by
      change MvPolynomial.eval (Line.join x y) f = 0 at hy
      rwa [hp] at hy
  · right
    simp [lineFiber]
  · rintro T U (ht|ht) hu
    · exact Or.inl (ht.inter_of_left (lineFiber U x))
    rcases hu with hu|hu
    · exact Or.inl (hu.inter_of_right (lineFiber T x))
    right
    exact (ht.union hu).subset fun y hy ↦ not_and_or.mp hy
  · rintro T U ht (hu|hu)
    · rcases ht with ht|ht
      · exact Or.inl (ht.union hu)
      exact Or.inr (ht.subset fun _ h h' ↦ h (Or.inl h'))
    exact Or.inr (hu.subset fun _ h h' ↦ h (Or.inr h'))
  · rintro T (ht|ht)
    · exact Or.inr (ht.subset fun _ h ↦ not_not.mp h)
    exact Or.inl ht

theorem finite_fiber_algebraic (h : Stable k B S)
    (hf : (lineFiber S x).Finite) (hz : z ∈ lineFiber S x) :
    z ∈ fieldOf k (B ∪ Set.range x) := by
  apply algebraic_of_finite hf
  intro σ hσ
  have he : σ ∘ x = x := funext fun i ↦ hσ.2 _ (Or.inr (Set.mem_range_self i))
  have hh := h.line (x := x) (hσ.mono Set.subset_union_left)
  rw [he] at hh
  exact hh.symm ▸ Set.mem_image_of_mem σ hz

variable [Fintype ι]

theorem large_fiber_new (hB : B.Finite) (hs : ConstructibleSet S) (hx : x ∈ largeBase S)
    (ha : Available k (trSize k (B ∪ Set.range x) + 1)) :
    ∃ z ∈ lineFiber S x, z ∉ fieldOf k (B ∪ Set.range x) := by
  obtain ⟨z,hz,h⟩ := ha.avoid (hB.union (Set.finite_range x))
    ((fiber_dichotomy hs x).resolve_left hx)
  exact ⟨z,not_not.mp hz,h⟩

theorem large_fiber_base (hs : ConstructibleSet S) (hx : x ∈ largeBase S) :
    ∃ z ∈ lineFiber S x, z ∈ k := by
  have hc := (fiber_dichotomy hs x).resolve_left hx
  have hk : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  obtain ⟨z,hz,he⟩ := hk.exists_notMem_finite hc
  exact ⟨z,not_not.mp he,hz⟩

end TerminalGeometry.Parameters

end

end InvariantFibers

section PointRank

/-!
# Transcendence degree of a point relative to a finite parameter set

For a constructible set, the spectrum property means that the ranks
of its points fill every integer from zero to its dimension, up to
the available transcendence degree of the ambient field.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} (k : Subfield ℂ) (B : Set ℂ)

/-- The extra transcendence degree supplied by a tuple. -/
def rankAt (x : ι → ℂ) : ℕ := trSize k (B ∪ Set.range x) - trSize k B

@[simp] theorem rankAt_empty (x : ι → ℂ) : rankAt k ∅ x = trSize k (Set.range x) := by
  simp [rankAt]

def Spectrum (S : Set (ι → ℂ)) : Prop :=
  ∀ n, natDim n ≤ affineDim S ↔ ∃ x ∈ S, rankAt k B x = n

/-- The relative rank spectrum including the ambient bound. -/
def Truncated (S : Set (ι → ℂ)) : Prop :=
  ∀ n, natDim n ≤ affineDim S ∧ Available k (trSize k B + n) ↔ ∃ x ∈ S, rankAt k B x = n

variable {k B} {S T : Set (ι → ℂ)} {n : ℕ}

theorem Spectrum.upper (h : Spectrum k B S) {x : ι → ℂ} (hx : x ∈ S) :
    natDim (rankAt k B x) ≤ affineDim S := (h _).mpr ⟨x,hx,rfl⟩

theorem Truncated.upper (h : Truncated k B S) {x : ι → ℂ} (hx : x ∈ S) :
    natDim (rankAt k B x) ≤ affineDim S := ((h _).mpr ⟨x,hx,rfl⟩).1

theorem Truncated.union (h : Truncated k B S) (g : Truncated k B T) :
    Truncated k B (S ∪ T) := by
  intro i
  rw [affineDim_union,le_max_iff,or_and_right,h,g]
  exact ⟨fun hn ↦ hn.elim (fun ⟨x,hx,e⟩ ↦ ⟨x,Or.inl hx,e⟩) (fun ⟨x,hx,e⟩ ↦ ⟨x,Or.inr hx,e⟩),
    fun ⟨x,hx,e⟩ ↦ hx.elim (fun hs ↦ Or.inl ⟨x,hs,e⟩) (fun ht ↦ Or.inr ⟨x,ht,e⟩)⟩

theorem rankAt_add [Finite ι] (k : Subfield ℂ) (hB : B.Finite) (x : ι → ℂ) :
    trSize k B + rankAt k B x = trSize k (B ∪ Set.range x) :=
  Nat.add_sub_of_le (trSize_mono k (hB.union (Set.finite_range _)) Set.subset_union_left)

theorem range_join (x : ι → ℂ) (z : ℂ) :
    B ∪ Set.range (Line.join x z) = insert z (B ∪ Set.range x) := by
  apply Set.ext
  intro t
  constructor
  · rintro (h|⟨i,rfl⟩)
    · exact Or.inr (Or.inl h)
    rcases i with i|⟨⟩
    · exact Or.inr (Or.inr ⟨i,rfl⟩)
    · exact Or.inl rfl
  · rintro (rfl|h|⟨i,rfl⟩)
    · exact Or.inr ⟨.inr (),rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨.inl i,rfl⟩

variable [Finite ι] {x : ι → ℂ} {z : ℂ}

theorem rankAt_join (hB : B.Finite) (k : Subfield ℂ) (x : ι → ℂ) (z : ℂ) :
    rankAt k B (Line.join x z) ≤ rankAt k B x + 1 := by
  unfold rankAt
  rw [range_join]
  have := trSize_insert k (hB.union (Set.finite_range x)) z
  omega

theorem rankAt_old (hB : B.Finite) (hz : z ∈ fieldOf k (B ∪ Set.range x)) :
    rankAt k B (Line.join x z) = rankAt k B x := by
  unfold rankAt
  rw [range_join,trSize_insert_eq k (hB.union (Set.finite_range _)) hz]

theorem rankAt_new (hB : B.Finite) (hz : z ∉ fieldOf k (B ∪ Set.range x)) :
    rankAt k B (Line.join x z) = rankAt k B x + 1 := by
  unfold rankAt
  have h := hB.union (Set.finite_range x)
  rw [range_join,trSize_insert_new k h hz]
  have := trSize_mono k h Set.subset_union_left
  omega

end TerminalGeometry.Parameters

end

end PointRank

section SpectrumLines

/-!
# Computing the spectrum by projection along a line

Finite nonempty fibers preserve ranks. In a cofinite fiber a value
from k preserves rank and a value outside the relative algebraic
closure increases rank by one whenever the ambient bound permits it.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {B : Set ℂ}
  {S : Set (ι ⊕ Unit → ℂ)}

theorem finite_step (hB : B.Finite) (hs : ConstructibleSet S) (ha : Stable k B S)
    (h : Truncated k B (finiteBase S)) :
    Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ finiteBase S} := by
  intro n
  have hd := affineDim_lineFinite (T := finiteBase S) hs (fun _ hx ↦ hx)
  rw [hd, h]
  have he (x : ι → ℂ) (hx : x ∈ finiteBase S) (z : ℂ) (hz : z ∈ lineFiber S x) :
      rankAt k B (Line.join x z) = rankAt k B x :=
    rankAt_old hB (finite_fiber_algebraic ha hx.2 hz)
  constructor
  · rintro ⟨x,hx,hn⟩
    obtain ⟨z,hz⟩ := hx.1
    exact ⟨Line.join x z,⟨hz,hx⟩,(he x hx z hz).trans hn⟩
  rintro ⟨w,⟨hw,hx⟩,hn⟩
  have hz : w (.inr ()) ∈ lineFiber S (w ∘ Sum.inl) := by
    change Line.join _ _ ∈ S
    rwa [Line.join_proj]
  refine ⟨_,hx,?_⟩
  rw [← he _ hx _ hz, Line.join_proj, hn]

theorem large_step (hB : B.Finite) (hs : ConstructibleSet S)
    (h : Truncated k B (largeBase S)) :
    Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ largeBase S} := by
  intro n
  have hd := affineDim_lineInfinite (T := largeBase S) hs (fun _ hx ↦ hx)
  constructor
  · rintro ⟨hn,hav⟩
    obtain ⟨w,_,hw⟩ := Fibers.nonempty_of_dim hn
    obtain ⟨d,hd'⟩ := Fibers.affine_nat (S := largeBase S) ⟨_,hw⟩
    rw [hd,hd',← natDim_add,natDim_le_natDim] at hn
    cases n with
    | zero =>
      obtain ⟨x,hx,he⟩ := (h 0).mp ⟨by rw [hd',natDim_le_natDim]; omega,hav⟩
      obtain ⟨z,hz,hk⟩ := large_fiber_base (k := k) hs hx
      exact ⟨Line.join x z,⟨hz,hx⟩,(rankAt_old hB (x := x) (base_le k _ hk)).trans he⟩
    | succ i =>
      obtain ⟨x,hx,he⟩ := (h i).mp
        ⟨by rw [hd',natDim_le_natDim]; omega,hav.mono (by omega)⟩
      have ht' : Available k (trSize k (B ∪ Set.range x) + 1) := by
        rw [← rankAt_add k hB x,he,Nat.add_assoc]
        exact hav
      obtain ⟨z,hz,ht⟩ := large_fiber_new hB hs hx ht'
      exact ⟨Line.join x z,⟨hz,hx⟩,(rankAt_new hB ht).trans (congrArg Nat.succ he)⟩
  rintro ⟨w,⟨_,hx⟩,hn⟩
  rw [hd,← hn,rankAt_add k hB w]
  refine ⟨?_,trSize_available k (hB.union (Set.finite_range w))⟩
  have hle := rankAt_join hB k (w ∘ Sum.inl) (w (.inr ()))
  rw [Line.join_proj] at hle
  apply (natDim_le_natDim.mpr hle).trans
  rw [natDim_add]
  exact add_le_add (h.upper hx) le_rfl

omit [Fintype ι] in
theorem spectrum_step (hf : Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ finiteBase S})
    (hl : Truncated k B {w | w ∈ S ∧ w ∘ Sum.inl ∈ largeBase S}) :
    Truncated k B S := by
  have hu : {w | w ∈ S ∧ w ∘ Sum.inl ∈ finiteBase S} ∪
      {w | w ∈ S ∧ w ∘ Sum.inl ∈ largeBase S} = S := by
    apply Set.Subset.antisymm
    · exact fun _ h ↦ h.elim And.left And.left
    intro w hw
    rcases (lineFiber S (w ∘ Sum.inl)).finite_or_infinite with h|h
    · left
      refine ⟨hw,⟨w (.inr ()),?_⟩,h⟩
      change Line.join _ _ ∈ S
      rwa [Line.join_proj]
    exact Or.inr ⟨hw,h⟩
  exact hu ▸ hf.union hl

end TerminalGeometry.Parameters

end

end SpectrumLines

section PointSpectrum

/-!
# Dimension by transcendence degrees of points

For a constructible subset of complex affine space stable under
automorphisms fixing a subfield and finitely many parameters, the
relative ranks attained are bounded by the dimension and the remaining
transcendence degree. Both bounds together describe the exact range.
For countable subfields the second bound is automatic.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ) (B : Set ℂ)

private def Property (ι : Type) : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → Stable k B S → Truncated k B S

private theorem relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : Property k B ι) : Property k B κ := by
  intro S hs ha n
  let T := (fun x : ι → ℂ ↦ x ∘ e.symm) ⁻¹' S
  have ht : ConstructibleSet T := hs.preimage
    (f := fun x : ι → ℂ ↦ x ∘ e.symm) (fun i ↦ PolyOn.coord id (e.symm i))
  have hb : Stable k B T := fun σ hσ x hx ↦ ha σ hσ (x ∘ e.symm) hx
  have he : (fun x : ι → ℂ ↦ x ∘ e.symm) '' T = S := by
    apply Set.image_preimage_eq
    exact fun x ↦ ⟨x ∘ e, by funext i; simp⟩
  have hd := affineDim_relabel e.symm T
  rw [he] at hd
  rw [hd,ih T ht hb n]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ e.symm,hx,by rw [rankAt,e.symm.surjective.range_comp,rankAt]⟩
  rintro ⟨x,hx,rfl⟩
  have hx' : x ∘ e ∈ T := by
    change (x ∘ e) ∘ e.symm ∈ S
    rwa [show (x ∘ e) ∘ e.symm = x by funext i; simp]
  exact ⟨_,hx',by rw [rankAt,e.surjective.range_comp,rankAt]⟩

private theorem empty (hB : B.Finite) : Property k B PEmpty := by
  intro S _ _ n
  have hr (x : PEmpty → ℂ) : rankAt k B x = 0 := by simp [rankAt,Set.range_eq_empty]
  constructor
  · rintro ⟨hn,_⟩
    obtain ⟨x,hx⟩ := Fibers.nonempty_of_dim hn
    have h := hn.trans (affineDim_le_zero_of_finite (Set.toFinite _))
    exact ⟨x,hx,(hr x).trans (Nat.eq_zero_of_le_zero (natDim_le_natDim.mp h)).symm⟩
  rintro ⟨x,hx,rfl⟩
  rw [hr, add_zero, ← affineDim_singleton x]
  refine ⟨?_,trSize_available k hB⟩
  exact affineDim_mono (Set.singleton_subset_iff.mpr hx)

variable {B} {ι : Type} [Fintype ι]

private theorem point_spectrum (hB : B.Finite) : Property k B ι := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ Property k B α) ?_ (empty k B hB) ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact relabel k B e ih
  intro α _ ih
  let e : α ⊕ Unit ≃ Option α :=
    ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
  apply relabel k B e
  intro S hs ha
  exact spectrum_step (finite_step hB hs ha (ih _ hs.lineFinite ha.finiteBase))
    (large_step hB hs (ih _ hs.lineInfinite ha.largeBase))

variable {k} {S : Set (ι → ℂ)}

theorem Stable.truncated (ha : Stable k B S) (hB : B.Finite) (hs : ConstructibleSet S) :
    Truncated k B S := point_spectrum k hB S hs ha

theorem Stable.dimension_iff (ha : Stable k ∅ S) (hs : ConstructibleSet S) (n : ℕ) :
    natDim n ≤ affineDim S ∧ Available k n ↔ ∃ x ∈ S, trSize k (Set.range x) = n := by
  simpa only [rankAt_empty,trSize_empty,zero_add] using ha.truncated Set.finite_empty hs n

theorem Stable.point_bound (ha : Stable k ∅ S) (hs : ConstructibleSet S) {x : ι → ℂ} (hx : x ∈ S) :
    natDim (trSize k (Set.range x)) ≤ affineDim S :=
  ((ha.dimension_iff hs _).mpr ⟨x,hx,rfl⟩).1

variable [Countable k]

theorem Stable.spectrum (ha : Stable k B S) (hB : B.Finite) (hs : ConstructibleSet S) :
    Spectrum k B S := by
  intro n
  rw [← ha.truncated hB hs, and_iff_left (available_countable k _)]

theorem Stable.dimension (ha : Stable k ∅ S) (hs : ConstructibleSet S) (n : ℕ) :
    natDim n ≤ affineDim S ↔ ∃ x ∈ S, trSize k (Set.range x) = n := by
  simpa only [rankAt_empty] using ha.spectrum Set.finite_empty hs n

end TerminalGeometry.Parameters

end

end PointSpectrum

section ConjugateRank

/-!
# Rank is invariant under conjugation fixing the base field
-/

noncomputable section
open AlgebraicIndependent
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {σ : ℂ ≃+* ℂ} {ι : Type}

private theorem independent_image (h : Fixes k B σ) {S : Set ℂ}
    (hs : (matroid k ℂ).Indep S) : (matroid k ℂ).Indep (σ '' S) := by
  let f : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ h.1 _ r.property⟩
  have ha : AlgebraicIndependent k ((↑) : S → ℂ) := matroid_indep_iff.mp hs
  have hi : AlgebraicIndependent k (σ ∘ ((↑) : S → ℂ)) :=
    ha.map' (f := f) σ.injective
  have he : Set.range (σ ∘ ((↑) : S → ℂ)) = σ '' S := by
    rw [Set.range_comp,Subtype.range_val]
  rw [← he]
  exact matroid_indep_iff.mpr hi.coe_range

private theorem rank_image_le (h : Fixes k B σ) (S : Set ℂ) :
    (matroid k ℂ).eRk S ≤ (matroid k ℂ).eRk (σ '' S) := by
  obtain ⟨I,hi⟩ := (matroid k ℂ).exists_isBasis S (Set.subset_univ _)
  have hj := (independent_image h hi.indep).encard_le_eRk_of_subset
    (Set.image_mono hi.subset)
  rw [← hi.encard_eq_eRk]
  exact (σ.injective.injOn.encard_image).symm.le.trans hj

theorem Fixes.trSize_image (h : Fixes k B σ) (S : Set ℂ) :
    trSize k (σ '' S) = trSize k S := by
  have hr := rank_image_le h.symm (σ '' S)
  have he : σ.symm '' (σ '' S) = S := by
    rw [← Set.image_comp,show (σ.symm ∘ σ) = id by funext x; simp,Set.image_id]
  rw [he] at hr
  exact congrArg ENat.toNat (le_antisymm hr (rank_image_le h S))

theorem Fixes.rankAt_image (h : Fixes k ∅ σ) (B : Set ℂ) (x : ι → ℂ) :
    rankAt k (σ '' B) (σ ∘ x) = rankAt k B x := by
  rw [rankAt,Set.range_comp,← Set.image_union,h.trSize_image,h.trSize_image,rankAt]

theorem Fixes.point (h : Fixes k B σ) (x : ι → ℂ) :
    trSize k (Set.range (σ ∘ x)) = trSize k (Set.range x) := by
  rw [Set.range_comp,h.trSize_image]

end TerminalGeometry.Parameters

end

end ConjugateRank

section PointConjugacy

/-!
# Dimension and multiplicity under field automorphisms

A positive-rank point already has continuum many conjugates. Conjugate
constructible sets stable over conjugate parameters have equal dimension.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} [Countable k]
  {S T : Set (ι → ℂ)} {σ : ℂ ≃+* ℂ} {x : ι → ℂ}

omit [Fintype ι] [Countable k] in
theorem Stable.many (ha : Stable k ∅ S) (hx : x ∈ S)
    (hp : 0 < trSize k (Set.range x)) :
    #ℂ ≤ #↥{y ∈ S | trSize k (Set.range y) = trSize k (Set.range x)} := by
  have hh : ¬ Set.range x ⊆ fieldOf k ∅ := by
    intro h
    have hl := trSize_le_of_subset k Set.finite_empty h
    rw [trSize_empty] at hl
    exact (not_lt.mpr hl) hp
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp hh
  obtain ⟨U,⟨e⟩,hu⟩ := many_conjugates hi
  choose f hf he using fun t : U ↦ hu t t.property
  let g : U → {y ∈ S | trSize k (Set.range y) = trSize k (Set.range x)} :=
    fun t ↦ ⟨f t ∘ x,ha _ (hf t) _ hx,(hf t).point x⟩
  have hg : Function.Injective g := by
    intro t u h
    have hh : f t (x i) = f u (x i) := congrFun (congrArg Subtype.val h) i
    rw [he,he] at hh
    exact Subtype.ext hh
  exact (mk_congr e).le.trans (mk_le_of_injective hg)

theorem dim_conjugate {B : Set ℂ} (hB : B.Finite) (hσ : Fixes k ∅ σ)
    (hs : ConstructibleSet S) (ht : ConstructibleSet T)
    (ha : Stable k B S) (hb : Stable k (σ '' B) T)
    (h : ∀ x, σ ∘ x ∈ T ↔ x ∈ S) (hne : S.Nonempty) :
    affineDim T = affineDim S := by
  have he (x : ι → ℂ) : σ ∘ (σ.symm ∘ x) = x := funext fun _ ↦ σ.apply_symm_apply _
  obtain ⟨x,hx⟩ := hne
  obtain ⟨d,hd⟩ := Fibers.affine_nat (S := S) ⟨_,hx⟩
  obtain ⟨e,hy⟩ := Fibers.affine_nat (S := T) ⟨_,(h x).mpr hx⟩
  have a := ha.spectrum hB hs
  have b := hb.spectrum (hB.image _) ht
  apply le_antisymm
  · rw [hy,a]
    obtain ⟨y,hyt,rfl⟩ := (b e).mp hy.ge
    exact ⟨σ.symm ∘ y,(h _).mp (by rw [he]; exact hyt),
      by rw [← hσ.rankAt_image B (σ.symm ∘ y),he]⟩
  rw [hd,b]
  obtain ⟨y,hys,rfl⟩ := (a d).mp hd.ge
  exact ⟨_,(h _).mpr hys,hσ.rankAt_image B y⟩

end TerminalGeometry.Parameters

end

end PointConjugacy

section QuotientSlice

/-!
# Finite sections of constructible equivalence relations

Only the part of a cut on which each class meets the cut finitely
often is retained. This part is itself constructible and stable.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι κ : Type} {k : Subfield ℂ} {R : Fibers.Relation ι ι}
  {S C : Set (ι → ℂ)} {x y : ι → ℂ}

theorem finite_fiber_iff [Fintype ι] [Fintype κ] {P : Fibers.Relation ι κ}
    (hP : ConstructibleSet (Fibers.graph P)) (hn : (P x).Nonempty) :
    (P x).Finite ↔ affineDim (P x) = natDim 0 := by
  constructor
  · intro hf
    obtain ⟨z,hz⟩ := hn
    exact le_antisymm (affineDim_le_zero_of_finite hf)
      ((affineDim_singleton z).ge.trans (affineDim_mono (Set.singleton_subset_iff.mpr hz)))
  intro hd
  obtain ⟨α,_,c,hc⟩ := Fibers.decomposition _ hP
  have ht (i : α) : ((c i).part x).Finite := by
    apply ((c i).thin x 0).subset
    intro z hz
    have hi := natDim_le_natDim.mp (((c i).le (x := x) ⟨_,hz⟩).trans_eq hd)
    exact ⟨hz,funext fun j ↦ (Nat.not_lt_zero _ (j.isLt.trans_le hi)).elim⟩
  exact (Set.finite_iUnion ht).subset fun z hz ↦ Set.mem_iUnion.mpr (hc x z hz)

/-- A constructible equivalence relation preserved by automorphisms over k. -/
structure Invariant (k : Subfield ℂ) (R : Fibers.Relation ι ι) : Prop where
  graph : ConstructibleSet (Fibers.graph R)
  refl : ∀ x, x ∈ R x
  same : ∀ x y, y ∈ R x → R y = R x
  conjugate : ∀ σ, Fixes k ∅ σ → ∀ x y, y ∈ R x → σ ∘ y ∈ R (σ ∘ x)

def sectionSet (R : Fibers.Relation ι ι) (S C : Set (ι → ℂ)) :=
  {x | x ∈ S ∧ x ∈ C ∧ (R x ∩ C).Finite}

theorem section_finite (h : Invariant k R) (S C : Set (ι → ℂ)) (x : ι → ℂ) :
    (R x ∩ sectionSet R S C).Finite := by
  by_cases hn : (R x ∩ sectionSet R S C).Nonempty
  · obtain ⟨y,hy,_,_,hf⟩ := hn
    rw [h.same x y hy] at hf
    exact hf.subset fun _ he ↦ ⟨he.1,he.2.2.1⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hn]
  exact Set.finite_empty

theorem Invariant.symmetric (h : Invariant k R) (hy : y ∈ R x) : x ∈ R y :=
  (h.same _ _ hy).symm ▸ h.refl x

theorem Invariant.conjugate_iff (h : Invariant k R) {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ) :
    σ ∘ y ∈ R (σ ∘ x) ↔ y ∈ R x := by
  refine ⟨fun hy ↦ ?_,h.conjugate _ hσ x y⟩
  have he (w : ι → ℂ) : σ.symm ∘ σ ∘ w = w := funext fun _ ↦ σ.symm_apply_apply _
  simpa only [he] using h.conjugate _ hσ.symm _ _ hy

theorem Invariant.section_stable (h : Invariant k R) (hs : Stable k ∅ S) (hc : Stable k ∅ C) :
    Stable k ∅ (sectionSet R S C) := by
  rintro σ hσ x ⟨hx,hxc,hf⟩
  refine ⟨hs _ hσ _ hx,hc _ hσ _ hxc,?_⟩
  apply (hf.image (fun y ↦ σ ∘ y)).subset
  rintro y ⟨hy,hyc⟩
  have he : σ ∘ σ.symm ∘ y = y := funext fun _ ↦ σ.apply_symm_apply _
  exact ⟨_,⟨(h.conjugate_iff hσ).mp (by rw [he]; exact hy),hc _ hσ.symm y hyc⟩,he⟩

variable [Fintype ι]

theorem Invariant.fiber (h : Invariant k R) (x : ι → ℂ) : ConstructibleSet (R x) := by
  have he : R x = (fun y ↦ Sum.elim x y) ⁻¹' Fibers.graph R := rfl
  rw [he]
  exact h.graph.preimage (by
    rintro (i|i)
    · exact PolyOn.const _ (x i)
    exact PolyOn.coord id i)

theorem graph_cut {ι κ : Type} [Fintype κ] {R : Fibers.Relation ι κ}
    (h : ConstructibleSet (Fibers.graph R)) {C : Set (κ → ℂ)}
    (hc : ConstructibleSet C) :
    ConstructibleSet (Fibers.graph (fun x ↦ R x ∩ C)) :=
  h.inter (hc.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr)
      (fun i ↦ PolyOn.coord id (Sum.inr i : ι ⊕ κ)))

theorem Invariant.section_def (h : Invariant k R) (hs : ConstructibleSet S)
    (hc : ConstructibleSet C) : ConstructibleSet (sectionSet R S C) := by
  let P : Fibers.Relation ι ι := fun x ↦ R x ∩ C
  have hp : ConstructibleSet (Fibers.graph P) := graph_cut h.graph hc
  have he : sectionSet R S C = S ∩ (C ∩ {x | affineDim (P x) = natDim 0}) := by
    ext x
    exact and_congr_right fun _ ↦ and_congr_right fun hx ↦
      finite_fiber_iff hp ⟨x,h.refl x,hx⟩
  rw [he]
  exact hs.inter (hc.inter ((Fibers.decomposition _ hp).stratum 0))

end TerminalGeometry.Parameters

end

end QuotientSlice

section CoordinatePlanes

/-!
# Coordinate planes over subfields

An entry is free at a position labelled none. Otherwise the label
specifies its value in the subfield. There are only countably many
planes over the prime field.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι κ : Type} {k : Subfield ℂ}

def plane (p : ι → Option k) : Set (ι → ℂ) :=
  {x | ∀ i c, p i = some c → x i = (c : ℂ)}

theorem plane_def [Finite ι] (p : ι → Option k) : ConstructibleSet (plane p) := by
  let U (i : ι) := {x : ι → ℂ | ∀ c, p i = some c → x i = (c : ℂ)}
  have hu (i : ι) : ConstructibleSet (U i) := by
    cases h : p i with
    | none => simpa [U,h] using (constructible_univ (ι := ι))
    | some c =>
      simpa only [U,h,Option.some.injEq,forall_eq',Function.id_def] using
        (constructible_eq (PolyOn.coord (id : (ι → ℂ) → _) i) (PolyOn.const id (c : ℂ)))
  convert constructible_iInter hu using 1
  ext x
  rw [Set.mem_iInter]
  rfl

theorem plane_stable {K : Subfield ℂ} (h : k ≤ K) (p : ι → Option k) :
    Stable K ∅ (plane p) := by
  intro σ hσ x hx i c hc
  exact (congrArg σ (hx i c hc)).trans (hσ.1 _ (h c.property))

theorem plane_relabel (e : ι ≃ κ) (p : ι → Option k) (y : κ → ℂ) :
    y ∈ plane (p ∘ e.symm) ↔ y ∘ e ∈ plane p := by
  constructor
  · exact fun h i c hc ↦ h (e i) c (by simpa using hc)
  intro h j c hc
  simpa using h (e.symm j) c hc

theorem plane_step (p : ι → Option k) (a : Option k) (x : ι ⊕ Unit → ℂ) :
    x ∈ plane (Sum.elim p (fun _ ↦ a)) ↔
      x ∘ Sum.inl ∈ plane p ∧ ∀ c, a = some c → x (.inr ()) = (c : ℂ) := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (.inl i),h (.inr ())⟩
  rintro ⟨h,h'⟩ (i|⟨⟩)
  · exact h i
  exact h'

theorem prime_countable : Countable ↥(⊥ : Subfield ℂ) := by
  have h : ((⊥ : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
    show (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange from bot_le
  exact ((Set.countable_range _).mono h).to_subtype

end TerminalGeometry.Parameters

end

end CoordinatePlanes

section RationalSlice

/-!
# Finite intersections with coordinate slices

Given a nonempty constructible S, no descent assumption on S is needed
to cut it down to finitely many points by equations xᵢ = c with c in k.
The plane is retained explicitly for the uniform finite cover.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ)

private def Cut (ι : Type) : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → S.Nonempty →
    ∃ p : ι → Option k, (S ∩ plane p).Nonempty ∧ (S ∩ plane p).Finite

private theorem cut_transfer {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : Cut k ι) : Cut k κ := by
  intro S hs hn
  let T := (fun x : ι → ℂ ↦ x ∘ e.symm) ⁻¹' S
  have ht : ConstructibleSet T := hs.preimage
    (f := fun x : ι → ℂ ↦ x ∘ e.symm) (fun i ↦ PolyOn.coord id (e.symm i))
  have he (x : κ → ℂ) : (x ∘ e) ∘ e.symm = x := by funext i; simp
  have hn' : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x ∘ e,by change (x ∘ e) ∘ e.symm ∈ S; rwa [he]⟩
  obtain ⟨p,⟨x,hx,hp⟩,hf⟩ := ih T ht hn'
  refine ⟨p ∘ e.symm,⟨x ∘ e.symm,hx,(plane_relabel e p _).mpr ?_⟩,?_⟩
  · rwa [show (x ∘ e.symm) ∘ e = x by funext i; simp]
  apply (hf.image (fun z ↦ z ∘ e.symm)).subset
  rintro y ⟨hy,hyc⟩
  exact ⟨y ∘ e,⟨by change (y ∘ e) ∘ e.symm ∈ S; rwa [he],(plane_relabel e p y).mp hyc⟩,he y⟩

private theorem cut_step {ι : Type} [Fintype ι] (ih : Cut k ι) : Cut k (ι ⊕ Unit) := by
  intro S hs hn
  let P := {x | ∃ y : Unit → ℂ, Sum.elim x y ∈ S}
  have hp (w : ι ⊕ Unit → ℂ) (hw : w ∈ S) : w ∘ Sum.inl ∈ P :=
    ⟨fun _ ↦ w (.inr ()),by change Line.join _ _ ∈ S; rwa [Line.join_proj]⟩
  obtain ⟨w,hw⟩ := hn
  obtain ⟨p,⟨u,⟨v,hv⟩,hu⟩,hf⟩ := ih P hs.project ⟨_,hp _ hw⟩
  by_cases h : ∀ x ∈ P ∩ plane p, (lineFiber S x).Finite
  · refine ⟨Sum.elim p (fun _ ↦ none),⟨Sum.elim u v,hv,(plane_step _ _ _).mpr
      ⟨hu,by simp⟩⟩,?_⟩
    have hfin := hf.biUnion (t := fun x ↦ Line.join x '' lineFiber S x)
      (fun x hx ↦ (h x hx).image _)
    apply hfin.subset
    rintro y ⟨hy,hy'⟩
    exact Set.mem_biUnion (show y ∘ Sum.inl ∈ P ∩ plane p from ⟨hp _ hy,((plane_step _ _ _).mp hy').1⟩)
      ⟨y (.inr ()),by change Line.join _ _ ∈ S; rwa [Line.join_proj],Line.join_proj y⟩
  push_neg at h
  obtain ⟨x,hx,hi⟩ := h
  obtain ⟨z,hz,hk⟩ := large_fiber_base (k := k) (x := x) hs hi
  let c : k := ⟨z,hk⟩
  refine ⟨Sum.elim p (fun _ ↦ some c),⟨Line.join x z,hz,(plane_step _ _ _).mpr
    ⟨hx.2,fun _ he ↦ (congrArg Subtype.val (Option.some.inj he))⟩⟩,?_⟩
  apply (hf.image (fun t ↦ Line.join t z)).subset
  rintro y ⟨hy,hh⟩
  obtain ⟨hy',he⟩ := (plane_step _ _ _).mp hh
  have he' := he c rfl
  refine ⟨y ∘ Sum.inl,⟨hp _ hy,hy'⟩,?_⟩
  change y (.inr ()) = z at he'
  rw [← he']
  exact Line.join_proj y

theorem plane_cut {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) (hn : S.Nonempty) :
    ∃ p : ι → Option k, (S ∩ plane p).Nonempty ∧ (S ∩ plane p).Finite := by
  suffices h : Cut k ι from h S hs hn
  refine Fintype.induction_empty_option (P := fun α _ ↦ Cut k α) ?_ ?_ ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact cut_transfer k e ih
  · intro T _ ht
    obtain ⟨x,hx⟩ := ht
    exact ⟨fun _ ↦ none,⟨x,hx,fun i ↦ isEmptyElim i⟩,Set.toFinite _⟩
  intro α _ ih
  let e : α ⊕ Unit ≃ Option α :=
    ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
  exact cut_transfer k e (cut_step k ih)

theorem finite_cut {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) (hn : S.Nonempty) :
    ∃ C, ConstructibleSet C ∧ Stable k ∅ C ∧ (S ∩ C).Nonempty ∧ (S ∩ C).Finite := by
  obtain ⟨p,hp,hf⟩ := plane_cut k hs hn
  exact ⟨_,plane_def p,plane_stable le_rfl p,hp,hf⟩

end TerminalGeometry.Parameters

end

end RationalSlice

section MinimalSection

/-!
# Representatives of least transcendence degree

If a stable section meets an orbit finitely, every point of the
intersection is algebraic over any parameters defining the orbit.
In particular every such representative has minimum coordinate rank.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {R : Fibers.Relation ι ι}
  {S T C : Set (ι → ℂ)} {x y : ι → ℂ} {B : Set ℂ}

theorem Invariant.over_point (h : Invariant k R) (x : ι → ℂ) :
    Stable k (Set.range x) (R x) := by
  intro σ hσ y hy
  have he : σ ∘ x = x := funext fun i ↦ hσ.2 _ (Set.mem_range_self i)
  have hi := h.conjugate σ (hσ.mono (Set.empty_subset _)) x y hy
  rwa [he] at hi

/-- All entries of x are algebraic over any parameters defining S, if
a cut defined over the base field singles out finitely many points of S. -/
theorem coordinates_algebraic (hs : Stable k B S)
    (ht : Stable k ∅ T) (hf : (S ∩ T).Finite) (hx : x ∈ S ∩ T) :
    Set.range x ⊆ fieldOf k B := by
  rintro _ ⟨i,rfl⟩
  apply algebraic_of_finite (hf.image (fun y ↦ y i))
  intro σ hσ
  exact ⟨σ ∘ x,⟨hs _ hσ x hx.1,ht _ (hσ.mono (Set.empty_subset _)) x hx.2⟩,rfl⟩

/-- A single finite rational cut gives an algebraic witness, even when
the base and the parameter set are uncountable. -/
theorem Stable.algebraic_point [Fintype ι] (h : Stable k B S) (hs : ConstructibleSet S)
    (hn : S.Nonempty) : ∃ x ∈ S, Set.range x ⊆ fieldOf k B := by
  obtain ⟨T,_,ht,⟨x,hx⟩,hf⟩ := finite_cut k hs hn
  exact ⟨x,hx.1,coordinates_algebraic h ht hf hx⟩

/-- A section over the base field meeting every class finitely often.
It may omit entire classes. -/
structure Section (k : Subfield ℂ) (R : Fibers.Relation ι ι)
    (S T : Set (ι → ℂ)) : Prop where
  subset : T ⊆ S
  constructible : ConstructibleSet T
  stable : Stable k ∅ T
  finite : ∀ x, (R x ∩ T).Finite

variable [Fintype ι]

theorem Invariant.through (h : Invariant k R) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) (hx : R x ⊆ S) :
    ∃ T, Section k R S T ∧ (R x ∩ T).Nonempty := by
  obtain ⟨C,hc,hb,⟨y,hy,hyc⟩,hf⟩ := finite_cut k (h.fiber x) ⟨x,h.refl x⟩
  refine ⟨sectionSet R S C,⟨fun _ hz ↦ hz.1,h.section_def hs hc,
    h.section_stable ha hb,section_finite h S C⟩,y,hy,hx hy,hyc,?_⟩
  rwa [h.same _ _ hy]

theorem Section.bound (ht : Section k R S T) (h : Invariant k R)
    {j n : ℕ} (hcl : ∀ y ∈ S, R y ⊆ S)
    (hd : ∀ y ∈ S, affineDim (R y) = natDim j) (hn : natDim n ≤ affineDim T) :
    natDim (j + n) ≤ affineDim S := by
  apply Fibers.parameter_bound (k := 0) h.graph ht.constructible hn
    (fun y hy ↦ hcl y (ht.subset hy)) (fun y hy ↦ hd y (ht.subset hy))
  intro y _
  exact affineDim_le_zero_of_finite ((ht.finite y).subset fun _ hz ↦ ⟨h.symmetric hz.2,hz.1⟩)

theorem Section.minimal (ht : Section k R S T) (h : Invariant k R)
    (hx : x ∈ T) (hy : y ∈ R x) :
    trSize k (Set.range x) ≤ trSize k (Set.range y) :=
  trSize_le_of_subset k (Set.finite_range _)
    (coordinates_algebraic (h.over_point y) ht.stable (ht.finite y)
      ⟨h.symmetric hy,hx⟩)

theorem Invariant.rank_bound (h : Invariant k R) {j : ℕ}
    (hd : affineDim (R x) = natDim j) (hy : y ∈ R x) :
    trSize k (Set.range y) ≤ trSize k (Set.range x) + j := by
  have he := ((h.over_point x).truncated (Set.finite_range x) (h.fiber x)).upper hy
  rw [hd,natDim_le_natDim] at he
  apply (trSize_mono k ((Set.finite_range x).union (Set.finite_range y))
    Set.subset_union_right).trans
  rw [← rankAt_add k (Set.finite_range x) y]
  exact Nat.add_le_add_left he _

variable {j : ℕ}

theorem Section.point_bound (ht : Section k R S T) (h : Invariant k R)
    (hcl : ∀ y ∈ S, R y ⊆ S) (hd : ∀ y ∈ S, affineDim (R y) = natDim j)
    (hx : x ∈ T) : natDim (j + trSize k (Set.range x)) ≤ affineDim S :=
  ht.bound h hcl hd (ht.stable.point_bound ht.constructible hx)

/-- A section attaining any prescribed admissible rank, without
selecting normal forms or assuming that there is a geometric quotient. -/
theorem Invariant.quotient_spectrum [Countable k] (h : Invariant k R) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) (hcl : ∀ y ∈ S, R y ⊆ S)
    (hd : ∀ y ∈ S, affineDim (R y) = natDim j) (r : ℕ) :
    natDim (j + r) ≤ affineDim S ↔
      ∃ T, Section k R S T ∧ ∃ x ∈ T, trSize k (Set.range x) = r := by
  constructor
  · intro hr
    obtain ⟨x,hx,he⟩ := (ha.dimension hs _).mp hr
    obtain ⟨T,ht,y,hy,hyt⟩ := h.through hs ha (hcl x hx)
    have hle := h.rank_bound (hd _ (ht.subset hyt)) (h.symmetric hy)
    rw [he] at hle
    have hy' := ht.stable.point_bound ht.constructible hyt
    exact ⟨T,ht,(ht.stable.dimension ht.constructible r).mp
      ((natDim_le_natDim.mpr (by omega)).trans hy')⟩
  rintro ⟨T,ht,x,hx,rfl⟩
  exact ht.point_bound h hcl hd hx

theorem Invariant.least_rank (h : Invariant k R) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) (hcl : ∀ y ∈ S, R y ⊆ S)
    (hd : ∀ y ∈ S, affineDim (R y) = natDim j) (hx : x ∈ S) :
    ∃ y ∈ R x, natDim (j + trSize k (Set.range y)) ≤ affineDim S ∧
      ∀ z ∈ R x, trSize k (Set.range y) ≤ trSize k (Set.range z) := by
  obtain ⟨T,ht,y,hy,hyt⟩ := h.through hs ha (hcl x hx)
  refine ⟨_,hy,ht.point_bound h hcl hd hyt,fun z hz ↦ ht.minimal h hyt ?_⟩
  rwa [h.same _ _ hy]

end TerminalGeometry.Parameters

end

end MinimalSection

section InvariantLaw

/-!
# The orbit relation and the orbit dimension strata over a base field
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ) {d : ℕ} {H : HF}

/-- Coordinates of radical laws of a prescribed orbit dimension. -/
abbrev locus (H : HF) (j : ℕ) := lawCoordinates '' Xstratum H j

abbrev rel (d : ℕ) := FamilyComparison.orbit d

theorem law_invariant (d : ℕ) : Invariant k (rel d) where
  graph := FamilyComparison.orbit_def _
  refl x := ⟨_,lawOrbit_refl _,lawCoordinates_lawOfCoordinates x⟩
  same := FamilyComparison.orbit_eq
  conjugate σ _ x y hy := by
    obtain ⟨γ,hγ,rfl⟩ := hy
    refine ⟨conjugate σ γ,?_,coord_conjugate _ _⟩
    simpa only [conjugate,lawCoordinates_lawOfCoordinates] using conjugate_orbit σ hγ

theorem fixes_prime (σ : ℂ ≃+* ℂ) : Fixes ⊥ ∅ σ := by
  refine ⟨fun u hu ↦ ?_,fun _ h ↦ h.elim⟩
  obtain ⟨t,rfl⟩ := (show (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange from bot_le) hu
  simp

theorem orbit_dim_fixed (σ : ℂ ≃+* ℂ) (x : LawIndex d → ℂ) :
    affineDim (rel d (σ ∘ x)) = affineDim (rel d x) := by
  letI := prime_countable
  have hσ := fixes_prime σ
  have h := law_invariant ⊥ d
  have he := h.over_point (σ ∘ x)
  rw [Set.range_comp] at he
  exact dim_conjugate (Set.finite_range x) hσ (h.fiber _) (h.fiber _)
    (h.over_point x) he (fun _ ↦ h.conjugate_iff hσ) ⟨x,h.refl x⟩

theorem locus_stable (H : HF) (j : ℕ) : Stable k ∅ (locus H j) := by
  rintro σ _ _ ⟨β,⟨hb,hd⟩,rfl⟩
  refine ⟨conjugate σ β,⟨conjugate_locus σ hb,?_⟩,coord_conjugate _ _⟩
  have he := orbit_dim_fixed σ (lawCoordinates β)
  rw [← coord_conjugate,rel,FamilyComparison.orbit_coord,FamilyComparison.orbit_coord] at he
  exact he.trans hd

theorem locus_spectrum [Countable k] (H : HF) (j r : ℕ) :
    natDim (j+r) ≤ lawDim (Xstratum H j) ↔
      ∃ T, Section k (rel (radicalDim H)) (locus H j) T ∧
        ∃ x ∈ T, trSize k (Set.range x) = r :=
  (law_invariant k _).quotient_spectrum (FamilyComparison.stratum_def H j) (locus_stable k H j)
    (FamilyComparison.stratum_invariant H j) (FamilyComparison.stratum_dim H j) r

end TerminalGeometry.Parameters

end

end InvariantLaw
