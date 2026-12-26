import HilbertModality.ExtraOrbit
import HilbertModality.FiberCells
import HilbertModality.FiniteTransport
import HilbertModality.Terminal.Codes
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Combinatorics.Nullstellensatz

section CorrespondenceDimension

/-!
# Dimension estimates for constructible relations between classes

The relation may compare different Hilbert functions. We recover a
countable field of definition from its graph on coefficient tuples.
No choice of a morphism on representatives is required.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Moduli

variable {H G : HF} {S : Set (Classes H)} {R : Classes H → Classes G → Prop}

theorem Constructible.countable_base (hs : Constructible S) :
    ∃ k : Subfield ℂ, Countable k ∧ FixedFamily k ∅ S := by
  obtain ⟨k,hk,h⟩ := Parameters.countable_base (code_constructible_iff.mpr hs)
  refine ⟨k,hk,fun σ hσ a ha ↦ ?_⟩
  obtain ⟨b,hb,he⟩ := h σ hσ _ ⟨a,ha,rfl⟩
  exact code_injective (he.trans (code_twist σ a).symm) ▸ hb

theorem Constructible.maximum_count (hs : Constructible S) (hn : S.Nonempty) :
    ∃ (k : Subfield ℂ) (r : ℕ), Countable k ∧ FixedFamily k ∅ S ∧
      affineDim (code '' S) = natDim r ∧ IsGreatest (count k '' S) r := by
  obtain ⟨k,hk,h⟩ := hs.countable_base
  obtain ⟨r,hr⟩ := Fibers.affine_nat (hn.image code)
  refine ⟨k,r,hk,h,hr,(h.code_dimension hs r).mp hr.ge,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact natDim_le_natDim.mp (((h.code_dimension hs _).mpr ⟨a,ha,rfl⟩).trans_eq hr)

theorem ConstructibleRel.countable_base (hr : ConstructibleRel R) :
    ∃ k : Subfield ℂ, Countable k ∧ InvariantRelation k R := by
  obtain ⟨k,hk,h⟩ := Parameters.countable_base (code_relation_iff.mpr hr)
  refine ⟨k,hk,fun σ hσ a b hab ↦ ?_⟩
  have he := h σ hσ (Sum.elim (code a) (code b)) ((pairCodes_iff R a b).mpr hab)
  rw [← pairCodes_iff R,code_twist,code_twist]
  exact he

theorem ConstructibleRel.modality (hr : ConstructibleRel R) (hs : ∀ a, ∃ b, R a b)
    (hf : ∀ b, {a | R a b}.Finite) {r : ℕ} (h : ModalityAtLeast H r) :
    ModalityAtLeast G r := by
  obtain ⟨k,hk,he⟩ := hr.countable_base
  exact he.modality hs hf h

theorem ConstructibleRel.modality_of_fibre_bound (hr : ConstructibleRel R)
    (hs : ∀ a, ∃ b, R a b) {d r : ℕ}
    (hf : ∀ b, ¬ natDim (d+1) ≤ affineDim (code '' {a | R a b}))
    (h : ModalityAtLeast H (r+d)) : ModalityAtLeast G r := by
  obtain ⟨k,hk,he⟩ := hr.countable_base
  obtain ⟨a,ha⟩ := (Parameters.modality_iff k H _).mp h
  obtain ⟨b,hb⟩ := hs a
  have hd := ((he.fixed_fibre b).code_dimension (hr.flip.section_right b) _).mpr ⟨a,hb,rfl⟩
  have hm : count (classField k b) a ≤ d := by
    by_contra! hn
    exact hf b ((natDim_le_natDim.mpr hn).trans hd)
  apply modalityAtLeast_mono _ (modality_count k b)
  have := count_le_joint k b a
  omega


theorem modality_of_graph (f : Classes H ≃ Classes G)
    (hg : ConstructibleRel (fun a b ↦ f a = b)) (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast G r :=
  ⟨hg.modality (fun _ ↦ ⟨_,rfl⟩) (fun b ↦ (Set.finite_singleton b).preimage f.injective.injOn),
    hg.flip.modality (fun b ↦ ⟨_,f.apply_symm_apply b⟩)
      (fun a ↦ (Set.finite_singleton (f a)).subset fun _ h ↦ Eq.symm h)⟩

end TerminalGeometry.Moduli

end

end CorrespondenceDimension

section StratumIdentity

/-!
# Removing the orbit dimension on a constructible family

On a constructible family of classes of one orbit dimension the
dimension of its invariant codes is the excess in the law dimension.
This comparison is geometric and includes the empty family.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Moduli

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

theorem Constructible.remove_orbit (hc : Constructible S) (hj : S ⊆ stratum H j) (m : ℕ) :
    natDim m ≤ affineDim (code '' S) ↔ natDim (j + m) ≤ lawDim (laws S) := by
  obtain ⟨K,hK,h⟩ := hc.countable_base
  constructor
  · intro ht
    obtain ⟨a,ha,hm⟩ := (h.code_dimension hc m).mp ht
    have hd := h.table_bound hc ha
    rwa [tableMax,hm,show orbitDimension a = j from hj ha,Nat.add_comm] at hd
  intro ht
  obtain ⟨a,ha,hd⟩ := (h.dim_iff hc _).mp ht
  rw [tableMax,show orbitDimension a = j from hj ha,Nat.add_comm (count K a)] at hd
  exact (natDim_le_natDim.mpr (Nat.le_of_add_le_add_left hd)).trans
    ((h.code_dimension hc _).mpr ⟨a,ha,rfl⟩)

theorem constructible_code_test {T : Set (Coordinates H)} (ht : ConstructibleSet T) :
    Constructible (code ⁻¹' T) := by
  rw [← code_constructible_iff,Set.image_preimage_eq_inter_range]
  exact ht.inter (code_range H)

end TerminalGeometry.Moduli

end

end StratumIdentity

section ProjectionDirection

/-!
# An integral direction with nonvanishing leading coefficient

For a nonzero complex polynomial in finitely many variables, choose
a positive integer vector away from the top homogeneous part's zero
locus. Every parallel translate sees the same nonzero leading term.
-/

noncomputable section
open MvPolynomial
namespace TerminalGeometry.Projection

variable {ι : Type} {p : MvPolynomial ι ℂ}

theorem positive_grid [Finite ι] (hp : p ≠ 0) :
    ∃ v : ι → ℕ, (∀ i, 0 < v i) ∧ eval (fun i ↦ (v i : ℂ)) p ≠ 0 := by
  classical
  let S (i : ι) := (Finset.range (degreeOf i p + 1)).image (fun n : ℕ ↦ ((n+1 : ℕ) : ℂ))
  have hi : Function.Injective (fun n : ℕ ↦ ((n+1 : ℕ) : ℂ)) :=
    fun _ _ he ↦ Nat.succ.inj (Nat.cast_injective (R := ℂ) he)
  by_contra! hn
  apply hp
  apply eq_zero_of_eval_zero_at_prod_finset p S
  · intro i
    unfold S
    rw [Finset.card_image_of_injective _ hi,Finset.card_range]
    omega
  intro x hx
  choose a _ ha using fun i ↦ Finset.mem_image.mp (hx i)
  rw [← show (fun i ↦ ((a i+1 : ℕ) : ℂ)) = x from funext ha]
  exact hn _ (fun i ↦ Nat.succ_pos (a i))

theorem top_part_ne_zero (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun v ↦ v.degree)
  change p.totalDegree = d.degree at he
  intro h
  have h0 := congrArg (coeff d) h
  rw [coeff_homogeneousComponent,if_pos he.symm,coeff_zero] at h0
  exact mem_support_iff.mp hd h0

def onLine (v x : ι → ℂ) : MvPolynomial ι ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (v i) * Polynomial.X + Polynomial.C (x i))

theorem onLine_eval (v x : ι → ℂ) (t : ℂ) (p : MvPolynomial ι ℂ) :
    Polynomial.eval t (onLine v x p) = eval (fun i ↦ v i * t + x i) p := by
  rw [p.as_sum,map_sum,Polynomial.eval_finset_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [onLine,eval₂Hom_monomial,eval_monomial,Finsupp.prod,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X]


theorem onLine_coeff (p : MvPolynomial ι ℂ) {v : ι → ℂ}
    (hv : ∀ i, v i ≠ 0) (x : ι → ℂ) :
    (onLine v x p).coeff p.totalDegree = eval v (homogeneousComponent p.totalDegree p) := by
  classical
  let L (i : ι) := Polynomial.C (v i) * Polynomial.X + Polynomial.C (x i)
  have hc (i) : (L i).leadingCoeff = v i := Polynomial.leadingCoeff_linear (hv i)
  have hn (i) : L i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp ((hc i).symm ▸ hv i)
  have hdeg (i) : (L i).natDegree = 1 := Polynomial.natDegree_linear (hv i)
  have he (d : ι →₀ ℕ) : (∏ i ∈ d.support, L i ^ d i).natDegree = d.degree := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ ↦ pow_ne_zero _ (hn i))]
    simp only [Polynomial.natDegree_pow,hdeg,mul_one]
    rfl
  rw [homogeneousComponent_apply,map_sum,Finset.sum_filter]
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  rw [onLine,eval₂Hom_monomial,Polynomial.coeff_C_mul,Finsupp.prod]
  change coeff d p * (∏ i ∈ d.support, L i ^ d i).coeff _ = _
  split
  · rename_i h
    rw [← h,← he d,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_prod,eval_monomial]
    simp only [Polynomial.leadingCoeff_pow,hc,Finsupp.prod]
  rename_i h
  have hlt : d.degree < p.totalDegree := lt_of_le_of_ne (le_totalDegree hd) h
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((he d).trans_lt hlt),mul_zero]


/-- Every translate of the chosen line meets the hypersurface in a finite set. -/
theorem finite_direction [Finite ι] (hp : p ≠ 0) :
    ∃ v : ι → ℚ, (∀ i, v i ≠ 0) ∧
      ∀ x : ι → ℂ, {t : ℂ | eval (fun i ↦ (v i : ℂ) * t + x i) p = 0}.Finite := by
  obtain ⟨v,hv,hn⟩ := positive_grid (top_part_ne_zero hp)
  refine ⟨fun i ↦ v i,fun i ↦ Nat.cast_ne_zero.mpr (hv i).ne',?_⟩
  intro x
  have hv' (i) : (v i : ℂ) ≠ 0 := by exact_mod_cast (hv i).ne'
  have hne : onLine (fun i ↦ (v i : ℂ)) x p ≠ 0 := by
    intro h
    apply hn
    rw [← onLine_coeff p hv' x,h,Polynomial.coeff_zero]
  refine (Polynomial.finite_setOf_isRoot hne).subset ?_
  intro t ht
  change Polynomial.eval t (onLine (fun i ↦ (v i : ℂ)) x p) = 0
  rw [onLine_eval]
  simpa only [Rat.cast_natCast] using ht

end TerminalGeometry.Projection

end

end ProjectionDirection

section RationalRows

/-!
# Rational linear maps on complex tuples

We use rows of rational numbers so the same projection can later
be used over every subfield of the complex numbers.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Projection

variable {A B C : Type*} {S : Set A} {f : A → B} {g : B → C}

/-- A finite fibre condition restricted to a set. -/
def FiniteFibres (f : A → B) (S : Set A) := ∀ b, {a ∈ S | f a = b}.Finite

theorem FiniteFibres.comp (hg : FiniteFibres g (f '' S)) (hf : FiniteFibres f S) :
    FiniteFibres (g ∘ f) S := by
  intro c
  refine ((hg c).biUnion (t := fun b ↦ {a ∈ S | f a = b}) (fun b _ ↦ hf b)).subset ?_
  rintro a ⟨ha,he⟩
  exact Set.mem_biUnion ⟨⟨a,ha,rfl⟩,he⟩ ⟨ha,rfl⟩

theorem finiteFibres_injective (hi : Function.Injective f) (S : Set A) :
    FiniteFibres f S :=
  fun _ ↦ Set.Subsingleton.finite fun _ hx _ hy ↦ hi (hx.2.trans hy.2.symm)

variable {ι κ τ : Type} [Fintype ι]

/-- Apply a matrix with rational entries. -/
def values (P : κ → ι → ℚ) (x : ι → ℂ) (i : κ) : ℂ := ∑ j, (P i j : ℂ) * x j

theorem values_poly (P : κ → ι → ℚ) (i : κ) :
    PolyOn id (fun x ↦ values P x i) :=
  PolyOn.sum (fun j ↦ (PolyOn.const id (P i j : ℂ)).mul (PolyOn.coord id j))

theorem values_image [Fintype κ] (P : κ → ι → ℚ) {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) : ConstructibleSet (values P '' S) :=
  hs.image (values_poly P)

theorem dim_values [Fintype κ] (P : κ → ι → ℚ) (S : Set (ι → ℂ)) :
    affineDim (values P '' S) ≤ affineDim S :=
  affineDim_polynomial_image S (values_poly P)

theorem values_comp [Fintype κ] (Q : τ → κ → ℚ) (P : κ → ι → ℚ) :
    values (fun i j ↦ ∑ l, Q i l * P l j) = values Q ∘ values P := by
  funext x i
  simp only [values,Function.comp_apply,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem values_sub (P : κ → ι → ℚ) (x y : ι → ℂ) :
    values P (x-y) = values P x - values P y := by
  funext i
  simp only [Pi.sub_apply,values,mul_sub,Finset.sum_sub_distrib]

theorem values_smul (P : κ → ι → ℚ) (t : ℂ) (x : ι → ℂ) :
    values P (t • x) = t • values P x := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,values,Finset.mul_sum,mul_left_comm t]

open scoped Classical in
def pad (e : ι ↪ κ) (i : κ) (j : ι) : ℚ := if e j = i then 1 else 0

theorem values_pad (e : ι ↪ κ) (x : ι → ℂ) (j : ι) : values (pad e) x (e j) = x j := by
  classical
  simp [values,pad,e.injective.eq_iff,apply_ite,ite_mul]

theorem values_pad_injective (e : ι ↪ κ) :
    Function.Injective (values (pad e)) :=
  fun x y h ↦ funext fun i ↦ (values_pad e x i).symm.trans
    ((congrFun h (e i)).trans (values_pad e y i))


open scoped Classical in
/-- The projection forgetting one coordinate along the direction v. -/
def along (v : Option ι → ℚ) (i : ι) : Option ι → ℚ
  | none => -(v (some i) / v none)
  | some j => if j = i then 1 else 0

theorem values_along (v : Option ι → ℚ) (x : Option ι → ℂ) (i : ι) :
    values (along v) x i =
      x (some i) - (v (some i) : ℂ) / (v none : ℂ) * x none := by
  classical
  simp [values,Fintype.sum_option,along,apply_ite,ite_mul,sub_eq_add_neg,add_comm]

theorem finite_along {S : Set (Option ι → ℂ)} {v : Option ι → ℚ} (hv : v none ≠ 0)
    (h : ∀ x : Option ι → ℂ, {t : ℂ | (fun i ↦ (v i : ℂ) * t + x i) ∈ S}.Finite) :
    FiniteFibres (values (along v)) S := by
  intro y
  let z := fun i ↦ Option.elim i (0 : ℂ) y
  let f (t : ℂ) := fun i ↦ (v i : ℂ) * t + z i
  refine ((h z).image f).subset ?_
  rintro x ⟨hx,he⟩
  have hv' : (v none : ℂ) ≠ 0 := by exact_mod_cast hv
  have he' : f (x none / v none) = x := by
    funext i
    cases i with
    | none =>
      change (v none : ℂ) * (x none / v none) + 0 = _
      field_simp
    | some i =>
      change (v (some i) : ℂ) * (x none / v none) + y i = _
      rw [← he,values_along]
      ring
  exact ⟨_,show f _ ∈ S by rwa [he'],he'⟩

end TerminalGeometry.Projection

end

end RationalRows

section FiniteProjection

/-!
# A rational linear projection with finite fibres

For a constructible set of dimension at most m, rational rows suffice
to obtain a map to m-space with all fibres finite. The hypothesis uses
a dimension threshold so that the empty set is included as well.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Projection

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : Set (ι → ℂ)} {m : ℕ}

/-- A proper dimension bound gives a nonzero vanishing polynomial. -/
theorem nonzero_equation (h : ¬natDim (Fintype.card ι) ≤ affineDim S) :
    ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ p ∈ vanishingIdeal S := by
  by_contra! hn
  have he : vanishingIdeal S = vanishingIdeal (Set.univ : Set (ι → ℂ)) := by
    ext p
    constructor
    · intro hp
      by_cases hne : p = 0
      · rw [hne]
        exact Ideal.zero_mem _
      exact (hn p hne hp).elim
    exact fun hp ↦ mem_vanishingIdeal_iff.mpr (fun x _ ↦ mem_vanishingIdeal_iff.mp hp x trivial)
  have hd : affineDim S = affineDim (Set.univ : Set (ι → ℂ)) := by
    rw [affineDim,he,affineDim]
  exact h (hd.trans Extra.univ_dim).ge

theorem one_projection {T : Set (Option ι → ℂ)}
    (hd : ¬natDim (Fintype.card ι + 1) ≤ affineDim T) :
    ∃ P : ι → Option ι → ℚ, FiniteFibres (values P) T := by
  obtain ⟨p,hp,he⟩ := nonzero_equation (S := T) (by rwa [Fintype.card_option])
  obtain ⟨v,hv,h⟩ := finite_direction hp
  refine ⟨along v,finite_along (hv none) (fun x ↦ (h x).subset ?_)⟩
  intro t ht
  exact mem_vanishingIdeal_iff.mp he _ ht

private def CanProject (m : ℕ) (ι : Type) [Fintype ι] : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → (¬natDim (m+1) ≤ affineDim S) →
    ∃ P : Fin m → ι → ℚ, FiniteFibres (values P) S

private theorem pad_enough (hm : Fintype.card ι ≤ m) : CanProject m ι := by
  intro S _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨pad e,finiteFibres_injective (values_pad_injective e) S⟩

private theorem project_after (h : CanProject m κ) (hs : ConstructibleSet S)
    (hd : ¬natDim (m+1) ≤ affineDim S)
    (P : κ → ι → ℚ) (hf : FiniteFibres (values P) S) :
    ∃ Q : Fin m → ι → ℚ, FiniteFibres (values Q) S := by
  obtain ⟨Q,hQ⟩ := h _ (values_image P hs) fun he ↦ hd (he.trans (dim_values P S))
  exact ⟨_,(values_comp Q P).symm ▸ hQ.comp hf⟩

private theorem induction (m : ℕ) (ι : Type) [Fintype ι] : CanProject m ι := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ CanProject m α)
    ?_ (pad_enough (by simp)) ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    intro S hs hd
    exact project_after ih hs hd (pad e.symm.toEmbedding)
      (finiteFibres_injective (values_pad_injective _) _)
  intro α _ ih
  by_cases hm : Fintype.card (Option α) ≤ m
  · exact pad_enough hm
  rw [Fintype.card_option] at hm
  intro S hs hd
  obtain ⟨P,hP⟩ := one_projection (T := S) (fun he ↦ hd
    ((natDim_le_natDim.mpr (show m+1 ≤ Fintype.card α + 1 by omega)).trans he))
  exact project_after ih hs hd P hP

theorem finite_projection (hs : ConstructibleSet S) (hd : ¬natDim (m+1) ≤ affineDim S) :
    ∃ P : Fin m → ι → ℚ, FiniteFibres (values P) S :=
  induction m ι S hs hd

end TerminalGeometry.Projection

end

end FiniteProjection

section ProjectionDimension

/-!
# The optimal number of coordinates with finite fibres

For a constructible map with finite fibres on a constructible set
the image has the same dimension. The fibre cardinalities have a
common finite bound.
-/

noncomputable section
open HilbertModality HilbertModality.Fibers
namespace TerminalGeometry.Projection

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : Set (ι → ℂ)}
  {f : (ι → ℂ) → κ → ℂ} {m : ℕ}

theorem values_graph (P : κ → ι → ℚ) : ConstructibleMap (values P) :=
  Uniform.pull (Uniform.diagonal κ) (fun z : ι ⊕ κ → ℂ ↦ values P (z ∘ Sum.inl))
    (fun z ↦ z ∘ Sum.inr)
    (fun i ↦ PolyOn.sum (fun j ↦
      (PolyOn.const id (P i j : ℂ)).mul (PolyOn.coord id (Sum.inl j : ι ⊕ κ))))
    (fun i ↦ PolyOn.coord id (Sum.inr i : ι ⊕ κ))

omit [Fintype ι] [Fintype κ] in
private theorem reverse_eq (f : (ι → ℂ) → κ → ℂ) (S : Set (ι → ℂ)) (y : κ → ℂ) :
    reverse (fun x ↦ {f x}) S y = {x ∈ S | f x = y} := by
  ext x
  exact and_congr_right fun _ ↦ eq_comm

theorem FiniteFibres.uniform (h : FiniteFibres f S) (hf : ConstructibleMap f)
    (hs : ConstructibleSet S) :
    ∃ N : ℕ, ∀ y, {x ∈ S | f x = y}.ncard ≤ N := by
  have hr := reverse_def hf hs
  obtain ⟨N,hN⟩ := Uniform.finite_bound hr (fun y ↦ by rw [reverse_eq]; exact h y)
  exact ⟨N,fun y ↦ by rw [← reverse_eq]; exact hN y⟩

theorem FiniteFibres.dim (h : FiniteFibres f S) (hf : ConstructibleMap f)
    (hs : ConstructibleSet S) :
    affineDim (f '' S) = affineDim S := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp only [Set.image_empty,affineDim_empty]
  have h₁ := (decomposition _ hf).dimension hn (n := 0) (fun x _ ↦ affineDim_singleton (f x))
  have h₂ : ∀ y ∈ f '' S, affineDim (reverse (fun x ↦ {f x}) S y) = natDim 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [reverse_eq]
    refine le_antisymm (affineDim_le_zero_of_finite (h _)) ?_
    rw [← affineDim_singleton x]
    exact affineDim_mono (Set.singleton_subset_iff.mpr ⟨hx,rfl⟩)
  have h₃ := (decomposition _ (reverse_def hf hs)).dimension (hn.image f) h₂
  have he : ∀ x ∈ S, ({f x} : Set (κ → ℂ)) ⊆ f '' S :=
    fun x hx ↦ Set.singleton_subset_iff.mpr ⟨x,hx,rfl⟩
  have h₄ := h₃.symm.trans ((reverse_dim he).symm.trans h₁)
  change affineDim (f '' S) + 0 = affineDim S + 0 at h₄
  simpa using h₄

theorem FiniteFibres.dim_le (h : FiniteFibres f S) (hf : ConstructibleMap f)
    (hs : ConstructibleSet S) : affineDim S ≤ natDim (Fintype.card κ) := by
  rw [← h.dim hf hs,← Extra.univ_dim]
  exact affineDim_mono (Set.subset_univ _)

theorem finite_projection_iff (hs : ConstructibleSet S) (m : ℕ) :
    affineDim S ≤ natDim m ↔ ∃ P : Fin m → ι → ℚ, FiniteFibres (values P) S := by
  constructor
  · intro hd
    exact finite_projection hs fun h ↦ Nat.not_succ_le_self m (natDim_le_natDim.mp (h.trans hd))
  rintro ⟨P,hP⟩
  simpa only [Fintype.card_fin] using hP.dim_le (values_graph P) hs

theorem bounded_projection_iff (hs : ConstructibleSet S) (m : ℕ) :
    affineDim S ≤ natDim m ↔ ∃ (P : Fin m → ι → ℚ) (N : ℕ), ∀ y,
      {x ∈ S | values P x = y}.Finite ∧ {x ∈ S | values P x = y}.ncard ≤ N := by
  rw [finite_projection_iff hs]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨N,hN⟩ := hP.uniform (values_graph P) hs
    exact ⟨P,N,fun y ↦ ⟨hP y,hN y⟩⟩
  rintro ⟨P,_,hP⟩
  exact ⟨P,fun y ↦ (hP y).1⟩

end TerminalGeometry.Projection

end

end ProjectionDimension

section SparseEquation

/-!
# Descending a separating polynomial

Among the polynomials separating a point from the Zariski closure
choose one of minimal support. No nonzero equation can have strictly
smaller support contained in it. Normalizing one term therefore
makes the equation invariant under all automorphisms over the base.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {S : Set (ι → ℂ)} {x : ι → ℂ}

private theorem smaller_support {p q : MvPolynomial ι ℂ} {i : ι →₀ ℕ}
    (h : q.support ⊆ p.support) (hi : i ∈ p.support) (hq : q.coeff i = 0) :
    q.support.card < p.support.card :=
  Finset.card_lt_card ⟨h,fun he ↦ mem_support_iff.mp (he hi) hq⟩

private theorem cancel_support {p q : MvPolynomial ι ℂ}
    (h : q.support ⊆ p.support) (c : ℂ) : (p - C c * q).support ⊆ p.support := by
  intro i hi
  by_contra hn
  have hn' : i ∉ q.support := fun he ↦ hn (h he)
  rw [mem_support_iff,not_not] at hn hn'
  apply mem_support_iff.mp hi
  rw [coeff_sub,coeff_C_mul,hn,hn',mul_zero,sub_zero]

private theorem minimal_equation (hx : x ∉ zeroLocus (vanishingIdeal S)) :
    ∃ p ∈ vanishingIdeal S, eval x p ≠ 0 ∧
      ∀ q ∈ vanishingIdeal S, q.support ⊆ p.support →
        q.support.card < p.support.card → q = 0 := by
  classical
  rw [mem_zeroLocus_iff] at hx
  push_neg at hx
  let P (n : ℕ) := ∃ p ∈ vanishingIdeal S, eval x p ≠ 0 ∧ p.support.card = n
  have hn : ∃ n, P n := by
    obtain ⟨p,hp,he⟩ := hx
    exact ⟨_,p,hp,he,rfl⟩
  obtain ⟨p,hp,he,hm⟩ := Nat.find_spec hn
  have bound (r : MvPolynomial ι ℂ) (hr : r ∈ vanishingIdeal S) (ht : eval x r ≠ 0) :
      p.support.card ≤ r.support.card := hm.trans_le (Nat.find_min' hn ⟨r,hr,ht,rfl⟩)
  refine ⟨p,hp,he,?_⟩
  intro q hq hs hl
  have hzero : eval x q = 0 := by_contra fun ht ↦ hl.not_ge (bound q hq ht)
  by_contra hne
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
  let c := p.coeff i / q.coeff i
  have hv : eval x (p - C c * q) ≠ 0 := by
    rw [map_sub,map_mul,hzero,mul_zero,sub_zero]
    exact he
  refine (bound _ ((vanishingIdeal S).sub_mem hp
    ((vanishingIdeal S).mul_mem_left (C c) hq)) hv).not_gt
    (smaller_support (cancel_support hs c) (hs hi) ?_)
  rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ (mem_support_iff.mp hi),sub_self]


theorem Stable.map_equation (h : Stable k ∅ S) {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ)
    {p : MvPolynomial ι ℂ} (hp : p ∈ vanishingIdeal S) :
    map σ.toRingHom p ∈ vanishingIdeal S := by
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  have he := mem_vanishingIdeal_iff.mp hp _ (h σ.symm hσ.symm y hy)
  have eq : σ.toRingHom ∘ (σ.symm ∘ y) = y := funext fun _ ↦ σ.apply_symm_apply _
  rw [eval_map,← eq,← eval₂_comp,he,map_zero]

theorem Stable.separating_equation (h : Stable k ∅ S) (hx : x ∉ zeroLocus (vanishingIdeal S)) :
    ∃ p : MvPolynomial ι k, map k.subtype p ∈ vanishingIdeal S ∧
      eval x (map k.subtype p) ≠ 0 := by
  classical
  obtain ⟨p,hp,he,hm⟩ := minimal_equation hx
  have hn : p ≠ 0 := by rintro rfl; exact he (map_zero _)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hn)
  let q := C (p.coeff i)⁻¹ * p
  have hq : q ∈ vanishingIdeal S := (vanishingIdeal S).mul_mem_left _ hp
  have hqe : eval x q ≠ 0 := by
    rw [show q = _ from rfl,map_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero (mem_support_iff.mp hi)) he
  have hqi : q.coeff i = 1 := by
    dsimp only [q]
    rw [coeff_C_mul,inv_mul_cancel₀ (mem_support_iff.mp hi)]
  have hs : q.support ⊆ p.support := by
    intro j hj
    rw [mem_support_iff] at hj ⊢
    exact fun ht ↦ hj (by rw [show q = _ from rfl,coeff_C_mul,ht,mul_zero])
  have fixed (σ : ℂ ≃+* ℂ) (hσ : Fixes k ∅ σ) : q = map σ.toRingHom q := by
    have hd := (vanishingIdeal S).sub_mem hq (h.map_equation hσ hq)
    have hu := (support_sub ι q (map σ.toRingHom q)).trans
      (Finset.union_subset hs ((support_map_subset _ _).trans hs))
    apply sub_eq_zero.mp
    apply hm _ hd hu
    apply smaller_support hu hi
    rw [coeff_sub,coeff_map,hqi,map_one,sub_self]
  have hr : q ∈ Set.range (map k.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_coeffs_iff.mp hz
    refine ⟨⟨q.coeff j,fixed_iff_mem.mp fun σ hσ ↦ ?_⟩,rfl⟩
    exact (coeff_map σ.toRingHom q j).symm.trans (congrArg (coeff j) (fixed σ hσ).symm)
  obtain ⟨r,hr⟩ := hr
  exact ⟨r,hr.symm ▸ hq,by rwa [hr]⟩

end TerminalGeometry.Parameters

end

end SparseEquation

section DefinedOver

/-!
# Boolean combinations of equations over a subfield

The closure of a stable set has finitely many defining equations
over the base. This statement requires no constructibility hypothesis.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {S T : Set (ι → ℂ)}

/-- A finite Boolean formula using polynomials with coefficients in k. -/
inductive DefinedOver (k : Subfield ℂ) : Set (ι → ℂ) → Prop
  | eqn (p : MvPolynomial ι k) : DefinedOver k {x | aeval x p = 0}
  | univ : DefinedOver k Set.univ
  | inter {U V} : DefinedOver k U → DefinedOver k V → DefinedOver k (U ∩ V)
  | union {U V} : DefinedOver k U → DefinedOver k V → DefinedOver k (U ∪ V)
  | compl {U} : DefinedOver k U → DefinedOver k Uᶜ

theorem DefinedOver.diff (h : DefinedOver k S) (g : DefinedOver k T) :
    DefinedOver k (S \ T) := h.inter g.compl

theorem eval_over (p : MvPolynomial ι k) (x : ι → ℂ) :
    eval x (map k.subtype p) = aeval x p := by
  rw [eval_map,aeval_def]
  rfl

theorem eval_over_twist {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ)
    (p : MvPolynomial ι k) (x : ι → ℂ) : aeval (σ ∘ x) p = σ (aeval x p) := by
  have he : σ.toRingHom.comp k.subtype = k.subtype :=
    RingHom.ext fun z ↦ hσ.1 _ z.property
  rw [← eval_over,← eval_over]
  change _ = σ.toRingHom _
  rw [eval₂_comp,← eval_map,map_map,he]
  rfl

theorem DefinedOver.stable (h : DefinedOver k S) : Stable k ∅ S := by
  induction h with
  | eqn p =>
    intro σ hσ x hx
    exact (eval_over_twist hσ p x).trans ((congrArg σ hx).trans (map_zero σ))
  | univ => exact fun _ _ _ _ ↦ trivial
  | inter _ _ hu hv => exact fun σ hσ x hx ↦ ⟨hu σ hσ x hx.1,hv σ hσ x hx.2⟩
  | union _ _ hu hv => exact fun σ hσ x ↦ Or.imp (hu σ hσ x) (hv σ hσ x)
  | compl _ hu => exact fun _ hσ _ hx hy ↦ hx ((hu.iff hσ).mp hy)

theorem DefinedOver.constructible [Fintype ι] (h : DefinedOver k S) : ConstructibleSet S := by
  induction h with
  | eqn p => exact constructible_zero ⟨map k.subtype p,fun x ↦ (eval_over p x).symm⟩
  | univ => exact constructible_univ
  | inter _ _ hu hv => exact hu.inter hv
  | union _ _ hu hv => exact hu.union hv
  | compl _ hu => exact hu.compl

theorem DefinedOver.finset (s : Finset (MvPolynomial ι k)) :
    DefinedOver k {x : ι → ℂ | ∀ p ∈ s, aeval x p = 0} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (DefinedOver.univ (k := k) (ι := ι))
  | @insert p s _ ih =>
    convert (DefinedOver.eqn p).inter ih using 1
    ext x
    simp

theorem Stable.finite_equations [Fintype ι] (h : Stable k ∅ S) :
    ∃ s : Finset (MvPolynomial ι k), zeroLocus (vanishingIdeal S) =
      {x : ι → ℂ | ∀ p ∈ s, aeval x p = 0} := by
  let I := Ideal.comap (map k.subtype) (vanishingIdeal S)
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  have he : Ideal.span (s : Set (MvPolynomial ι k)) = I := hs
  refine ⟨s,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx p hp
    rw [← eval_over]
    apply hx
    exact Ideal.mem_comap.mp (show p ∈ I by rw [← he]; exact Ideal.subset_span hp)
  intro x hx
  have hk : I ≤ RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] ℂ) := by
    rw [← he,Ideal.span_le]
    exact fun _ hp ↦ RingHom.mem_ker.mpr (hx _ hp)
  by_contra hn
  obtain ⟨p,hp,hnp⟩ := h.separating_equation hn
  exact hnp ((eval_over p x).trans (RingHom.mem_ker.mp (hk (Ideal.mem_comap.mpr hp))))

theorem Stable.defined_closure [Fintype ι] (h : Stable k ∅ S) :
    DefinedOver k (zeroLocus (vanishingIdeal S)) := by
  obtain ⟨s,hs⟩ := h.finite_equations
  rw [hs]
  exact DefinedOver.finset s

end TerminalGeometry.Parameters

end

end DefinedOver

section FullProjection

/-!
# Equations on a full-dimensional projection

An equation over a subfield that vanishes on a full-dimensional
subset of affine space is the zero polynomial.
-/

noncomputable section
open MvPolynomial HilbertModality TerminalGeometry.Projection
namespace TerminalGeometry.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {S : Set (ι → ℂ)}

theorem full_equation (hd : affineDim S = natDim (Fintype.card ι))
    {p : MvPolynomial ι k} (hp : ∀ x ∈ S, aeval x p = 0) : p = 0 := by
  have hu : vanishingIdeal (Set.univ : Set (ι → ℂ)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro q hq
    exact Ideal.mem_bot.mpr (MvPolynomial.funext fun x ↦
      (mem_vanishingIdeal_iff.mp hq x trivial).trans (map_zero _).symm)
  obtain ⟨P,hP,hP'⟩ := common_minimalPrime_of_full_dimension (Set.subset_univ S) hd
    (by rw [Extra.univ_dim,natDim_le_natDim]; exact Nat.not_succ_le_self _)
  rw [hu] at hP'
  have he : vanishingIdeal S ≤ ⊥ := hP.1.2.trans
    (hP'.2 ⟨Ideal.bot_prime,le_rfl⟩ hP'.1.2)
  apply MvPolynomial.map_injective k.subtype k.subtype.injective
  rw [map_zero]
  apply Ideal.mem_bot.mp
  exact he (mem_vanishingIdeal_iff.mpr fun x hx ↦ (eval_over p x).trans (hp x hx))

variable {m : ℕ}

theorem values_equation (P : Fin m → ι → ℚ)
    (hd : affineDim (values P '' zeroLocus (vanishingIdeal S)) = natDim m)
    {p : MvPolynomial (Fin m) k} (hp : ∀ x ∈ S, aeval (values P x) p = 0) : p = 0 := by
  apply full_equation (S := values P '' zeroLocus (vanishingIdeal S)) (by simpa using hd)
  obtain ⟨q,hq⟩ := PolyOn.eval (values_poly P) (MvPolynomial.map k.subtype p)
  have he (x : ι → ℂ) : aeval (values P x) p = eval x q := (eval_over p _).symm.trans (hq x)
  have hv : q ∈ vanishingIdeal S :=
    mem_vanishingIdeal_iff.mpr fun x hx ↦ (he x).symm.trans (hp _ hx)
  rintro _ ⟨x,hx,rfl⟩
  exact (he x).trans (mem_zeroLocus_iff.mp hx q hv)

end TerminalGeometry.Parameters

end

end FullProjection

section PointOrbits

/-!
# Field automorphism orbits of points of fixed coordinate rank

These are sets of points, with no choice of orbit representatives in
the definition. All automorphisms fix the given base pointwise.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι κ : Type} {k : Subfield ℂ} {B : Set ℂ} {σ τ : ℂ ≃+* ℂ}
  {x y : ι → ℂ} {S T : Set (ι → ℂ)} {r : ℕ}

theorem Fixes.refl (k : Subfield ℂ) (B : Set ℂ) : Fixes k B (RingEquiv.refl ℂ) :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Fixes.trans (h : Fixes k B σ) (g : Fixes k B τ) : Fixes k B (σ.trans τ) :=
  ⟨fun z hz ↦ (congrArg τ (h.1 z hz)).trans (g.1 z hz),
    fun z hz ↦ (congrArg τ (h.2 z hz)).trans (g.2 z hz)⟩

theorem mem_conjugates (k : Subfield ℂ) (x : ι → ℂ) : x ∈ conjugates k x :=
  ⟨_,Fixes.refl k ∅,rfl⟩

theorem Fixes.conjugates_eq (h : Fixes k B σ) (x : ι → ℂ) :
    conjugates k (σ ∘ x) = conjugates k x := by
  have he := h.mono (Set.empty_subset _)
  apply Set.Subset.antisymm
  · rintro _ ⟨τ,hτ,rfl⟩
    exact ⟨_,he.trans hτ,rfl⟩
  rintro _ ⟨τ,hτ,rfl⟩
  exact ⟨_,he.symm.trans hτ,funext fun i ↦ congrArg τ (σ.symm_apply_apply (x i))⟩

theorem conjugates_eq_iff :
    conjugates k x = conjugates k y ↔ y ∈ conjugates k x := by
  refine ⟨fun he ↦ he.symm ▸ mem_conjugates k y,?_⟩
  rintro ⟨σ,hσ,rfl⟩
  exact (hσ.conjugates_eq x).symm

theorem conjugates_comp (k : Subfield ℂ) (x : ι → ℂ) (f : κ → ι) :
    conjugates k (x ∘ f) = (fun z ↦ z ∘ f) '' conjugates k x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
  exact ⟨σ,hσ,rfl⟩

def rankLevel (k : Subfield ℂ) (S : Set (ι → ℂ)) (r : ℕ) : Set (ι → ℂ) :=
  {x ∈ S | trSize k (Set.range x) = r}

def pointOrbits (k : Subfield ℂ) (S : Set (ι → ℂ)) (r : ℕ) :=
  conjugates k '' rankLevel k S r

theorem pointOrbits_nonempty :
    (pointOrbits k S r).Nonempty ↔ ∃ x ∈ S, trSize k (Set.range x) = r :=
  Set.image_nonempty

theorem pointOrbits_union (k : Subfield ℂ) (S T : Set (ι → ℂ)) (r : ℕ) :
    pointOrbits k (S ∪ T) r = pointOrbits k S r ∪ pointOrbits k T r := by
  unfold pointOrbits
  rw [← Set.image_union]
  exact congrArg _ (Set.ext fun _ ↦ or_and_right)

end TerminalGeometry.Parameters

end

end PointOrbits

section IndependentTuples

/-!
# Independent finite tuples over a subfield

Maximal coordinate rank is algebraic independence. Two independent
tuples of the same length are conjugate over the base even if the
remaining transcendence degree is zero.
-/

noncomputable section
open HilbertModality AlgebraicIndependent
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {m : ℕ}

theorem range_card_le (x : Fin m → ℂ) : (Set.range x).ncard ≤ m := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans ((Set.ncard_univ _).trans (Nat.card_fin m)).le

theorem tuple_rank_le (k : Subfield ℂ) (x : Fin m → ℂ) : trSize k (Set.range x) ≤ m :=
  (trSize_le k (Set.finite_range x)).trans (range_card_le x)

theorem tuple_rank_iff (k : Subfield ℂ) (x : Fin m → ℂ) :
    trSize k (Set.range x) = m ↔ AlgebraicIndependent k x := by
  have hf := Set.finite_range x
  constructor
  · intro hr
    have hc := le_antisymm (range_card_le x) (hr.symm.le.trans (trSize_le k hf))
    have hi : Set.InjOn x Set.univ :=
      Set.injOn_of_ncard_image_eq (by rw [Set.image_univ,hc,Set.ncard_univ,Nat.card_fin])
    have hm : (matroid k ℂ).Indep (Set.range x) := by
      rw [Matroid.indep_iff_eRk_eq_encard_of_finite hf,← trSize_cast k hf,← hf.cast_ncard_eq,hr,hc]
    have hb : AlgebraicIndependent k ((↑) : Set.range x → ℂ) := matroid_indep_iff.mp hm
    exact hb.comp (fun i ↦ ⟨x i,Set.mem_range_self i⟩)
      (fun _ _ he ↦ hi (Set.mem_univ _) (Set.mem_univ _) (congrArg Subtype.val he))
  intro h
  have hm : (matroid k ℂ).Indep (Set.range x) := matroid_indep_iff.mpr h.coe_range
  have he : trSize k (Set.range x) = (Set.range x).ncard :=
    congrArg ENat.toNat hm.eRk_eq_encard
  rw [he,← Set.image_univ,Set.ncard_image_of_injective _ h.injective,
    Set.ncard_univ,Nat.card_fin]

theorem available_tuple (k : Subfield ℂ) (m : ℕ) :
    Available k m ↔ ∃ x : Fin m → ℂ, AlgebraicIndependent k x := by
  have hs : Stable k ∅ (Set.univ : Set (Fin m → ℂ)) := fun _ _ _ _ ↦ trivial
  simpa only [Extra.univ_dim,Fintype.card_fin,le_refl,true_and,Set.mem_univ,tuple_rank_iff] using
    hs.dimension_iff constructible_univ m

private theorem full_tail {x : Fin (m+1) → ℂ} (h : trSize k (Set.range x) = m+1) :
    trSize k (Set.range (Fin.tail x)) = m ∧ x 0 ∉ fieldOf k (Set.range (Fin.tail x)) := by
  have he : Set.range x = insert (x 0) (Set.range (Fin.tail x)) := by
    rw [← Fin.range_cons,Fin.cons_self_tail]
  rw [he] at h
  have hf := Set.finite_range (Fin.tail x)
  have hl := trSize_insert k hf (x 0)
  have hu := tuple_rank_le k (Fin.tail x)
  exact ⟨by omega,fun hz ↦ by rw [trSize_insert_eq k hf hz] at h; omega⟩


theorem conjugate_independent {x y : Fin m → ℂ}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    ∃ σ, Fixes k ∅ σ ∧ σ ∘ x = y := by
  rw [← tuple_rank_iff] at hx hy
  induction m with
  | zero => exact ⟨_,Fixes.refl k ∅,funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨σ,hσ,he⟩ := ih (full_tail hx).1 (full_tail hy).1
    have hf : Fin.tail (σ ∘ x) = Fin.tail y := he
    have hn := (full_tail ((hσ.point x).trans hx)).2
    rw [hf,Function.comp_apply] at hn
    obtain ⟨τ,hτ,he'⟩ := conjugate_transcendentals hn (full_tail hy).2
    refine ⟨_,hσ.trans (hτ.mono (Set.empty_subset _)),?_⟩
    funext i
    refine Fin.cases he' (fun j ↦ ?_) i
    exact (congrArg τ (congrFun he j)).trans (hτ.2 _ (Set.mem_range_self j))

theorem conjugates_independent {x : Fin m → ℂ} (hx : AlgebraicIndependent k x) :
    conjugates k x = {y | AlgebraicIndependent k y} := by
  ext y
  refine ⟨?_,fun hy ↦ conjugate_independent hx hy⟩
  rintro ⟨σ,hσ,rfl⟩
  exact (tuple_rank_iff _ _).mp ((hσ.point x).trans ((tuple_rank_iff _ _).mpr hx))

end TerminalGeometry.Parameters

end

end IndependentTuples
