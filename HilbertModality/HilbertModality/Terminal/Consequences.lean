import HilbertModality.Terminal.Diagram
import HilbertModality.Terminal.OpenSets
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Arithmetic consequences of the terminal theorem

Duality preserves the minimum number of parameters. This gives the
symmetric hyperplane estimate on smaller orbits. Every nonempty open
contains a class with an integral model. At the square, a single finite
extension of the ground field suffices for all exceptional vertices.
-/

section RelationFrame

/-!
# A free choice of basis for terminal equations

The ordered basis satisfies the matrix differential equation attached
to each linear field in the stabilizer.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

def frame (b : Basis (Fin r) ℂ (relations a)) (i : Fin r) :
    Forms (embDim H) (lastDegree H) := (b i).val

theorem frame_solution (h : Shape H r) (b : Basis (Fin r) ℂ (relations a))
    {T : Square (embDim H)} (ht : T ∈ stabilizer a) :
    ∃ U : Square r, frame b ∈ solutions (fieldMap _ T) U (lastDegree H) := by
  choose g hg using fun i ↦ invariant h ht (b i)
  refine ⟨fun i j ↦ b.repr (g i) j,fun i ↦ ?_⟩
  let p := (Terminal.Forms H).subtype.comp (relations a).subtype
  change fieldMap _ T (b i).val.val = ∑ j, b.repr (g i) j • p (b j)
  rw [hg]
  exact (congrArg p (b.sum_repr (g i))).symm.trans
    (by rw [map_sum]; simp only [map_smul])

theorem independent_frame (k : Subfield ℂ) [Countable k] (h : Shape H r)
    (a : Space H) {B : Set ℂ} (hB : B.Finite) :
    ∃ (b : Basis (Fin r) ℂ (relations a))
      (j : Fin r → ↥(Exponents (embDim H) (lastDegree H))),
      trSize k (B ∪ Set.range fun p : Fin r × Fin r ↦
        formCoeffs _ _ (frame b p.2) (j p.1)) = trSize k B + r^2 := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let f := (formCoeffs (embDim H) (lastDegree H)).comp (relations a).subtype
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (coeffs_injective _ _ he)
  obtain ⟨b,j,hb⟩ := independent_basis (V := ↥(relations a))
    (ι := ↥(Exponents (embDim H) (lastDegree H))) k hB f hi (relations_dim h a)
  exact ⟨b,j,hb⟩

end TerminalGeometry.Terminal.Flow

end

end RelationFrame

section FrameDescent

/-!
# Descent of an ideal from fixed equations

If the coefficients of a frame for the terminal plane lie in a
subfield, so do all normalized word coordinates of the ideal.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

theorem frame_span (b : Basis (Fin r) ℂ (relations a)) :
    Submodule.span ℂ (Set.range (frame b)) = relations a := by
  change Submodule.span ℂ (Set.range ((relations a).subtype ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem frame_fixed (h : Shape H r) (b : Basis (Fin r) ℂ (relations a)) (σ : ℂ ≃+* ℂ)
    (hb : ∀ i, polyAut σ _ (frame b i).val = (frame b i).val) : twistPoint σ a = a := by
  have hi : relations a ≤ relations (twistPoint σ a) := by
    rw [← frame_span b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,relation_mem]
    have he : truncAut σ H (proj H (frame b i).val) = proj H (frame b i).val :=
      (truncAut_mk σ _).trans (congrArg (proj H) (hb i))
    rw [← he]
    exact (mem_transport σ _ _).mpr ((relation_mem a _).mp (b i).property)
  have he := Submodule.eq_of_le_of_finrank_le hi (by rw [relations_dim h,relations_dim h])
  apply h.plane_injective
  exact (Submodule.map_injective_of_injective
    (f := (homogeneousEquiv H).symm.toLinearMap) (homogeneousEquiv H).symm.injective) he.symm

theorem frame_defined (h : Shape H r) (b : Basis (Fin r) ℂ (relations a)) {K : Subfield ℂ}
    (hb : ∀ i, ∀ m : Fin (embDim H) →₀ ℕ, MvPolynomial.coeff m (frame b i).val ∈ K) :
    Set.range (coords (wordMap a)) ⊆ K := by
  apply stable_coordinates_iff.mp
  intro σ hσ
  apply frame_fixed h b
  intro i
  apply MvPolynomial.ext
  intro m
  exact (MvPolynomial.coeff_map σ.toRingHom (frame b i).val m).trans (hσ.1 _ (hb i m))

end TerminalGeometry.Terminal.Flow

end

end FrameDescent

section FlowCost

/-!
# Parameter cost of a presentation and its moving frame

The cost of choosing a frame and a linear field is paid for on both
sides of a single transcendence-degree inequality.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

def recorded (b : Basis (Fin r) ℂ (relations a))
    (j : Fin r → ↥(Exponents (embDim H) (lastDegree H))) :=
  Set.range (coords (wordMap a)) ∪ Set.range fun p : Fin r × Fin r ↦
    formCoeffs _ _ (frame b p.2) (j p.1)

theorem frame_cost (k : Subfield ℂ) (h : Shape H r) (b : Basis (Fin r) ℂ (relations a))
    (j : Fin r → ↥(Exponents (embDim H) (lastDegree H))) {T : Square (embDim H)}
    {B : Square r} (hf : frame b ∈ solutions (fieldMap _ T) B (lastDegree H)) :
    trSize k (recorded b j ∪ entries T) ≤ embDim H ^ 2 + r^2 +
      finrank ℂ (solutions (fieldMap _ T) B (lastDegree H)) := by
  obtain ⟨Z,hz,hs,hk⟩ := solution_parameters hf
  let U := entries T ∪ entries B ∪ Z
  have hu : U.Finite := ((entries_finite T).union (entries_finite B)).union hz
  have hl : recorded b j ∪ entries T ⊆ fieldOf k U := by
    have hc := hk (fieldOf k U) (subset_fieldOf k U)
    rintro x ((hx|⟨p,rfl⟩)|hx)
    · exact frame_defined h b hc hx
    · exact hc p.2 (j p.1).val
    exact subset_fieldOf k U (.inl (.inl hx))
  refine (trSize_le_of_subset k hu hl).trans ((trSize_le k hu).trans ?_)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (entries_size T) (entries_size B))) hs)

theorem independent_cost (k : Subfield ℂ) [Countable k] (h : Shape H r) (a : Space H)
    (hs : 1 < finrank ℂ (stabilizer a)) :
    ∃ T ∈ stabilizer a, ¬ Scalar T ∧ ∃ B : Square r,
      idealRank k a + finrank ℂ (stabilizer a) ≤
        embDim H ^ 2 + finrank ℂ (solutions (fieldMap _ T) B (lastDegree H)) := by
  obtain ⟨b,j,hb⟩ := independent_frame k h a (Set.finite_range (coords (wordMap a)))
  have he : trSize k (recorded b j) = idealRank k a + r^2 := hb
  have hf : (recorded b j).Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨T,ht,hn,hr⟩ := fresh_matrix k hf (stabilizer a) hs
  obtain ⟨B,hB⟩ := frame_solution h b ht
  refine ⟨T,ht,hn,B,?_⟩
  have hu := frame_cost k h b j hB
  omega

end TerminalGeometry.Terminal.Flow

end

end FlowCost

section FlowBound

/-!
# Bounding class parameters by one linear differential system

Choose an ideal of maximum rank in the presentation orbit. The extra
parameters in this ideal and its stabilizing field pay for all entries
of an ambient linear field. Only the solution space remains.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

theorem class_bound (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (B : Square r), ¬ Scalar T ∧
      count k x ≤ finrank ℂ (solutions (fieldMap _ T) B (lastDegree H)) := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,_,ht,B,hu⟩ := independent_cost ⊥ h p (by omega)
  refine ⟨T,B,ht,(count_antitone x bot_le).trans ?_⟩
  omega

theorem hyperplane_bound (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    count k x + r * monomialCount (embDim H) (lastDegree H-1) ≤
      r * monomialCount (embDim H) (lastDegree H) := by
  obtain ⟨T,B,ht,he⟩ := class_bound h k hx
  exact (Nat.add_le_add_right he _).trans
    (field_dimension ht B (by have := h.degree; omega))

end TerminalGeometry.Terminal.Flow

end

end FlowBound

section ConjugateSquare

/-!
# Conjugation commutes with multiplication and the canonical polar pairing
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable (σ : ℂ ≃+* ℂ) {n : ℕ}

theorem twist_dual (u v : Vec n) :
    dual n (twist σ _ u) (twist σ _ v) = σ (dual n u v) := by
  rw [← sum_basis u]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,LinearMap.sum_apply,
    LinearMap.smul_apply,dual_basis,twist_apply,smul_eq_mul,map_mul]
  rfl

end TerminalGeometry.SymSq

end

end ConjugateSquare

section TerminalConjugation

/-!
# Coefficient conjugation preserves the pairing in every terminal degree
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
open TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H K : HF} (σ : ℂ ≃+* ℂ)

set_option synthInstance.maxHeartbeats 80000 in
theorem truncTwist_power (H : HF) (n : ℕ) :
    (power H n).map (truncTwist σ H).toLinearMap = power H n := by
  rw [power,truncTwist,map_restrict,truncAut_power]

def topTwist (H : HF) : W H ≃ₛₗ[(σ : ℂ →+* ℂ)] W H :=
  (truncTwist σ H).ofSubmodules _ _ (truncTwist_power σ H _)

theorem topTwist_val (z : W H) : (topTwist σ H z).val = truncAut σ H z.val := rfl

theorem twist_plane (a : Space H) (z : W H) :
    topTwist σ H z ∈ plane (twistPoint σ a) ↔ z ∈ plane a :=
  mem_transport σ a.J z.val

theorem truncAut_lin (x : Vec (embDim H)) :
    truncAut σ H (lin H x) = lin H (twist σ _ x) := by
  rw [← sum_basis x]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,lin_basis,truncAut_smul,
    truncAut_var]
  rfl

theorem twist_purePower (x : Vec (embDim H)) :
    topTwist σ H (purePower H x) = purePower H (twist σ _ x) := by
  apply Subtype.ext
  rw [topTwist_val]
  exact (map_pow _ _ _).trans (congrArg (· ^ lastDegree H) (truncAut_lin σ x))

theorem twist_letters {m n : ℕ} (h : m = n) (x : Vec m) :
    identifyVec h (twist σ _ x) = twist σ _ (identifyVec h x) := by
  cases h
  rfl

theorem power_twist_ext {f g : W H →ₗ[ℂ] ℂ}
    (h : ∀ x, f (topTwist σ H (purePower H x)) = σ (g (purePower H x))) (z : W H) :
    f (topTwist σ H z) = σ (g z) := by
  let l : W H →ₗ[ℂ] ℂ := σ.symm.toSemilinearEquiv.toLinearMap.comp
    (f.comp (topTwist σ H).toLinearMap)
  have he : l = g := power_ext fun x ↦ σ.symm_apply_eq.mpr (h x)
  exact σ.symm_apply_eq.mp (DFunLike.congr_fun he z)

theorem Paired.polar_twist (h : Paired H K) (z : W H) (w : W K) :
    h.polar (topTwist σ H z) (topTwist σ K w) = σ (h.polar z w) := by
  apply power_twist_ext
  intro y
  rw [h.polar_symm,h.polar_symm z]
  apply power_twist_ext
  intro x
  rw [twist_purePower,twist_purePower,h.flip.polar_powers,h.flip.polar_powers,twist_letters,
    SymSq.twist_dual,map_pow]

end TerminalGeometry.Terminal

end

end TerminalConjugation

section TerminalArithmetic

/-!
# The arithmetic of the annihilator correspondence

One argument applies in arbitrary degree and embedding dimension.
It gives a proof of equality of modalities independent of any
stratification by orbit dimension.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

variable (σ : ℂ ≃+* ℂ)

theorem twist_opposite (p : Space H) :
    h.opposite (twistPoint σ p) = twistPoint σ (h.opposite p) := by
  apply h.right.plane_injective
  ext w
  obtain ⟨w,rfl⟩ := (topTwist σ _).surjective w
  rw [twist_plane,plane_opposite,plane_opposite,h.mem_perp,h.mem_perp]
  constructor
  · intro a z hz
    have he := a _ ((twist_plane σ p z).mpr hz)
    rwa [h.polar_twist,map_eq_zero_iff _ σ.injective] at he
  intro a z hz
  obtain ⟨z,rfl⟩ := (topTwist σ _).surjective z
  rw [h.polar_twist,a _ ((twist_plane σ p z).mp hz),map_zero]

theorem dual_twist (a : Classes H) :
    h.dual (twistOrder σ H a) = twistOrder σ K (h.dual a) := by
  obtain ⟨p,rfl⟩ := classOf_surjective _ a
  rw [← classOf_twist,h.dual_class,h.dual_class,h.twist_opposite,classOf_twist]

variable (k : Subfield ℂ)

theorem moduli_eq (a : Classes H) :
    moduliField k (h.dual a) = moduliField k a :=
  moduliField_of_injective h.dualEquiv.injective (fun σ _ ↦ h.dual_twist σ) a

theorem classField_eq (a : Classes H) :
    classField k (h.dual a) = classField k a := by
  rw [classField_moduliField,classField_moduliField,h.moduli_eq]

theorem count_eq (a : Classes H) :
    count k (h.dual a) = count k a :=
  count_eq_of_field (h.classField_eq k a)

def levelEquiv (i : ℕ) :
    {a : Classes H // count k a = i} ≃ {b : Classes K // count k b = i} :=
  Equiv.subtypeEquiv h.dualEquiv (fun a ↦ by
    change count k a = i ↔ count k (h.dual a) = i
    rw [h.count_eq])

include h in
theorem arithmetic_modality (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast K r := by
  let k := (algebraMap ℚ ℂ).fieldRange
  letI : Countable k := (Set.countable_range (algebraMap ℚ ℂ)).to_subtype
  exact equivariant_modality (k := k) h.dualEquiv (fun σ _ ↦ h.dual_twist σ) r

include h in
theorem arithmetic_exactly (r : ℕ) :
    ModalityExactly H r ↔ ModalityExactly K r :=
  and_congr (h.arithmetic_modality _) (not_congr (h.arithmetic_modality _))

end TerminalGeometry.Terminal.Paired

end

end TerminalArithmetic

section TerminalHyperplane

/-!
# A bound on every smaller terminal orbit

Apply hyperplane restriction to the smaller of the relation space
and the dual equation space. The estimate is symmetric in r and q.
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem restriction_bound (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x + min r (lastSize H) * monomialCount (embDim H) (lastDegree H - 1) ≤
      r * lastSize H + min r (lastSize H) ^ 2 := by
  have he := h.below_projective hx
  rcases le_or_gt r (lastSize H) with hr|hr
  · have ht := Flow.hyperplane_bound h k he
    rwa [min_eq_left hr,sq,← mul_add,h.slots]
  let K := profile (embDim H) (lastDegree H) r
  have hk : lastSize K = r := last_size _ _ _
  have P : Paired H K :=
    (congrArg (fun F ↦ Paired F K) h.profile_eq).mpr
      (paired h.letters_pos h.degree h.positive_last (h.positive_last.trans hr) h.slots)
  have hs : fiberDimension (P.dual x) < embDim K ^ 2 - 1 := by
    rw [P.fiber_eq,← P.letters]
    exact he
  have hu := Flow.hyperplane_bound P.right k hs
  rw [P.count_eq,← P.letters,← P.degree,← h.slots,mul_add] at hu
  rw [min_eq_right hr.le,sq]
  rw [add_comm (lastSize H * lastSize H),mul_comm (lastSize H) r] at hu
  exact hu

theorem off_top_count (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x ≤ min r (lastSize H) *
      (monomialCount (embDim H) (lastDegree H) -
        monomialCount (embDim H) (lastDegree H - 1)) := by
  have he := h.restriction_bound k hx
  have hi : min r (lastSize H) * monomialCount (embDim H) (lastDegree H) =
      r * lastSize H + min r (lastSize H)^2 := by
    rw [← h.slots]
    rcases le_total r (lastSize H) with ht|ht
    · rw [min_eq_left ht]; ring
    rw [min_eq_right ht]; ring
  rw [Nat.mul_sub,hi]
  omega

end TerminalGeometry.Terminal.Shape

end

end TerminalHyperplane

section ClearRadical

/-!
# Clearing a rational radical multiplication table

Multiplying the whole radical basis by a common denominator scales
every structure constant by that denominator. No identity vector
occurs among the scaled vectors.
-/

open HilbertModality Module
namespace TerminalGeometry.Descent

variable {H : HF} {a : Classes H} {d : ℕ}

def radicalDen (c : LawIndex d → ℚ) :=
  Finset.univ.lcm fun i ↦ (c i).den

def clearRadical (c : LawIndex d → ℚ) (i : LawIndex d) : ℤ :=
  ((radicalDen c / (c i).den : ℕ) : ℤ) * (c i).num

def radicalTable (c : LawIndex d → ℚ) : IntegralTable :=
  ⟨d,fun i j ↦ (List.finRange d).map fun l ↦ (clearRadical c (i,j,l),l)⟩

theorem radicalDen_ne (c : LawIndex d → ℚ) : radicalDen c ≠ 0 := by
  rw [radicalDen,Ne,Finset.lcm_eq_zero_iff]
  exact fun ⟨_,_,he⟩ ↦ Rat.den_ne_zero _ he

theorem clearRadical_cast (c : LawIndex d → ℚ) (i : LawIndex d) :
    (clearRadical c i : ℂ) = (radicalDen c : ℂ) * (c i : ℂ) := by
  have hv : (c i).den ∣ radicalDen c :=
    Finset.dvd_lcm (f := fun j ↦ (c j).den) (Finset.mem_univ _)
  rw [clearRadical,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hv,Rat.cast_def]
  ring

theorem radicalTable_eval (c : LawIndex d → ℚ) (B : Fin d → Vec d) (i j : Fin d) :
    IntegralTable.eval B ((radicalTable c).mul i j) =
      ∑ l, (clearRadical c (i,j,l) : ℂ) • B l := by
  simp only [radicalTable,IntegralTable.eval,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem radicalTable_correct (B : Basis (Fin (radicalDim H)) ℂ (Vec (radicalDim H)))
    (c : LawIndex (radicalDim H) → ℚ)
    (hc : ∀ i j l, (c (i,j,l) : ℂ) = B.repr ((rep a).val (B i) (B j)) l) :
    (radicalTable c).Represents a := by
  have hm : (radicalDen c : ℂ) ≠ 0 := by exact_mod_cast radicalDen_ne c
  let M := (radicalDen c : ℂ)
  let C := B.map (LinearEquiv.smulOfUnit (Units.mk0 M hm))
  have hC (i) : C i = M • B i := rfl
  refine ⟨C,fun i j ↦ ?_⟩
  change (rep a).val (C i) (C j) = IntegralTable.eval C ((radicalTable c).mul i j)
  rw [radicalTable_eval,hC,hC,map_smul,map_smul,LinearMap.smul_apply,
    ← B.sum_repr ((rep a).val (B i) (B j)),Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hC,clearRadical_cast,hc,smul_smul,smul_smul,smul_smul]
  congr 1
  dsimp [M]
  ring

end TerminalGeometry.Descent

end ClearRadical

section Descent

open HilbertModality Module TensorProduct Cardinal
namespace TerminalGeometry.Descent

variable {H : HF} {a : Classes H} {S : SparseTable}

theorem hasForm_of_sparse (h : S.Represents a) : HasForm ℤ a := by
  obtain ⟨L,C,_,_,f,_⟩ := h.integral_form
  exact ⟨L,inferInstance,inferInstance,Fintype.card S.Index,
    ⟨C.reindex (Fintype.equivFin _)⟩,⟨f⟩⟩

variable (K : Type) [CommRing K] [Algebra K ℂ]

/-- An integral form gives a form over any coefficient ring mapping to ℂ. -/
theorem HasForm.extend (h : HasForm ℤ a) : HasForm K a := by
  obtain ⟨R,_,alg,n,⟨C⟩,⟨f⟩⟩ := h
  have he : alg = Ring.toIntAlgebra R := Subsingleton.elim _ _
  subst alg
  refine ⟨K ⊗[ℤ] R,inferInstance,inferInstance,n,⟨C.baseChange K⟩,?_⟩
  exact ⟨(Algebra.TensorProduct.cancelBaseChange ℤ K ℂ ℂ R).trans f⟩

end TerminalGeometry.Descent

end Descent

section RationalForm

/-!
# An integral radical table exists exactly for rational classes

This is a statement about individual classes, including those on a locus
with infinitely many classes. It makes no assertion of uniqueness of
the order or the rational form.
-/

open HilbertModality Module
namespace TerminalGeometry.Descent

variable {H : HF} {a : Classes H} {d : ℕ}

open Parameters

theorem radicalTable_of_form {R : Type} [CommRing R] [Algebra R ℂ] (h : HasForm R a)
    (hk : ∀ r : R, algebraMap R ℂ r ∈ (algebraMap ℚ ℂ).fieldRange) :
    ∃ c : LawIndex (radicalDim H) → ℚ, (radicalTable c).Represents a := by
  obtain ⟨B,hB⟩ := radical_basis_of_form h hk
  have he (i j l) : ∃ r : ℚ, (r : ℂ) = B.repr ((rep a).val (B i) (B j)) l := by
    obtain ⟨r,hr⟩ := hB i j l
    exact ⟨r,hr⟩
  choose t ht using he
  exact ⟨fun (i,j,l) ↦ t i j l,radicalTable_correct B _ ht⟩

theorem radicalTable_of_rational (h : HasForm ℚ a) :
    ∃ c : LawIndex (radicalDim H) → ℚ, (radicalTable c).Represents a :=
  radicalTable_of_form h (fun r ↦ ⟨r,rfl⟩)

theorem integral_iff_rational : HasForm ℤ a ↔ HasForm ℚ a := by
  refine ⟨fun h ↦ h.extend ℚ,fun h ↦ ?_⟩
  obtain ⟨c,hc⟩ := radicalTable_of_rational h
  exact hasForm_of_sparse hc.sparse

theorem integral_iff_table : HasForm ℤ a ↔ ∃ T : IntegralTable, T.Represents a := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := radicalTable_of_rational (h.extend ℚ)
    exact ⟨_,hc⟩
  exact fun ⟨_,h⟩ ↦ hasForm_of_sparse h.sparse

theorem integral_iff_sparse : HasForm ℤ a ↔ ∃ S : SparseTable, S.Represents a := by
  refine ⟨fun h ↦ ?_,fun ⟨_,h⟩ ↦ hasForm_of_sparse h⟩
  obtain ⟨T,hT⟩ := integral_iff_table.mp h
  exact ⟨T.sparse,hT.sparse⟩

theorem rational_iff_primeField :
    HasForm ℚ a ↔ HasForm (algebraMap ℚ ℂ).fieldRange a := by
  constructor
  · intro h
    exact (integral_iff_rational.mpr h).extend _
  intro h
  obtain ⟨_,hT⟩ := radicalTable_of_form h (fun r ↦ r.property)
  exact (hasForm_of_sparse hT.sparse).extend ℚ

end TerminalGeometry.Descent

end RationalForm

section OpenFieldModels

noncomputable section
open HilbertModality Cardinal TerminalGeometry.Presentation TerminalGeometry.Descent
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (k : Subfield ℂ)
variable {κ : Type} (hκ : #κ < #k) (U : κ → Set (Classes H))
variable (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty)

include h

include hκ ho hn in
theorem form_intersection :
    ∃ a : Classes H, HasForm k a ∧ ∀ i, a ∈ U i := by
  obtain ⟨x,hx,ht⟩ := h.stable_intersection k hκ (fun i ↦ classOf ⁻¹' U i)
    (fun i ↦ (ho i).preimage (Moduli.quotient_ideals H).continuous)
    (fun i ↦ (hn i).preimage (classOf_surjective H))
  exact ⟨_,form_of_stable rfl hx,ht⟩

theorem forms_dense : Dense {a : Classes H | HasForm k a} := by
  apply dense_iff_inter_open.mpr
  intro V hv he
  obtain ⟨a,ha,hv'⟩ := h.form_intersection k
    ((lt_aleph0_of_finite Unit).trans_le (aleph0_le_mk k))
    (fun _ ↦ V) (fun _ ↦ hv) (fun _ ↦ he)
  exact ⟨a,hv' (),ha⟩

/-- Every nonempty terminal open contains a class admitting a finite free integral model. -/
theorem integral_dense : Dense {a : Classes H | HasForm ℤ a} := by
  apply (h.forms_dense (algebraMap ℚ ℂ).fieldRange).mono
  intro a ha
  exact integral_iff_rational.mpr (rational_iff_primeField.mpr ha)

end TerminalGeometry.Terminal.Shape

end

end OpenFieldModels

section TerminalOneArrows

/-!
# All infinite incoming valencies in terminal modality one
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.CofiniteDiagram
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {x b : Classes H}
include h hp

theorem one_below (x : Classes H) : (Set.Iio x).Finite :=
  (h.finite_exceptional hp).subset fun _ hy ht ↦ no_above ht x hy

theorem one_above (b : Classes H) : b ∈ common (Classes H) ↔
    ((Set.Ioi b)ᶜ).Finite := by
  constructor
  · exact fun hb ↦ (h.finite_exceptional hp).subset
      fun _ hn ht ↦ hn ((common_iff ht).mpr hb)
  intro hf
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun he ↦ hp.not_lt (h.finite_iff.mp he)
  simpa using hf.infinite_compl

theorem one_incoming (b : Classes H) :
    {a | Arrow a b}.Infinite ↔
      b ∈ common (Classes H) ∧ ∀ c ∈ common (Classes H), ¬ b < c := by
  constructor
  · intro hi
    obtain ⟨a,ha,hx⟩ := (hi.diff (h.finite_exceptional hp)).nonempty
    exact (cover_iff (show a ∈ typical (Classes H) from not_not.mp hx)).mp ha
  intro hb
  apply Set.Infinite.mono (s := typical (Classes H)) (fun _ ha ↦ (cover_iff ha).mpr hb)
  exact Set.infinite_coe_iff.mp ((h.typical_card hp).some.infinite_iff.mpr inferInstance)

theorem one_sources (b : Classes H) :
    {a | Arrow a b}.Finite ∨
      ({a | Arrow a b}ᶜ.Finite ∧ Nonempty ({a // Arrow a b} ≃ ℂ)) := by
  rcases Set.finite_or_infinite {a | Arrow a b} with hf|hi
  · exact .inl hf
  exact .inr ⟨(h.finite_exceptional hp).subset fun _ hn ht ↦
    hn ((cover_iff ht).mpr ((h.one_incoming hp b).mp hi)),
    (Moduli.constructible_sources b).continuum hi⟩

end TerminalGeometry.Terminal.Shape

end

end TerminalOneArrows

section TerminalOneField

/-!
# The finite labelled remainder and its fields of definition

The order alone can forget a drop in dimension. For labelled diagrams,
also remove the classes below the largest orbit dimension.
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.CofiniteDiagram
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {x b : Classes H}
include h hp

def regular (H : HF) := typical (Classes H) ∩ topLevel H

theorem finite_irregular : (regular H)ᶜ.Finite := by
  rw [regular,Set.compl_inter]
  exact (h.finite_exceptional hp).union (h.smaller_finite hp)

theorem open_regular : IsOpen (regular H) := (h.open_typical hp).inter (topLevel_open H)

omit h hp in
theorem regular_twist {k : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hf : Fixes k ∅ σ) :
    twistOrder σ H x ∈ regular H ↔ x ∈ regular H := by
  rw [regular,topLevel_eq,Set.mem_inter_iff,Set.mem_inter_iff,typical_map]
  exact and_congr_right fun _ ↦ (hf.dimension x).congr_left

theorem irregular_zero (k : Subfield ℂ) (hx : x ∉ regular H) : count k x = 0 := by
  rw [← classOrbit_finite_iff]
  apply (h.finite_irregular hp).subset
  rintro _ ⟨σ,hσ,rfl⟩ hx'
  exact hx ((regular_twist hσ).mp hx')

theorem irregular_form (k : Subfield ℂ) (hx : x ∉ regular H) :
    Descent.HasForm (fieldOf k ∅) x := (count_zero k x).mp (h.irregular_zero hp k hx)

/-- A single finite extension suffices for all exceptional vertices,
including the targets of every specialization arrow. -/
theorem irregular_field (k : Subfield ℂ) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧
      ∀ a : Classes H, a ∉ regular H → Descent.HasForm E a := by
  choose t ht using (fun a : Classes H ↦ selected_nonempty a)
  let B := ⋃ a ∈ (regular H)ᶜ, Set.range (t a)
  have hb : B.Finite := (h.finite_irregular hp).biUnion fun _ _ ↦ Set.finite_range _
  haveI := hb.to_subtype
  refine ⟨IntermediateField.adjoin k B,
    IntermediateField.finiteDimensional_adjoin ?_,fun a ha ↦ ?_⟩
  · intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    have he := fieldOf_le_closed (base_le k ∅) (form_iff_code.mp (h.irregular_form hp k ha))
    exact ((mem_algebraic_iff k).mp (he (selected_over_closure k (ht a) hz))).isIntegral
  apply form_of_table (K := (IntermediateField.adjoin k B).toSubfield) (ht a).1
  exact fun _ hz ↦ IntermediateField.subset_adjoin k B (Set.mem_iUnion₂.mpr ⟨a,ha,hz⟩)

theorem generic_arrows (k : Subfield ℂ) (hx : 0 < count k x) (b : Classes H) :
    Arrow x b ↔ {a | Arrow a b}.Infinite := by
  have hr : x ∈ regular H := by_contra fun he ↦ hx.ne' (h.irregular_zero hp k he)
  exact (cover_iff hr.1).trans (h.one_incoming hp b).symm

end TerminalGeometry.Terminal.Shape

end

end TerminalOneField
