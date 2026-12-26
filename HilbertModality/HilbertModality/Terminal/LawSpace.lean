import HilbertModality.Terminal.Fields
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.NoetherianSpace

section FiniteUnions

/-!
# Finite unions of orbits in either geometric model

Only the union being studied must have finitely many classes. The
ambient locus can have positive modality.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF} {S : Set (Classes H)}

theorem closure_finite (hs : S.Finite) :
    closure (classOf ⁻¹' S) = classOf ⁻¹' (lowerClosure S : Set (Classes H)) := by
  have hu : classOf ⁻¹' S = ⋃ a ∈ S, fiber a := by
    ext K
    simp [fiber]
  rw [hu,hs.closure_biUnion]
  ext K
  simp only [Set.mem_iUnion₂,mem_orbit_closure,Set.mem_preimage,exists_prop]
  exact (mem_lowerClosure (s := S) (x := classOf K)).symm

theorem law_closure_finite (hs : S.Finite) :
    X H ∩ lawClosure (laws S) = laws (lowerClosure S) := by
  rw [← closure_toLaws,closure_finite hs,toLaws,
    Set.image_preimage_eq _ (classOf_surjective H)]

theorem closed_iff_lower (hs : S.Finite) :
    IsClosed (classOf ⁻¹' S) ↔ IsLowerSet S := by
  constructor
  · intro h b a hab hb
    have he := (classOf_surjective H).preimage_injective
      ((closure_finite hs).symm.trans h.closure_eq)
    exact he ▸ (show a ∈ (lowerClosure S : Set (Classes H)) from
      mem_lowerClosure.mpr ⟨b,hb,hab⟩)
  intro h
  exact isClosed_of_closure_subset (by rw [closure_finite hs,h.lowerClosure])

theorem law_closed_iff_lower (hs : S.Finite) :
    X H ∩ lawClosure (laws S) = laws S ↔ IsLowerSet S := by
  rw [law_closure_finite hs]
  constructor
  · intro h b a hab hb
    have hx := (mem_laws (lowerClosure S) (rep a)).mpr (by
      rw [ofLaw_rep]
      exact mem_lowerClosure.mpr ⟨b,hb,hab⟩)
    rwa [h,mem_laws,ofLaw_rep] at hx
  exact fun h ↦ congrArg laws h.lowerClosure

/-- A finite union is irreducible exactly when one orbit is dense in it. -/
theorem prime_iff_greatest (hs : S.Finite) :
    (equations (laws S)).IsPrime ↔ ∃ a, IsGreatest S a := by
  constructor
  · intro hp
    let I := fun a : Classes H ↦ equations (orbit a)
    have ht : hs.toFinset.inf I ≤ equations (laws S) := by
      intro p h
      apply mem_equations.mpr
      intro b hb
      obtain ⟨a,ha,hb⟩ := Set.mem_iUnion₂.mp hb
      exact mem_equations.mp ((Finset.inf_le (f := I) (hs.mem_toFinset.mpr ha)) h) b hb
    obtain ⟨a,ha,h⟩ := hp.inf_le'.mp ht
    refine ⟨a,hs.mem_toFinset.mp ha,?_⟩
    intro b hb
    exact (le_iff_equations _ _).mpr (h.trans
      (equations_anti (Set.subset_iUnion₂_of_subset b hb Set.Subset.rfl)))
  rintro ⟨a,ha,h⟩
  have he : equations (laws S) = equations (orbit a) := by
    apply le_antisymm (equations_anti (Set.subset_iUnion₂_of_subset a ha Set.Subset.rfl))
    apply subset_lawClosure_iff.mp
    intro b hb
    obtain ⟨c,hc,hb⟩ := Set.mem_iUnion₂.mp hb
    exact orbit_closure_invariant ((le_iff _ _).mp (h hc)) hb
  rw [he]
  exact orbit_prime _

theorem irreducible_iff_greatest (hs : S.Finite) :
    IsIrreducible (classOf ⁻¹' S) ↔ ∃ a, IsGreatest S a :=
  (irreducible_iff S).trans (prime_iff_greatest hs)


/-- A relative intersection is a single orbit closure precisely when
the two classes have the stated greatest lower bound. -/
theorem intersection_iff (x y z : Classes H) :
    (closure (fiber x) ∩ closure (fiber y) = closure (fiber z)) ↔
      ∀ w, w ≤ x ∧ w ≤ y ↔ w ≤ z := by
  constructor
  · intro h w
    obtain ⟨K,rfl⟩ := classOf_surjective H w
    rw [← mem_orbit_closure, ← mem_orbit_closure, ← mem_orbit_closure, ← h]
    rfl
  intro h
  ext K
  rw [Set.mem_inter_iff,mem_orbit_closure,mem_orbit_closure,mem_orbit_closure,h]

theorem law_intersection_iff (x y z : Classes H) :
    (orbitClosure x ∩ orbitClosure y = orbitClosure z) ↔
      ∀ w, w ≤ x ∧ w ≤ y ↔ w ≤ z := by
  constructor
  · intro h w
    rw [← ofLaw_rep w, ← relative_closure_iff, ← relative_closure_iff,
      ← relative_closure_iff, ← h]
    rfl
  intro h
  ext b
  by_cases hb : b ∈ X H
  · let v : Locus H := ⟨b,hb⟩
    change v.val ∈ _ ↔ v.val ∈ _
    rw [Set.mem_inter_iff,relative_closure_iff,relative_closure_iff,relative_closure_iff,h]
  simp [orbitClosure,hb]

theorem union_eq {x y : Classes H} (h : ∀ a, a ≤ x ∨ a ≤ y) :
    closure (fiber x) ∪ closure (fiber y) = Set.univ := by
  exact Set.eq_univ_of_forall fun K ↦ by
    rw [Set.mem_union,mem_orbit_closure,mem_orbit_closure]
    exact h _

theorem law_union_eq {x y : Classes H} (h : ∀ a, a ≤ x ∨ a ≤ y) :
    orbitClosure x ∪ orbitClosure y = X H := by
  refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left) ?_
  intro b hb
  let v : Locus H := ⟨b,hb⟩
  change v.val ∈ _
  rw [Set.mem_union,relative_closure_iff,relative_closure_iff]
  exact h _

end TerminalGeometry.Presentation

end

end FiniteUnions

section LawSpace

/-!
# The relative Zariski topology on the space of laws

A wrapper keeps this topology distinct from any norm topology on
the underlying linear maps. Closed sets, closures and irreducibility
are compared to the polynomial definitions used for the classification.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry

structure LawSpace (H : HF) where
  val : Law (radicalDim H)
  mem : val ∈ HilbertModality.X H

namespace LawSpace

variable {H : HF}

def locus (b : LawSpace H) : Locus H := ⟨b.val,b.mem⟩
def classOf (b : LawSpace H) : Classes H := ofLaw b.locus

def coord (b : LawSpace H) := lawCoordinates b.val

def basic (p : LawPoly (radicalDim H)) : Set (LawSpace H) :=
  {b | eval b.coord p ≠ 0}

instance (H : HF) : TopologicalSpace (LawSpace H) :=
  TopologicalSpace.generateFrom (Set.range (basic (H := H)))

theorem basic_open (p : LawPoly (radicalDim H)) : IsOpen (basic (H := H) p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := Set.range basic) ⟨p,rfl⟩

theorem principal {U : Set (LawSpace H)} (ho : IsOpen U) {b : LawSpace H} (hb : b ∈ U) :
    ∃ p, b ∈ basic p ∧ basic p ⊆ U := by
  change TopologicalSpace.GenerateOpen (Set.range basic) U at ho
  induction ho with
  | basic U hg =>
    obtain ⟨p,rfl⟩ := hg
    exact ⟨p,hb,Set.Subset.rfl⟩
  | univ => exact ⟨1,by simp [basic],Set.subset_univ _⟩
  | inter A B _ _ ha hc =>
    obtain ⟨p,hp,h⟩ := ha hb.1
    obtain ⟨q,hq,k⟩ := hc hb.2
    refine ⟨p*q,?_,?_⟩
    · exact (show eval b.coord (p*q) ≠ 0 by rw [map_mul]; exact mul_ne_zero hp hq)
    intro z hz
    change eval z.coord (p*q) ≠ 0 at hz
    rw [map_mul,mul_ne_zero_iff] at hz
    exact ⟨h hz.1,k hz.2⟩
  | sUnion A _ ih =>
    obtain ⟨B,hB,hb⟩ := Set.mem_sUnion.mp hb
    obtain ⟨p,hp,h⟩ := ih B hB hb
    exact ⟨p,hp,h.trans (Set.subset_sUnion_of_mem hB)⟩

theorem mem_closure (b : LawSpace H) (U : Set (LawSpace H)) :
    b ∈ closure U ↔ b.val ∈ lawClosure (val '' U) := by
  rw [mem_closure_iff,mem_lawClosure]
  constructor
  · intro h p hp
    by_contra hn
    obtain ⟨c,hc,hU⟩ := h _ (basic_open p) hn
    exact hc (mem_equations.mp hp _ ⟨c,hU,rfl⟩)
  intro h V ho hb
  obtain ⟨p,hp,hv⟩ := principal ho hb
  by_contra he
  apply hp
  apply h p
  apply mem_equations.mpr
  rintro _ ⟨z,hz,rfl⟩
  by_contra hn
  exact he ⟨z,hv hn,hz⟩

theorem val_injective (H : HF) : Function.Injective (val (H := H)) := by
  rintro ⟨a,_⟩ ⟨b,_⟩ (h : a = b)
  subst b
  rfl

theorem surjective (H : HF) : Function.Surjective (classOf (H := H)) :=
  fun a ↦ ⟨⟨(rep a).val,(rep a).property⟩,ofLaw_rep a⟩

theorem val_image (S : Set (Classes H)) :
    val '' (classOf ⁻¹' S) = Presentation.laws S := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (Presentation.mem_laws S x.locus).mpr hx
  intro hb
  let x : LawSpace H := ⟨b,Presentation.laws_subset S hb⟩
  exact ⟨x,(Presentation.mem_laws S x.locus).mp hb,rfl⟩

private theorem point_iff (U : Set (LawSpace H)) (p : LawPoly (radicalDim H)) :
    (U ∩ basic p).Nonempty ↔ p ∉ equations (val '' U) := by
  simp [basic,mem_equations,coord,Set.Nonempty,Set.forall_mem_image]

theorem irreducible (U : Set (LawSpace H)) :
    IsIrreducible U ↔ (equations (val '' U)).IsPrime := by
  constructor
  · rintro ⟨⟨b,hb⟩,h⟩
    refine ⟨?_,?_⟩
    · apply (Ideal.ne_top_iff_one _).mpr
      intro ht
      have := mem_equations.mp ht _ ⟨b,hb,rfl⟩
      simp at this
    intro p q hpq
    by_contra! hn
    obtain ⟨c,hc,hp,hq⟩ := h _ _ (basic_open p) (basic_open q)
      ((point_iff U p).mpr hn.1) ((point_iff U q).mpr hn.2)
    have := mem_equations.mp hpq _ ⟨c,hc,rfl⟩
    rw [map_mul] at this
    exact mul_ne_zero hp hq this
  intro h
  refine ⟨?_,?_⟩
  · exact ((point_iff U 1).mpr ((Ideal.ne_top_iff_one _).mp h.ne_top)).mono
      Set.inter_subset_left
  rintro A B hA hB ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  obtain ⟨p,hp,ha'⟩ := principal hA ha'
  obtain ⟨q,hq,hb'⟩ := principal hB hb'
  obtain ⟨_,⟨c,hc,rfl⟩,hp,hq⟩ := Presentation.common_law h
    (show a.val ∈ val '' U from ⟨a,ha,rfl⟩) (show b.val ∈ val '' U from ⟨b,hb,rfl⟩) hp hq
  exact ⟨c,hc,ha' hp,hb' hq⟩

theorem val_preimage {T : Set (Law (radicalDim H))} (h : T ⊆ HilbertModality.X H) :
    val (H := H) '' (val ⁻¹' T) = T := by
  exact Set.image_preimage_eq_of_subset (fun b hb ↦ ⟨⟨b,h hb⟩,rfl⟩)

/-- Maximal irreducible subsets of the locally closed space agree with
the components originally defined by polynomial equations. -/
theorem component (U : Set (LawSpace H)) :
    U ∈ irreducibleComponents (LawSpace H) ↔
      Maximal (IrreducibleIn H) (val '' U) := by
  have hx : ∀ A : Set (LawSpace H), val '' A ⊆ HilbertModality.X H := by
    rintro A _ ⟨a,_,rfl⟩
    exact a.mem
  constructor
  · intro h
    refine ⟨⟨hx U,(irreducible U).mp h.1⟩,?_⟩
    intro T ht hi
    have hn : IsIrreducible (val ⁻¹' T : Set (LawSpace H)) := by
      rw [irreducible,val_preimage ht.1]
      exact ht.2
    have h' := Set.image_mono (f := val) (h.2 hn (Set.image_subset_iff.mp hi))
    rwa [val_preimage ht.1] at h'
  intro h
  refine ⟨(irreducible U).mpr h.1.2,?_⟩
  intro V hv hs
  exact (Set.image_subset_image_iff (val_injective H)).mp
    (h.2 ⟨hx V,(irreducible V).mp hv⟩ (Set.image_mono hs))


def componentsEquiv (H : HF) :
    ↥(irreducibleComponents (LawSpace H)) ≃ Components H where
  toFun U := ⟨val '' U.val,(component _).mp U.property⟩
  invFun V := ⟨val ⁻¹' V.val,(component _).mpr (by
    rw [val_preimage V.property.1.1]
    exact V.property)⟩
  left_inv U := Subtype.ext (Set.preimage_image_eq _ (val_injective H))
  right_inv V := Subtype.ext (val_preimage V.property.1.1)

theorem sat_closure (S : Set (Classes H)) {x y : LawSpace H}
    (h : x.classOf = y.classOf) (hx : x ∈ closure (classOf ⁻¹' S)) :
    y ∈ closure (classOf ⁻¹' S) := by
  rw [mem_closure,val_image] at hx ⊢
  exact Presentation.closure_congr (b := x.locus) (c := y.locus) h hx

end LawSpace
end TerminalGeometry

end

end LawSpace

section ClassTopology

/-!
# The quotient topology on unmarked classes

The laws and the presentations induce the same topology. Both maps
are open quotient maps, without any finiteness assumption on the
set of orbits. The order used in the classification is specialization.
-/

noncomputable section
open HilbertModality Topology
namespace TerminalGeometry

scoped instance classTopology (H : HF) : TopologicalSpace (Classes H) :=
  .coinduced LawSpace.classOf (inferInstance : TopologicalSpace (LawSpace H))

namespace Moduli

variable {H : HF}

private theorem open_of_saturated {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hq : IsQuotientMap f)
    (hs : ∀ S : Set Y, ∀ {x y}, f x = f y →
      x ∈ closure (f ⁻¹' S) → y ∈ closure (f ⁻¹' S)) : IsOpenMap f := by
  intro U hU
  rw [← hq.isOpen_preimage,← isClosed_compl_iff,← Set.preimage_compl]
  have hu : f ⁻¹' (f '' U)ᶜ ⊆ Uᶜ := fun x hx h ↦ hx ⟨x,h,rfl⟩
  apply isClosed_of_closure_subset
  intro x hx
  rintro ⟨y,hy,he⟩
  exact (closure_minimal hu hU.isClosed_compl (hs _ he.symm hx)) hy

theorem quotient_laws (H : HF) : IsQuotientMap (LawSpace.classOf (H := H)) :=
  ⟨LawSpace.surjective _,rfl⟩

theorem open_laws (H : HF) : IsOpenMap (LawSpace.classOf (H := H)) :=
  open_of_saturated (quotient_laws H) LawSpace.sat_closure

theorem closure_laws (S : Set (Classes H)) :
    LawSpace.classOf ⁻¹' closure S = closure (LawSpace.classOf ⁻¹' S) :=
  (open_laws H).preimage_closure_eq_closure_preimage (quotient_laws H).continuous S

theorem mem_closure (S : Set (Classes H)) (b : LawSpace H) :
    b.classOf ∈ closure S ↔ b.val ∈ lawClosure (Presentation.laws S) := by
  rw [← Set.mem_preimage,closure_laws,LawSpace.mem_closure,LawSpace.val_image]

theorem closure_ideals (S : Set (Classes H)) :
    Presentation.classOf ⁻¹' closure S = closure (Presentation.classOf ⁻¹' S) := by
  ext K
  let b : LawSpace H := ⟨(Presentation.law K).val,(Presentation.law K).property⟩
  exact (mem_closure S b).trans (Presentation.closure_comparison S (K := K)
    (b := Presentation.law K) rfl).symm

theorem quotient_ideals (H : HF) : IsQuotientMap (Presentation.classOf (H := H)) := by
  refine ⟨Presentation.classOf_surjective H,TopologicalSpace.ext_iff_isClosed.mpr ?_⟩
  intro S
  rw [isClosed_coinduced (f := Presentation.classOf (H := H))]
  constructor
  · intro hs
    exact isClosed_of_closure_subset (by rw [← closure_ideals,hs.closure_eq])
  intro hs
  have he := (Presentation.classOf_surjective H).preimage_injective
    ((closure_ideals S).trans hs.closure_eq)
  exact isClosed_of_closure_subset he.subset

theorem open_ideals (H : HF) : IsOpenMap (Presentation.classOf (H := H)) := by
  apply open_of_saturated (quotient_ideals H)
  intro S x y he
  rw [← closure_ideals,Set.mem_preimage,Set.mem_preimage,he]
  exact id

theorem specializes_iff (a b : Classes H) : a ⤳ b ↔ b ≤ a := by
  obtain ⟨K,rfl⟩ := Presentation.classOf_surjective H b
  rw [specializes_iff_mem_closure,← Set.mem_preimage,closure_ideals]
  exact Presentation.mem_orbit_closure K a

scoped instance t0 (H : HF) : T0Space (Classes H) :=
  (t0Space_iff_inseparable _).mpr fun a b h ↦
    le_antisymm ((specializes_iff b a).mp h.symm.specializes)
      ((specializes_iff a b).mp h.specializes)

theorem closure_eq {S : Set (Classes H)} (hs : S.Finite) :
    closure S = (lowerClosure S : Set (Classes H)) :=
  (Presentation.classOf_surjective H).preimage_injective
    ((closure_ideals S).trans (Presentation.closure_finite hs))

theorem closed_iff_lower [Finite (Classes H)] (S : Set (Classes H)) :
    IsClosed S ↔ IsLowerSet S :=
  (quotient_ideals H).isClosed_preimage.symm.trans
    (Presentation.closed_iff_lower (Set.toFinite S))

end Moduli
end TerminalGeometry

end

end ClassTopology

section Rectangular

/-!
# Polynomially moving the kernel of a surjection

A right inverse at the special point gives a square minor. Multiply the
usual formula for projection to the kernel by its determinant twice.
Thus the transported vectors vanish together wherever the minor drops rank.
-/

noncomputable section
open HilbertModality Module Matrix
namespace TerminalGeometry

variable {Ω ι M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ} {x : Ω → ι → ℂ}

theorem poly_dual {f : Ω → Vec d} (h : ∀ i, PolyOn x (fun z ↦ f z i))
    (l : Vec d →ₗ[ℂ] ℂ) : PolyOn x (fun z ↦ l (f z)) := by
  have he (z) : ∑ i, f z i • basisVector i = f z := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr (f z)
  refine (PolyOn.sum (f := fun z i ↦ f z i * l (basisVector i))
    fun i ↦ (h i).mul (PolyOn.const _ _)).congr fun z ↦ ?_
  conv_rhs => rw [← he z,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem move_surjective_kernel (S : Ω → M →ₗ[ℂ] Vec d)
    (hS : ∀ v i, PolyOn x (fun z ↦ S z v i)) (c : Ω) (hc : Function.Surjective (S c)) :
    ∃ Q : Ω → M → M, (∀ v (l : M →ₗ[ℂ] ℂ), PolyOn x (fun z ↦ l (Q z v))) ∧
      (∀ v ∈ LinearMap.ker (S c), Q c v = v) ∧
      ∀ z, (∀ v, Q z v = 0) ∨ (Function.Surjective (S z) ∧ ∀ v, S z (Q z v) = 0) := by
  obtain ⟨s,hs⟩ := (S c).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  let A := fun z ↦ LinearMap.toMatrix' ((S z).comp s)
  have ha : ∀ i j, PolyOn x (fun z ↦ A z i j) := by
    intro i j
    simp only [A,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
    exact hS _ _
  let f := fun z v ↦ s ((A z).adjugate *ᵥ v)
  have he (z v) : S z (f z v) = (A z).det • v := by
    change (S z).comp s ((A z).adjugate *ᵥ v) = _
    have hr (w : Vec d) : (S z).comp s w = A z *ᵥ w := by
      simp only [← Matrix.toLin'_apply,A,toLin'_toMatrix']
    rw [hr,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  refine ⟨fun z v ↦ (A z).det • ((A z).det • v - f z (S z v)),?_,?_,?_⟩
  · intro v l
    have hp : PolyOn x (fun z ↦ l (f z (S z v))) := by
      apply poly_dual (f := fun z ↦ (A z).adjugate *ᵥ S z v) _ (l.comp s)
      intro i
      exact PolyOn.sum (f := fun z j ↦ (A z).adjugate i j * S z v j)
        fun j ↦ (PolyOn.adjugate ha i j).mul (hS _ _)
    simp only [map_smul,map_sub,smul_eq_mul]
    exact (PolyOn.det ha).mul (((PolyOn.det ha).mul (PolyOn.const _ _)).sub hp)
  · intro v hv
    simp [A,hs,f,LinearMap.mem_ker.mp hv]
  intro z
  by_cases hz : (A z).det = 0
  · exact Or.inl fun v ↦ by simp [hz]
  right
  constructor
  · exact fun v ↦ ⟨(A z).det⁻¹ • f z v,by rw [map_smul,he,inv_smul_smul₀ hz]⟩
  intro v
  rw [map_smul,map_sub,map_smul,he,sub_self,smul_zero]

end TerminalGeometry

end

end Rectangular

section SurjectiveOpen

/-!
# Restriction to the open locus of surjections

A fixed section at a limit gives a determinant that is one there.
Multiplying a polynomial by that determinant shows that restricting
to this open set does not lose the limit.
-/

noncomputable section
open HilbertModality Module MvPolynomial
namespace TerminalGeometry

variable {d e : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {b : Law d} {S : Set (Law d)}

theorem closure_nonzero (h : b ∈ lawClosure S) {f : Law d → ℂ}
    (hf : PolyOn lawCoordinates f) (hb : f b ≠ 0) :
    b ∈ lawClosure {z ∈ S | f z ≠ 0} := by
  obtain ⟨p,hp⟩ := hf
  apply mem_lawClosure.mpr
  intro u hu
  have hz : p * u ∈ equations S := by
    apply mem_equations.mpr
    intro z hz
    rw [eval_mul,← hp]
    by_cases he : f z = 0
    · rw [he,zero_mul]
    rw [mem_equations.mp hu _ ⟨hz,he⟩,mul_zero]
  have he := mem_lawClosure.mp h _ hz
  rw [eval_mul,← hp] at he
  exact (mul_eq_zero.mp he).resolve_left hb

theorem surjective_test (F : Law d → M →ₗ[ℂ] Vec e)
    (hf : ∀ w i, PolyOn lawCoordinates (fun z ↦ F z w i))
    (hb : Function.Surjective (F b)) :
    ∃ p : LawPoly d, eval (lawCoordinates b) p ≠ 0 ∧
      ∀ z, eval (lawCoordinates z) p ≠ 0 → Function.Surjective (F z) := by
  obtain ⟨s,hs⟩ := (F b).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  let A := fun z ↦ LinearMap.toMatrix' ((F z).comp s)
  have ha (i j) : PolyOn lawCoordinates (fun z ↦ A z i j) := by
    simp only [A,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
    exact hf _ _
  have hd : (A b).det ≠ 0 := by simp [A,hs]
  obtain ⟨p,hp⟩ := PolyOn.det ha
  refine ⟨p,by rwa [← hp],?_⟩
  intro z he w
  rw [← hp] at he
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (A z)).mpr (isUnit_iff_ne_zero.mpr he)) w
  rw [← Matrix.toLin'_apply] at hv
  exact ⟨s v,by simpa only [A,Matrix.toLin'_toMatrix',LinearMap.comp_apply] using hv⟩

end TerminalGeometry

end

end SurjectiveOpen

section LawCharts

/-!
# Polynomial lifts of maps on unmarked classes

A chart consists of a principal open in the law locus and a polynomial
rule for a law representing the prescribed output class there. A chart
at one representative gives charts at every point of its orbit.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Moduli

variable {H K : HF} {f : Classes H → Classes K}

structure LawChart (f : Classes H → Classes K) where
  test : LawPoly (radicalDim H)
  lift : Law (radicalDim H) → Law (radicalDim K)
  poly : ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (lift z) i)
  correct : ∀ a, ∀ z ∈ orbit a, eval (lawCoordinates z) test ≠ 0 → lift z ∈ orbit (f a)

def LocallyPolynomial (f : Classes H → Classes K) : Prop :=
  ∀ b : LawSpace H, ∃ C : LawChart f, b ∈ LawSpace.basic C.test

theorem locallyPolynomial_of_representatives
    (h : ∀ a, ∃ C : LawChart f, ∃ b ∈ orbit a, eval (lawCoordinates b) C.test ≠ 0) :
    LocallyPolynomial f := by
  intro x
  obtain ⟨C,b,hb,ht⟩ := h x.classOf
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm (law_in_orbit x.locus)) hb
  change ∀ u v, g (x.val u v) = b (g u) (g v) at hg
  have he : transport g x.val = b := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  have hp (p : LawPoly (radicalDim H)) :=
    PolyOn.eval (y := fun z ↦ lawCoordinates (transport g z)) (transport_poly g) p
  obtain ⟨p,heval⟩ := hp C.test
  dsimp only at heval
  refine ⟨⟨p,C.lift ∘ transport g,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨u,hu⟩ := C.poly i
    exact (hp u).congr fun z ↦ (hu _).symm
  · intro a z hz hn
    exact C.correct a _ (lawOrbit_trans hz (transport_mem g z)) (by rwa [heval])
  · change eval (lawCoordinates x.val) p ≠ 0
    rwa [← heval,he]

theorem closure_at_orbit {a : Classes H} {z} (hz : z ∈ orbit a)
    (S : Set (Classes H)) : a ∈ closure S ↔ z ∈ lawClosure (Presentation.laws S) := by
  let b : LawSpace H := ⟨z,orbit_subset a hz⟩
  have he : a = b.classOf := (eq_ofLaw_iff a b.locus).mpr hz
  exact (congrArg (· ∈ closure S) he).to_iff.trans (mem_closure S b)

theorem LocallyPolynomial.continuous (h : LocallyPolynomial f) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  apply isClosed_of_closure_subset
  intro a ha
  let b : LawSpace H := ⟨(rep a).val,(rep a).property⟩
  have hb : b.val ∈ orbit a := lawOrbit_refl _
  obtain ⟨C,hC⟩ := h b
  have ht : PolyOn lawCoordinates (fun z ↦ eval (lawCoordinates z) C.test) :=
    ⟨C.test,fun _ ↦ rfl⟩
  have hx := closure_nonzero ((closure_at_orbit hb _).mp ha) ht hC
  change f a ∈ S
  rw [← hS.closure_eq,closure_at_orbit (C.correct a _ hb hC)]
  apply map_closure C.lift C.poly _ hx
  rintro z ⟨hz,hu⟩
  obtain ⟨c,hc,ho⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨f c,hc,C.correct c z ho hu⟩

end TerminalGeometry.Moduli

end

end LawCharts

section QuotientComponents

/-! Irreducibility for open quotients with irreducible fibres. -/

noncomputable section
open HilbertModality Topology
namespace TerminalGeometry

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- For an open quotient with irreducible fibres, an arbitrary subset
of the quotient is irreducible exactly when its preimage is. -/
theorem irreducible_preimage (hq : IsQuotientMap f) (ho : IsOpenMap f)
    (hf : ∀ y, IsIrreducible (f ⁻¹' {y})) (S : Set Y) :
    IsIrreducible (f ⁻¹' S) ↔ IsIrreducible S := by
  constructor
  · intro h
    have he := h.image f hq.continuous.continuousOn
    rwa [Set.image_preimage_eq S hq.surjective] at he
  intro h
  refine ⟨h.1.preimage hq.surjective,?_⟩
  rintro U V hU hV ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  obtain ⟨y,hy,⟨c,hc,he⟩,d,hd,he'⟩ := h.2 _ _ (ho U hU) (ho V hV)
    ⟨f a,ha,a,ha',rfl⟩ ⟨f b,hb,b,hb',rfl⟩
  obtain ⟨x,(hx : f x = y),hu,hv⟩ := (hf y).2 _ _ hU hV ⟨c,he,hc⟩ ⟨d,he',hd⟩
  exact ⟨x,show f x ∈ S from hx.symm ▸ hy,hu,hv⟩

variable (hq : IsQuotientMap f) (ho : IsOpenMap f) (hf : ∀ y, IsIrreducible (f ⁻¹' {y}))

include hq ho hf in
theorem image_component {U : Set X} (h : U ∈ irreducibleComponents X) :
    f '' U ∈ irreducibleComponents Y := by
  refine ⟨h.1.image f hq.continuous.continuousOn,?_⟩
  intro V hv hi
  have he := h.2 ((irreducible_preimage hq ho hf V).mpr hv) (Set.image_subset_iff.mp hi)
  simpa only [Set.image_preimage_eq _ hq.surjective] using Set.image_mono (f := f) he

include hq ho hf in
theorem preimage_component {V : Set Y} (h : V ∈ irreducibleComponents Y) :
    f ⁻¹' V ∈ irreducibleComponents X := by
  refine ⟨(irreducible_preimage hq ho hf V).mpr h.1,?_⟩
  intro U hu hi
  have he := Set.image_mono (f := f) hi
  rw [Set.image_preimage_eq _ hq.surjective] at he
  exact Set.image_subset_iff.mp (h.2 (hu.image f hq.continuous.continuousOn) he)

def quotientComponents (f : X → Y) (hq : IsQuotientMap f) (ho : IsOpenMap f)
    (hf : ∀ y, IsIrreducible (f ⁻¹' {y})) :
    ↥(irreducibleComponents X) ≃ ↥(irreducibleComponents Y) where
  toFun U := ⟨f '' U.val,image_component hq ho hf U.property⟩
  invFun V := ⟨f ⁻¹' V.val,preimage_component hq ho hf V.property⟩
  left_inv U := Subtype.ext <| Set.Subset.antisymm
    (U.property.2 ((irreducible_preimage hq ho hf _).mpr (image_component hq ho hf U.property).1)
      (Set.subset_preimage_image f U.val)) (Set.subset_preimage_image _ _)
  right_inv _ := Subtype.ext (Set.image_preimage_eq _ hq.surjective)

end

namespace Moduli

variable {H : HF}

/-- No assumption on the cardinality of the class space. -/
def idealComponents (H : HF) : ↥(irreducibleComponents (Presentation.Space H)) ≃
    ↥(irreducibleComponents (Classes H)) :=
  quotientComponents _ (quotient_ideals H) (open_ideals H) Presentation.fiber_irreducible

theorem law_fiber (a : Classes H) : IsIrreducible (LawSpace.classOf ⁻¹' {a}) := by
  rw [LawSpace.irreducible,LawSpace.val_image,Presentation.laws_singleton]
  exact orbit_prime _

def lawComponents (H : HF) : ↥(irreducibleComponents (LawSpace H)) ≃
    ↥(irreducibleComponents (Classes H)) :=
  quotientComponents _ (quotient_laws H) (open_laws H) law_fiber

theorem class_irreducible {S : Set (Classes H)} (hs : S.Finite) :
    IsIrreducible S ↔ ∃ a, IsGreatest S a :=
  (irreducible_preimage (quotient_ideals H) (open_ideals H) Presentation.fiber_irreducible S).symm.trans
    (Presentation.irreducible_iff_greatest hs)

end Moduli
end TerminalGeometry

end

end QuotientComponents

section Noetherian

/-!
# Noetherian spaces of laws and classes

Every union of classes has finitely many irreducible components,
with the same components in both geometric models.
-/

noncomputable section
open HilbertModality TopologicalSpace Topology
namespace TerminalGeometry

namespace LawSpace

instance noetherian (H : HF) : NoetherianSpace (LawSpace H) := by
  let I : Opens (LawSpace H) → Ideal (LawPoly (radicalDim H)) :=
    fun U ↦ equations (val '' (U : Set (LawSpace H))ᶜ)
  have hm : StrictMono I := by
    intro U V h
    apply lt_of_le_not_ge (equations_anti (Set.image_mono (Set.compl_subset_compl.mpr h.le)))
    intro he
    apply h.not_ge
    apply Set.compl_subset_compl.mp
    intro b hb
    rw [← V.isOpen.isClosed_compl.closure_eq,mem_closure]
    exact subset_lawClosure_iff.mpr he (Set.mem_image_of_mem val hb)
  letI : WellFoundedGT (Ideal (LawPoly (radicalDim H))) :=
    IsNoetherian.wellFoundedGT inferInstance
  exact hm.wellFoundedGT

end LawSpace

namespace Moduli

scoped instance noetherian (H : HF) : NoetherianSpace (Classes H) :=
  noetherianSpace_of_surjective _ (quotient_laws H).continuous (LawSpace.surjective H)

theorem components_finite {H : HF} (S : Set (Classes H)) :
    (irreducibleComponents S).Finite :=
  NoetherianSpace.finite_irreducibleComponents

end Moduli

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem irreducible_image_iff (hf : IsInducing f) (U : Set X) :
    IsIrreducible (f '' U) ↔ IsIrreducible U := by
  refine ⟨fun h ↦ ⟨Set.image_nonempty.mp h.1,?_⟩,fun h ↦ h.image f hf.continuous.continuousOn⟩
  rintro A B hA hB ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  obtain ⟨A,hU,rfl⟩ := hf.isOpen_iff.mp hA
  obtain ⟨B,hV,rfl⟩ := hf.isOpen_iff.mp hB
  obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := h.2 _ _ hU hV
    ⟨_,Set.mem_image_of_mem _ ha,ha'⟩ ⟨_,Set.mem_image_of_mem _ hb,hb'⟩
  exact ⟨z,hz,hz'⟩

omit [TopologicalSpace Y] in
theorem restriction_fiber (hf : ∀ y, IsIrreducible (f ⁻¹' {y}))
    (S : Set Y) (y : S) : IsIrreducible (S.restrictPreimage f ⁻¹' {y}) := by
  rw [← irreducible_image_iff IsInducing.subtypeVal]
  have he : Subtype.val '' (S.restrictPreimage f ⁻¹' {y}) = f ⁻¹' {y.val} := by
    ext x
    constructor
    · rintro ⟨u,(h : S.restrictPreimage f u = y),rfl⟩
      exact congrArg Subtype.val h
    intro h
    exact ⟨⟨x,show f x ∈ S from (show f x = y.val from h).symm ▸ y.property⟩,
      Subtype.ext h,rfl⟩
  rw [he]
  exact hf _

def subsetComponents (hq : IsQuotientMap f) (ho : IsOpenMap f)
    (hf : ∀ y, IsIrreducible (f ⁻¹' {y})) (S : Set Y) :
    ↥(irreducibleComponents (f ⁻¹' S)) ≃ ↥(irreducibleComponents S) :=
  quotientComponents (S.restrictPreimage f)
    ((ho.restrictPreimage S).isQuotientMap hq.continuous.restrictPreimage
      (S.restrictPreimage_surjective hq.surjective))
    (ho.restrictPreimage S) (restriction_fiber hf S)

end

namespace Moduli

variable {H : HF}

def lawSubsetComponents (S : Set (Classes H)) :
    ↥(irreducibleComponents (LawSpace.classOf ⁻¹' S)) ≃ ↥(irreducibleComponents S) :=
  subsetComponents (quotient_laws H) (open_laws H) law_fiber S

def idealSubsetComponents (S : Set (Classes H)) :
    ↥(irreducibleComponents (Presentation.classOf ⁻¹' S)) ≃ ↥(irreducibleComponents S) :=
  subsetComponents (quotient_ideals H) (open_ideals H) Presentation.fiber_irreducible S

theorem law_components_finite (S : Set (Classes H)) :
    (irreducibleComponents (LawSpace.classOf ⁻¹' S)).Finite := by
  letI := (components_finite S).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (lawSubsetComponents S).symm)

theorem ideal_components_finite (S : Set (Classes H)) :
    (irreducibleComponents (Presentation.classOf ⁻¹' S)).Finite := by
  letI := (components_finite S).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (idealSubsetComponents S).symm)

end Moduli

end TerminalGeometry

end

end Noetherian

section LawPatches

/-!
# A chart of full dimension

Quasi-compactness gives a finite cover by principal opens. Refining it
by the finitely many orbit dimensions gives a single patch of full
dimension lying in a single stratum. No genericity assumption is needed.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Moduli

variable {H K : HF} {f : Classes H → Classes K} {S : Set (Classes H)}

namespace LawChart

variable (C : LawChart f)

def patch (S : Set (Classes H)) : Set (LawIndex (radicalDim H) → ℂ) :=
  (lawCoordinates '' Presentation.laws S) \ {x | eval x C.test = 0}

theorem constructible (hs : Constructible S) : ConstructibleSet (C.patch S) := by
  exact ConstructibleSet.diff hs (algebraic_equation
    (f := fun x ↦ eval x C.test) ⟨C.test,fun _ ↦ rfl⟩ (PolyOn.const id 0)).constructible

def relation : Fibers.Relation (LawIndex (radicalDim H)) (LawIndex (radicalDim K)) :=
  fun x ↦ FamilyComparison.orbit _ (lawCoordinates (C.lift (lawOfCoordinates x)))

theorem relation_def : ConstructibleSet (Fibers.graph C.relation) := by
  choose p hp using C.poly
  have he (x : LawIndex (radicalDim H) → ℂ) :
      lawCoordinates (C.lift (lawOfCoordinates x)) = fun i ↦ eval x (p i) := by
    funext i
    simpa only [lawCoordinates_lawOfCoordinates] using hp i (lawOfCoordinates x)
  have hr : C.relation = fun x ↦ FamilyComparison.orbit _ (fun i ↦ eval x (p i)) := by
    funext x
    rw [relation,he]
  rw [hr]
  exact FamilyComparison.pullback_def p

theorem relation_eq {x} (hx : x ∈ C.patch S) :
    ∃ a ∈ S, x ∈ lawCoordinates '' orbit a ∧
      C.relation x = lawCoordinates '' orbit (f a) := by
  obtain ⟨⟨z,hz,rfl⟩,ht⟩ := hx
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  refine ⟨a,ha,⟨z,ho,rfl⟩,?_⟩
  rw [relation,lawOfCoordinates_lawCoordinates,FamilyComparison.orbit_coord,
    lawOrbit_eq (C.correct a z ho ht)]
  rfl

end LawChart

theorem laws_nonempty (hs : S.Nonempty) : (Presentation.laws S).Nonempty := by
  obtain ⟨a,ha⟩ := hs
  exact ⟨_,orbit_in_laws ha (lawOrbit_refl _)⟩

theorem LocallyPolynomial.full_patch (h : LocallyPolynomial f) (hs : S.Nonempty) :
    ∃ (C : LawChart f) (j : ℕ),
      lawDim (Presentation.laws S) ≤ affineDim (C.patch (S ∩ stratum H j)) := by
  classical
  choose C hC using h
  let U := fun z : LawSpace H ↦ LawSpace.basic (H := H) (C z).test
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ ↦ LawSpace.basic_open _)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z,hC z⟩)
  let D := Set.range (orbitDimension (H := H))
  letI : Finite D := (dimensions_finite H).to_subtype
  let P := fun i : ↥t × ↥D ↦ (C i.1.val).patch (S ∩ stratum H i.2.val)
  have cover (x) (hx : x ∈ lawCoordinates '' Presentation.laws S) : ∃ i, x ∈ P i := by
    obtain ⟨z,hz,rfl⟩ := hx
    let b : LawSpace H := ⟨z,Presentation.laws_subset S hz⟩
    obtain ⟨c,hc,hb⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ b))
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
    refine ⟨(⟨c,hc⟩,⟨orbitDimension a,a,rfl⟩),⟨z,?_,rfl⟩,hb⟩
    exact Set.mem_iUnion₂.mpr ⟨a,⟨ha,rfl⟩,ho⟩
  obtain ⟨i,hi⟩ := Fibers.max_cover ((laws_nonempty hs).image _) P cover
  exact ⟨C i.1.val,i.2.val,hi⟩

end TerminalGeometry.Moduli

end

end LawPatches

section ConstructibleLocus

/-! Constructibility of locally closed sets in the unmarked quotient. -/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Moduli

variable {H : HF} {S T : Set (Classes H)}

theorem laws_mono (h : S ⊆ T) : Presentation.laws S ⊆ Presentation.laws T := by
  intro b hb
  obtain ⟨a,ha,he⟩ := Set.mem_iUnion₂.mp hb
  exact orbit_in_laws (h ha) he

theorem Constructible.diff (hs : Constructible S) (ht : Constructible T) :
    Constructible (S \ T) := by
  have he : Presentation.laws (S \ T) = Presentation.laws S \ Presentation.laws T := by
    ext b
    by_cases h : b ∈ X H
    · let c : Locus H := ⟨b,h⟩
      exact (Presentation.mem_laws _ c).trans (and_congr
        (Presentation.mem_laws S c).symm (not_congr (Presentation.mem_laws T c).symm))
    exact iff_of_false (fun hb ↦ h (Presentation.laws_subset _ hb))
      (fun hb ↦ h (Presentation.laws_subset _ hb.1))
  rw [Constructible,he,Set.image_diff lawCoordinates_injective]
  exact ConstructibleSet.diff hs ht

theorem constructible_closed (h : IsClosed S) : Constructible S := by
  have he : lawCoordinates '' Presentation.laws S =
      (lawCoordinates '' X H) ∩ zeroLocus (equations (Presentation.laws S)) := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨_,Presentation.laws_subset _ hb,rfl⟩,subset_lawClosure _ hb⟩
    rintro ⟨⟨b,hb,rfl⟩,hu⟩
    let c : LawSpace H := ⟨b,hb⟩
    have hc : c.classOf ∈ closure S := (mem_closure S c).mpr hu
    exact ⟨b,(Presentation.mem_laws _ c.locus).mpr (h.closure_eq ▸ hc),rfl⟩
  rw [Constructible,he]
  exact (constructible_X H).inter (algebraic_zeroLocus _).constructible

theorem constructible_locallyClosed (h : IsLocallyClosed S) : Constructible S := by
  obtain ⟨U,V,ho,hc,rfl⟩ := h
  rw [Set.inter_comm,← compl_compl U,← Set.diff_eq]
  exact (constructible_closed hc).diff (constructible_closed ho.isClosed_compl)

end TerminalGeometry.Moduli

end

end ConstructibleLocus

section ChartDimensions

/-!
# Dimension comparison on an orbit stratum

The forward fiber is the entire orbit of the new law. Since the map
is injective on classes, each reverse fiber is contained in a single
orbit of the original action. Apply the companion's parameter bound.
-/

noncomputable section
open HilbertModality Fibers
namespace TerminalGeometry.Moduli

variable {H K : HF} {f : Classes H → Classes K} {S : Set (Classes H)}
  {j k c c' : ℕ}

theorem class_eq_of_common_coord {a b : Classes H} {y : LawIndex (radicalDim H) → ℂ}
    (ha : y ∈ lawCoordinates '' orbit a) (hb : y ∈ lawCoordinates '' orbit b) : a = b := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨w,hw,he⟩ := hb
  obtain rfl := lawCoordinates_injective he
  have h := (ofLaw_eq_iff (rep a) (rep b)).mpr (lawOrbit_trans hz (lawOrbit_symm hw))
  simpa only [ofLaw_rep] using h

theorem LawChart.reverse_bound (C : LawChart f) (hi : Function.Injective f)
    (hs : S ⊆ stratum H j) (y : LawIndex (radicalDim K) → ℂ) :
    affineDim (reverse C.relation (C.patch S) y) ≤ natDim j := by
  rcases Set.eq_empty_or_nonempty (reverse C.relation (C.patch S) y) with he|⟨x,hx,hy⟩
  · rw [he,affineDim_empty];exact bot_le
  obtain ⟨a,ha,_,hr⟩ := C.relation_eq hx
  rw [hr] at hy
  have he : lawDim (orbit a) = natDim j := (orbitDimension_spec a).trans (congrArg natDim (hs ha))
  rw [← he]
  apply affineDim_mono
  rintro z ⟨hz,hm⟩
  obtain ⟨b,_,hb,ht⟩ := C.relation_eq hz
  rw [ht] at hm
  exact hi (class_eq_of_common_coord hm hy) ▸ hb

theorem LawChart.compare (C : LawChart f) (hi : Function.Injective f)
    (hs : Constructible S) (hj : S ⊆ stratum H j) (hk : Set.MapsTo f S (stratum K k))
    {m : ℕ} (hm : natDim (m+j) ≤ affineDim (C.patch S)) :
    natDim (k+m) ≤ lawDim (Presentation.laws (f '' S)) := by
  apply parameter_bound C.relation_def (C.constructible hs) hm
  · intro x hx
    obtain ⟨a,ha,_,he⟩ := C.relation_eq hx
    rw [he]
    exact Set.image_mono (orbit_in_laws (Set.mem_image_of_mem f ha))
  · intro x hx
    obtain ⟨a,ha,_,he⟩ := C.relation_eq hx
    rw [he]
    exact (orbitDimension_spec (f a)).trans (congrArg natDim (hk ha))
  exact fun y _ ↦ C.reverse_bound hi hj y

theorem LocallyPolynomial.compare_constructible (hf : LocallyPolynomial f)
    (hi : Function.Injective f) (hshift : ∀ a, orbitDimension (f a) + c = orbitDimension a + c')
    (hs : Constructible S) (hne : S.Nonempty) :
    lawDim (Presentation.laws S) + natDim c' ≤ lawDim (Presentation.laws (f '' S)) + natDim c := by
  obtain ⟨C,j,hj⟩ := hf.full_patch hne
  obtain ⟨d,hd⟩ := lawDim_eq_nat (laws_nonempty hne)
  rw [hd] at hj ⊢
  obtain ⟨x,hx⟩ := nonempty_of_dim hj
  obtain ⟨a,⟨ha,haj⟩,_,_⟩ := C.relation_eq hx
  change orbitDimension a = j at haj
  have hjd : j ≤ d := by
    have h := lawDim_mono (orbit_in_laws ha)
    rw [orbitDimension_spec,haj,hd] at h
    exact natDim_le_natDim.mp h
  have ht : Set.MapsTo f (S ∩ stratum H j) (stratum K (orbitDimension (f a))) := by
    rintro b ⟨_,hb⟩
    change orbitDimension b = j at hb
    change orbitDimension (f b) = _
    have := hshift a
    have := hshift b
    omega
  have he := C.compare hi (hs.inter (constructible_stratum H j)) Set.inter_subset_right ht
    (m := d-j) (by rwa [Nat.sub_add_cancel hjd])
  have hu := he.trans (lawDim_mono (laws_mono (Set.image_mono Set.inter_subset_left)))
  have ha' := hshift a
  rw [← natDim_add,show d+c' = orbitDimension (f a)+(d-j)+c by omega,natDim_add]
  exact add_le_add hu le_rfl

theorem lawDim_closure_classes (S : Set (Classes H)) :
    lawDim (Presentation.laws (closure S)) = lawDim (Presentation.laws S) := by
  apply le_antisymm _ (lawDim_mono (laws_mono subset_closure))
  apply le_trans _ (lawDim_closure _).le
  apply lawDim_mono
  intro z hz
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  exact (closure_at_orbit ho S).mp ha

/-- A uniform shift of orbit dimensions gives a one-sided shift for
the dimensions of arbitrary families of classes. -/
theorem LocallyPolynomial.compare (hf : LocallyPolynomial f) (hi : Function.Injective f)
    (hshift : ∀ a, orbitDimension (f a) + c = orbitDimension a + c')
    (S : Set (Classes H)) :
    lawDim (Presentation.laws S) + natDim c' ≤ lawDim (Presentation.laws (f '' S)) + natDim c := by
  rcases Set.eq_empty_or_nonempty S with rfl|hne
  · simp [lawDim,Presentation.laws]
  have hs := hf.compare_constructible hi hshift (constructible_closed isClosed_closure)
    (hne.mono subset_closure)
  rw [lawDim_closure_classes S] at hs
  have hm : Set.MapsTo f S (f '' S) := fun _ h ↦ Set.mem_image_of_mem f h
  have ht := lawDim_mono (laws_mono (hm.closure hf.continuous).image_subset)
  rw [lawDim_closure_classes] at ht
  exact hs.trans (add_le_add ht le_rfl)

theorem LocallyPolynomial.modality (hf : LocallyPolynomial f) (hi : Function.Injective f)
    (hshift : ∀ a, orbitDimension (f a) + c = orbitDimension a + c')
    {r : ℕ} (h : ModalityAtLeast H r) : ModalityAtLeast K r := by
  obtain ⟨j,⟨b,hb⟩,hd⟩ := h
  rw [← laws_stratum] at hb hd
  obtain ⟨a,ha,_⟩ := Set.mem_iUnion₂.mp hb
  change orbitDimension a = j at ha
  let k := orbitDimension (f a)
  have hk : k + c = j + c' := ha ▸ hshift a
  have ht : f '' stratum H j ⊆ stratum K k := by
    rintro _ ⟨x,hx,rfl⟩
    change orbitDimension x = j at hx
    change orbitDimension (f x) = k
    have := hshift x
    omega
  refine ⟨k,?_,?_⟩
  · rw [← laws_stratum]
    exact laws_nonempty ⟨f a,rfl⟩
  have hl := (add_le_add hd (le_refl (natDim c'))).trans
    ((hf.compare hi hshift (stratum H j)).trans
      (add_le_add (lawDim_mono (laws_mono ht)) le_rfl))
  rw [← natDim_add,show j+r+c' = k+r+c by omega,laws_stratum] at hl
  exact cancel_dim hl

end TerminalGeometry.Moduli

end

end ChartDimensions

section FamilyDimensions

/-!
# Dimensions under a bijection of classes with local polynomial lifts

The fixed offset between the dimensions of laws and presentations is
(d − n)d. Preservation of presentation-orbit dimensions thus implies
preservation of dimensions of all unions of presentation orbits.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {H K : HF}

theorem add_natDim_injective (m : ℕ) : Function.Injective (fun x : Dim ↦ x + natDim m) := by
  intro x y
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe
  · exact fun _ ↦ rfl
  · simp [natDim,← WithBot.coe_add]
  · simp [natDim,← WithBot.coe_add]
  · simp only [natDim,← WithBot.coe_add,WithBot.coe_eq_coe]
    exact fun h ↦ ENat.add_left_injective_of_ne_top (ENat.coe_ne_top m) h

namespace Presentation

def offset (H : HF) := (radicalDim H - embDim H) * radicalDim H

theorem offset_eq (H : HF) :
    offset H + embDim H * radicalDim H = (radicalDim H)^2 := by
  have hn : embDim H ≤ radicalDim H := by
    match H with
    | [] | [_] => exact le_rfl
    | _::n::L => exact Nat.le_add_right n L.sum
  rw [offset,← Nat.add_mul,Nat.sub_add_cancel hn,sq]

theorem orbit_shift (a : Classes H) :
    orbitDimension a = fiberDimension a + offset H := by
  apply Nat.add_right_cancel (m := embDim H * radicalDim H)
  rw [shift,add_assoc,offset_eq]

def familyDimension (S : Set (Classes H)) : Dim := idealDim H (Space.J '' (classOf ⁻¹' S))

theorem family_shift (S : Set (Classes H)) :
    lawDim (laws S) = familyDimension S + natDim (offset H) := by
  apply add_natDim_injective (embDim H * radicalDim H)
  dsimp only
  rw [dimension,add_assoc,← natDim_add,offset_eq]
  rfl

end Presentation

namespace Moduli
open Presentation

variable (e : Classes H ≃ Classes K)

theorem orbit_shift_of_fibers (he : ∀ a, fiberDimension (e a) = fiberDimension a)
    (a : Classes H) : orbitDimension (e a) + offset H = orbitDimension a + offset K := by
  rw [orbit_shift,orbit_shift,he,add_right_comm]

theorem law_family_shift (hf : LocallyPolynomial e) (hg : LocallyPolynomial e.symm)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) (S : Set (Classes H)) :
    lawDim (laws S) + natDim (offset K) = lawDim (laws (e '' S)) + natDim (offset H) := by
  apply le_antisymm (hf.compare e.injective (orbit_shift_of_fibers e he) S)
  have hb (b) : fiberDimension (e.symm b) = fiberDimension b :=
    (he _).symm.trans (congrArg fiberDimension (e.apply_symm_apply b))
  have h := hg.compare e.symm.injective (orbit_shift_of_fibers e.symm hb) (e '' S)
  rwa [Set.image_image,show (fun a ↦ e.symm (e a)) = id from funext e.symm_apply_apply,
    Set.image_id] at h

theorem family_dimension_eq (hf : LocallyPolynomial e) (hg : LocallyPolynomial e.symm)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) (S : Set (Classes H)) :
    familyDimension (e '' S) = familyDimension S := by
  have h := law_family_shift e hf hg he S
  rw [family_shift,family_shift,add_right_comm] at h
  exact (add_natDim_injective _ (add_natDim_injective _ h)).symm

theorem modality_iff (hf : LocallyPolynomial e) (hg : LocallyPolynomial e.symm)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) (k : ℕ) :
    ModalityAtLeast H k ↔ ModalityAtLeast K k := by
  have hb (b) : fiberDimension (e.symm b) = fiberDimension b :=
    (he _).symm.trans (congrArg fiberDimension (e.apply_symm_apply b))
  exact ⟨hf.modality e.injective (orbit_shift_of_fibers e he),
    hg.modality e.symm.injective (orbit_shift_of_fibers e.symm hb)⟩

end Moduli
end TerminalGeometry

end

end FamilyDimensions

section FiberThresholds

/-!
# Reading modality directly from the unmarked classes

The comparison between presentations and laws is the companion
project's presentationThresholds theorem.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF}

theorem fiber_image (a : Space H) :
    Space.J '' fiber (classOf a) = idealOrbit H a.J := by
  ext I
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (mem_fiber_iff b a).mp hb
  intro hI
  exact ⟨⟨I,idealOrbit_subset_Y a.mem hI⟩,(mem_fiber_iff _ a).mpr hI,rfl⟩

def levelSet (H : HF) (j : ℕ) : Set (Classes H) := {a | fiberDimension a = j}

theorem level_image (H : HF) (j : ℕ) :
    Space.J '' (classOf ⁻¹' levelSet H j) = Ystratum H j := by
  have he (a : Space H) :
      a ∈ classOf ⁻¹' levelSet H j ↔ idealDim H (idealOrbit H a.J) = natDim j := by
    change fiberDimension (classOf a) = j ↔ _
    rw [← fiber_image,fiberDimension_spec,natDim_injective.eq_iff]
  ext I
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.mem,(he a).mp ha⟩
  rintro ⟨hI,hj⟩
  exact ⟨⟨I,hI⟩,(he _).mpr hj,rfl⟩

theorem modality_levels (H : HF) (r : ℕ) :
    ModalityAtLeast H r ↔ ∃ j, (levelSet H j).Nonempty ∧
      natDim (j+r) ≤ familyDimension (levelSet H j) := by
  rw [presentationThresholds,PresentationAtLeast]
  refine exists_congr fun j ↦ ?_
  rw [← level_image,Set.image_nonempty,familyDimension]
  apply and_congr_left'
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨classOf a,ha⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := classOf_surjective H x
  exact ⟨a,hx⟩


theorem family_singleton (a : Classes H) :
    familyDimension {a} = natDim (fiberDimension a) :=
  fiberDimension_spec a

variable {K : HF} (e : Classes H ≃ Classes K)
  (he : ∀ S, familyDimension (e '' S) = familyDimension S)

include he

theorem fiber_of_families (a : Classes H) : fiberDimension (e a) = fiberDimension a := by
  have h := he {a}
  rw [Set.image_singleton,family_singleton,family_singleton] at h
  exact natDim_injective h

theorem level_of_families (j : ℕ) : e '' levelSet H j = levelSet K j := by
  ext y
  obtain ⟨a,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change fiberDimension a = j ↔ fiberDimension (e a) = j
  rw [fiber_of_families e he]

theorem modality_of_families (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast K r := by
  rw [modality_levels,modality_levels]
  refine exists_congr fun j ↦ ?_
  rw [← level_of_families e he,Set.image_nonempty,he]

end TerminalGeometry.Presentation

end

end FiberThresholds

section LevelDimension

/-!
# A level of full presentation dimension in any nonempty family
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF} {S : Set (Classes H)}

theorem finite_levels (H : HF) : (Set.range (fiberDimension (H := H))).Finite := by
  refine ((Moduli.dimensions_finite H).image (· - offset H)).subset ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨_,Set.mem_range_self a,by simp only [orbit_shift,Nat.add_sub_cancel]⟩

theorem full_level (hs : S.Nonempty) :
    ∃ a ∈ S, familyDimension (S ∩ levelSet H (fiberDimension a)) = familyDimension S := by
  let D := fiberDimension '' S
  letI : Finite D := ((finite_levels H).subset (Set.image_subset_range _ _)).to_subtype
  let f (j : ↥D) := lawCoordinates '' laws (S ∩ levelSet H j.val)
  have hc (x) (hx : x ∈ lawCoordinates '' laws S) : ∃ j, x ∈ f j := by
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨⟨_,Set.mem_image_of_mem fiberDimension ha⟩,z,
      Set.mem_iUnion₂.mpr ⟨a,⟨ha,rfl⟩,ho⟩,rfl⟩
  obtain ⟨⟨_,a,ha,rfl⟩,he⟩ := Fibers.max_cover ((Moduli.laws_nonempty hs).image _) f hc
  refine ⟨a,ha,add_natDim_injective (offset H) ?_⟩
  dsimp only
  rw [← family_shift,← family_shift]
  exact le_antisymm (lawDim_mono (Moduli.laws_mono Set.inter_subset_left)) he

theorem modality_of_family (hs : S.Nonempty) {m : ℕ}
    (h : ∀ a ∈ S, natDim (fiberDimension a + m) ≤ familyDimension S) :
    ModalityAtLeast H m := by
  obtain ⟨a,ha,he⟩ := full_level hs
  refine (modality_levels H m).mpr ⟨_,⟨a,rfl⟩,?_⟩
  refine (h a ha).trans (he.ge.trans ?_)
  exact idealDim_mono (Set.image_mono (Set.preimage_mono Set.inter_subset_right))

end TerminalGeometry.Presentation

end

end LevelDimension

section RankConditions

/-!
# The infinitesimal rank conditions are algebraic on all bilinear laws
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

variable {d : ℕ}

theorem rank_condition {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Law d → U →ₗ[ℂ] V)
    (hp : ∀ u (L : Dual ℂ V), PolyOn lawCoordinates (fun b ↦ L (f b u))) (m : ℕ) :
    AlgebraicSet {z | finrank ℂ (LinearMap.range (f (lawOfCoordinates z))) < m} := by
  let e := (finBasis ℂ V).equivFun
  let g (z : LawIndex d → ℂ) := e.toLinearMap.comp (f (lawOfCoordinates z))
  have hg (u i) : PolyOn id (fun z ↦ g z u i) := by
    obtain ⟨p,he⟩ := hp u ((LinearMap.proj i).comp e.toLinearMap)
    refine ⟨p,fun z ↦ ?_⟩
    simpa only [lawCoordinates_lawOfCoordinates] using he (lawOfCoordinates z)
  have ht := HilbertModality.LawSpace.algebraic_rank_lt (u := fun z u ↦ g z u) hg m
  have he (z) : finrank ℂ (Submodule.span ℂ (Set.range fun u ↦ g z u)) =
      finrank ℂ (LinearMap.range (f (lawOfCoordinates z))) := by
    have hr : (Set.range fun u ↦ g z u) = (LinearMap.range (g z) : Set _) := by
      ext w
      exact (LinearMap.mem_range).symm
    rw [hr,Submodule.span_eq]
    dsimp only [g]
    rw [LinearMap.range_comp,e.finrank_map_eq]
  simp only [he] at ht
  exact ht

def leibnizAt (T : OrbitParam.Endom d) : Law d →ₗ[ℂ] Law d where
  toFun b := leibniz b T
  map_add' a b := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [leibniz_apply,LinearMap.add_apply,map_add]
    abel
  map_smul' c a := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [leibniz_apply,LinearMap.smul_apply,map_smul,smul_sub,RingHom.id_apply]

theorem algebraic_orbit_rank (d m : ℕ) :
    AlgebraicSet {z : LawIndex d → ℂ |
      finrank ℂ (LinearMap.range (leibniz (lawOfCoordinates z))) < m} := by
  apply rank_condition (d := d) (U := OrbitParam.Endom d) (V := Law d) leibniz
  intro T L
  exact (law_linear (d := d) (L.comp (leibnizAt T))).congr fun _ ↦ rfl

end TerminalGeometry

end

end RankConditions

section OrbitOpen

/-!
# Upper semicontinuity of automorphism dimensions

Work in the quotient topology on the actual unmarked classes. There
is no restriction on the Hilbert function or the number of classes.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Moduli

variable {H : HF}

theorem algebraic_test {S : Set (Classes H)} {T : Set (LawIndex (radicalDim H) → ℂ)}
    (ht : AlgebraicSet T) (he : ∀ a b, b ∈ orbit a → (a ∈ S ↔ lawCoordinates b ∈ T)) :
    IsClosed S := by
  apply isClosed_of_closure_subset
  intro a ha
  let b : LawSpace H := ⟨(rep a).val,(rep a).property⟩
  have h : b.val ∈ lawClosure (laws S) := (mem_closure S b).mp
    (show ofLaw (rep a) ∈ closure S by rwa [ofLaw_rep])
  apply (he a _ (lawOrbit_refl _)).mpr
  apply (show MvPolynomial.zeroLocus (MvPolynomial.vanishingIdeal T) ⊆ T from ht.ge)
  apply MvPolynomial.mem_zeroLocus_iff.mpr
  intro p hp
  apply mem_lawClosure.mp h p
  apply mem_equations.mpr
  intro w hw
  obtain ⟨a',ha',ho⟩ := Set.mem_iUnion₂.mp hw
  exact MvPolynomial.mem_vanishingIdeal_iff.mp hp _ ((he _ _ ho).mp ha')

theorem closed_orbit_lt (H : HF) (m : ℕ) :
    IsClosed {a : Classes H | orbitDimension a < m} := by
  apply algebraic_test (algebraic_orbit_rank _ m)
  intro a b hb
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates,law_rank_at _ _ hb]

theorem open_orbit_ge (H : HF) (m : ℕ) :
    IsOpen {a : Classes H | m ≤ orbitDimension a} := by
  simpa only [Set.compl_setOf,not_lt] using (closed_orbit_lt H m).isOpen_compl

theorem open_fiber_ge (H : HF) (m : ℕ) :
    IsOpen {a : Classes H | m ≤ fiberDimension a} := by
  simpa only [orbit_shift,add_le_add_iff_right] using open_orbit_ge H (m + offset H)

theorem open_aut_le (H : HF) (m : ℕ) :
    IsOpen {a : Classes H | derivations a ≤ m} := by
  have he (a : Classes H) : derivations a ≤ m ↔ (radicalDim H)^2-m ≤ orbitDimension a := by
    have ht : orbitDimension a + derivations a = (radicalDim H)^2 :=
      (class_dimensions _ _ (lawOrbit_refl _)).1
    omega
  simp only [he]
  exact open_orbit_ge H _

end TerminalGeometry.Moduli

end

end OrbitOpen

section ClosureDimensions

/-! Relative closure preserves dimensions, also for nonconstructible families. -/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {H : HF}

theorem orbitClosure_dim (a : Classes H) :
    lawDim (orbitClosure a) = natDim (orbitDimension a) := by
  rw [← orbitDimension_spec]
  exact le_antisymm ((lawDim_mono (Set.inter_subset_right (s := X H))).trans_eq
    (lawDim_closure _)) (lawDim_mono (orbit_subset_own_closure a))

namespace Presentation

theorem familyDimension_closure (S : Set (Classes H)) :
    familyDimension (closure S) = familyDimension S := by
  apply add_natDim_injective (offset H)
  exact (family_shift _).symm.trans ((Moduli.lawDim_closure_classes S).trans (family_shift _))

theorem closure_idealDim (S : Set (Classes H)) :
    idealDim H (Space.J '' closure (classOf ⁻¹' S)) =
      idealDim H (Space.J '' (classOf ⁻¹' S)) := by
  rw [← Moduli.closure_ideals]
  exact familyDimension_closure S

theorem closure_fiber_dim (a : Classes H) :
    idealDim H (Space.J '' closure (fiber a)) = natDim (fiberDimension a) :=
  (closure_idealDim {a}).trans (fiberDimension_spec _)

end Presentation
end TerminalGeometry

end

end ClosureDimensions

section TopLevel

/-!
# The open set of classes of maximal orbit dimension

For an irreducible locus the stratum of largest orbits is dense,
of full dimension. Each of its classes is maximal in the order.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF}

def maxFiber (H : HF) := sSup (Set.range (fiberDimension (H := H)))
def topLevel (H : HF) := levelSet H (maxFiber H)

theorem le_maxFiber (a : Classes H) : fiberDimension a ≤ maxFiber H :=
  le_csSup (finite_levels H).bddAbove (Set.mem_range_self a)

theorem topLevel_nonempty (h : Nonempty (Classes H)) : (topLevel H).Nonempty := by
  have hs : (Set.range (fiberDimension (H := H))).Nonempty := ⟨_,Set.mem_range_self h.some⟩
  exact hs.csSup_mem (finite_levels H)

theorem topLevel_open (H : HF) : IsOpen (topLevel H) := by
  have he : topLevel H = {a : Classes H | maxFiber H ≤ fiberDimension a} := by
    ext a
    exact ⟨fun ha ↦ (show fiberDimension a = _ from ha).ge,
      fun ha ↦ le_antisymm (le_maxFiber a) ha⟩
  rw [he]
  exact Moduli.open_fiber_ge H _

theorem topLevel_maximal {a : Classes H} (ha : a ∈ topLevel H) : IsMax a := by
  intro b hb
  by_contra hn
  have ht := fiberDimension_strictMono H (lt_of_le_not_ge hb hn)
  exact ht.not_ge ((le_maxFiber b).trans_eq (show fiberDimension a = _ from ha).symm)

theorem topLevel_eq (H : HF) :
    topLevel H = Moduli.stratum H (maxFiber H + offset H) := by
  ext a
  change fiberDimension a = maxFiber H ↔ orbitDimension a = maxFiber H + offset H
  rw [orbit_shift,add_left_inj]

theorem topLevel_dense (hi : IsIrreducible (Set.univ : Set (Classes H))) :
    Dense (topLevel H) := by
  letI : IrreducibleSpace (Classes H) := (irreducibleSpace_def _).mpr hi
  exact (topLevel_open _).dense (topLevel_nonempty ⟨hi.1.choose⟩)

theorem topLevel_full (hi : IsIrreducible (Set.univ : Set (Classes H))) :
    familyDimension (topLevel H) = familyDimension (Set.univ : Set (Classes H)) := by
  rw [← familyDimension_closure,(topLevel_dense hi).closure_eq]

theorem topLevel_dim (hi : IsIrreducible (Set.univ : Set (Classes H))) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d) :
    lawDim (Xstratum H (maxFiber H + offset H)) = natDim (d + offset H) := by
  rw [← Moduli.laws_stratum,← topLevel_eq,family_shift,topLevel_full hi,hd,natDim_add]

theorem maxFiber_bound (hn : Nonempty (Classes H)) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d) :
    maxFiber H ≤ d := by
  obtain ⟨a,ha⟩ := topLevel_nonempty hn
  rw [← show fiberDimension a = maxFiber H from ha,← natDim_le_natDim,← hd,← family_singleton]
  exact idealDim_mono (Set.image_mono (Set.preimage_mono (Set.subset_univ _)))

theorem defect_bound (hn : Nonempty (Classes H)) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d) :
    ModalityAtLeast H (d - maxFiber H) := by
  apply modality_of_family (S := Set.univ) ⟨hn.some,Set.mem_univ _⟩
  intro a _
  rw [hd,natDim_le_natDim]
  exact (Nat.add_le_add_right (le_maxFiber a) _).trans_eq
    (Nat.add_sub_of_le (maxFiber_bound hn hd))

end TerminalGeometry.Presentation

end

end TopLevel

section ExtremeStrata

/-!
# The largest and smallest infinite strata

A fixed algebra length bounds orbit dimensions. Above the largest
infinite stratum there are only finitely many classes. Thus continuum
many classes can have the same strict upper set. Dually for lower sets.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry.Moduli

variable {H : HF}

/-- Choose the first or last infinite stratum of an arbitrary subset.
The order is specified by the function f, e.g. id or OrderDual.toDual. -/
theorem extreme_dim {S : Set (Classes H)} (hi : S.Infinite)
    {α : Type*} [Preorder α] (f : ℕ → α) :
    ∃ j, (S ∩ stratum H j).Infinite ∧ {a ∈ S | f j < f (orbitDimension a)}.Finite := by
  let D := {j | (S ∩ stratum H j).Infinite}
  have hf : D.Finite := by
    refine (dimensions_finite H).subset ?_
    intro i h
    obtain ⟨a,_,ha⟩ := (show (S ∩ stratum H i).Infinite from h).nonempty
    exact ⟨a,ha⟩
  obtain ⟨j,hj,h⟩ := hf.exists_maximalFor f D (infinite_stratum hi)
  refine ⟨j,hj,finite_of_strata _ fun i ↦ ?_⟩
  by_contra hn
  have hi' : i ∈ D := Set.Infinite.mono (fun _ ha ↦ ⟨ha.1.1,ha.2⟩) hn
  obtain ⟨a,⟨_,ha⟩,he⟩ := Set.Infinite.nonempty hn
  have hh : f j < f i := lt_of_lt_of_eq ha (congrArg f he)
  exact hh.not_ge (h hi' hh.le)

theorem extreme_continuum (H : HF) [Infinite (Classes H)]
    {α : Type*} [Preorder α] (f : ℕ → α) :
    ∃ j, Nonempty (stratum H j ≃ ℂ) ∧ {a : Classes H | f j < f (orbitDimension a)}.Finite := by
  obtain ⟨j,hj,h⟩ := extreme_dim (Set.infinite_univ (α := Classes H)) f
  rw [Set.univ_inter] at hj
  exact ⟨j,(constructible_stratum H j).continuum hj,h.subset (fun _ ha ↦ ⟨trivial,ha⟩)⟩


theorem highest_infinite (H : HF) [Infinite (Classes H)] :
    ∃ j, Nonempty (stratum H j ≃ ℂ) ∧
      {b : Classes H | j < orbitDimension b}.Finite := extreme_continuum H id

theorem lowest_infinite (H : HF) [Infinite (Classes H)] :
    ∃ j, Nonempty (stratum H j ≃ ℂ) ∧
      {b : Classes H | orbitDimension b < j}.Finite := extreme_continuum H OrderDual.toDual

private theorem small_union {ι : Type*} {Y : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set Y} {c : Cardinal} (hc : ℵ₀ ≤ c) (h : ∀ i ∈ s, #(f i) < c) :
    #(⋃ i ∈ s, f i) < c := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa using (aleph0_pos.trans_le hc)
  | @insert a s ha hs ih =>
    rw [Set.biUnion_insert]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hc (h a (Set.mem_insert a s))
      (ih (fun i hi ↦ h i (Set.mem_insert_of_mem _ hi))))

/-- A finite partition preserves the continuum in at least one part.
This uses neither the continuum hypothesis nor regularity of the continuum. -/
theorem common_value {S : Set (Classes H)} (he : Nonempty (S ≃ ℂ))
    {Y : Type*} {T : Set Y} (ht : T.Finite) (f : Classes H → Y) (hf : Set.MapsTo f S T) :
    ∃ y ∈ T, Nonempty (↥(S ∩ f ⁻¹' {y}) ≃ ℂ) := by
  let U (y : Y) := S ∩ f ⁻¹' {y}
  have hn : ℵ₀ ≤ lift.{1} #ℂ := by
    simpa using lift_le.mpr (aleph0_le_mk ℂ)
  have hk := lift_mk_eq'.mpr he
  rw [lift_uzero] at hk
  by_contra! h
  have hs : S ⊆ ⋃ y ∈ T, U y := fun a ha ↦ Set.mem_iUnion₂.mpr ⟨f a,hf ha,ha,rfl⟩
  apply hk.not_lt
  refine (mk_le_mk_of_subset hs).trans_lt (small_union ht hn ?_)
  intro y hy
  by_contra! hl
  exact h y hy (lift_mk_eq'.mp (by
    rw [lift_uzero]
    exact le_antisymm ((mk_set_le _).trans (classes_le_complex H)) hl))

theorem stratum_antichain (H : HF) (j : ℕ) :
    IsAntichain (· ≤ ·) (stratum H j) := by
  intro a ha b hb hn he
  have h := dimension_strictMono H (lt_of_le_of_ne he hn)
  exact h.ne ((show orbitDimension a = j from ha).trans hb.symm)

/-- The same finite strict upper set occurs on continuum many incomparable
classes, all with the same orbit dimension. -/
theorem common_upper (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (S U : Set (Classes H)), Nonempty (S ≃ ℂ) ∧ S ⊆ stratum H j ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ ∀ a ∈ S, Set.Ioi a = U := by
  obtain ⟨j,he,hf⟩ := highest_infinite H
  obtain ⟨U,hU,h⟩ := common_value he hf.powerset Set.Ioi (by
    intro a ha
    exact Set.mem_powerset (fun b hb ↦ lt_of_eq_of_lt (show orbitDimension a = j from ha).symm
      (dimension_strictMono H hb)))
  exact ⟨j,_,U,h,Set.inter_subset_left,(stratum_antichain H j).subset Set.inter_subset_left,
    hf.subset hU,fun _ ha ↦ ha.2⟩

theorem common_lower (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (S U : Set (Classes H)), Nonempty (S ≃ ℂ) ∧ S ⊆ stratum H j ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ ∀ a ∈ S, Set.Iio a = U := by
  obtain ⟨j,he,hf⟩ := lowest_infinite H
  obtain ⟨U,hU,h⟩ := common_value he hf.powerset Set.Iio (by
    intro a ha
    exact Set.mem_powerset (fun b hb ↦ (dimension_strictMono H hb).trans_eq ha))
  exact ⟨j,_,U,h,Set.inter_subset_left,(stratum_antichain H j).subset Set.inter_subset_left,
    hf.subset hU,fun _ ha ↦ ha.2⟩

/-- In an infinite diagram either there are continuum many maxima or one
vertex has continuum many outgoing arrows. These alternatives need not be exclusive. -/
theorem many_targets (H : HF) [Infinite (Classes H)] :
    Nonempty ({a : Classes H // IsMax a} ≃ ℂ) ∨
    ∃ a : Classes H, Nonempty ({b : Classes H // Arrow a b} ≃ ℂ) := by
  obtain ⟨_,S,U,he,_,_,hf,h⟩ := common_upper H
  rcases U.eq_empty_or_nonempty with rfl|hu
  · exact Or.inl (continuum_of_subset (S := {a | IsMax a})
      (fun a ha ↦ Set.Ioi_eq_empty_iff.mp (h a ha)) he)
  obtain ⟨a,ha,hmin⟩ := hf.exists_minimal hu
  refine Or.inr ⟨a,continuum_of_subset (S := {b | Arrow a b}) ?_ he⟩
  intro b hb
  rw [← h b hb] at ha
  refine ⟨ha,fun c hbc hca ↦ hca.not_ge (hmin ?_ hca.le)⟩
  rwa [← h b hb]

end TerminalGeometry.Moduli

end

end ExtremeStrata

section Saturated

/-!
# Saturated chains without a finiteness assumption on the set of classes
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {H : HF}

theorem descending (H : HF) : WellFoundedLT (Classes H) :=
  (dimension_strictMono H).wellFoundedLT

theorem ascending (H : HF) : WellFoundedGT (Classes H) := by
  obtain ⟨n,hn⟩ := exists_law_bound (radicalDim H)
  have hm (x : Classes H) : orbitDimension x ≤ n :=
    natDim_le_natDim.mp ((orbitDimension_spec x).ge.trans (hn _))
  have ha : StrictAnti (fun x : Classes H ↦ n-orbitDimension x) := by
    intro x y h
    have := hm y
    have := dimension_strictMono H h
    dsimp
    omega
  exact ha.wellFoundedGT

/-- Each strict step consumes at least one dimension. -/
theorem chain_bound (f : ℕ → Classes H) (n : ℕ) (h : ∀ i < n, f i < f (i+1)) :
    orbitDimension (f 0) + n ≤ orbitDimension (f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (fun i hi ↦ h _ (by omega))
    have := dimension_strictMono H (h n (by omega))
    omega

theorem saturated {x y : Classes H} (h : y ≤ x) :
    ∃ (f : ℕ → Classes H) (n : ℕ), f 0 = y ∧ f n = x ∧
      (∀ i < n, Arrow (f (i+1)) (f i)) ∧ n ≤ orbitDimension x - orbitDimension y := by
  haveI := descending H
  haveI := ascending H
  obtain ⟨f,hy,n,hx,hf⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le h
  refine ⟨f,n,hy,hx,hf,?_⟩
  have hd := chain_bound f n fun i hi ↦ (hf i hi).lt
  rw [hy,hx] at hd
  omega

theorem paths_all (x y : Classes H) :
    Relation.ReflTransGen Arrow x y ↔ y ≤ x := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact h.1.le.trans ih
  intro h
  obtain ⟨f,n,rfl,rfl,hf,hbound⟩ := saturated h
  clear h hbound
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact .head (hf n (by omega)) (ih fun i hi ↦ hf i (by omega))

theorem closed_below (x : Classes H) :
    ∃ y, ClosedOrbit y ∧ Relation.ReflTransGen Arrow x y := by
  haveI := descending H
  obtain ⟨y,hy,hm⟩ := wellFounded_lt.has_min (Set.Iic x) ⟨x,le_refl x⟩
  refine ⟨y,(closedOrbit_iff y).mpr ?_,(paths_all x y).mpr hy⟩
  exact isMin_iff_forall_not_lt.mpr fun z hz ↦ hm z (hz.le.trans hy) hz

theorem maximal_above (x : Classes H) :
    ∃ y, IsMax y ∧ Relation.ReflTransGen Arrow y x := by
  haveI := ascending H
  obtain ⟨y,hy,hm⟩ := wellFounded_gt.has_min (Set.Ici x) ⟨x,le_refl x⟩
  refine ⟨y,isMax_iff_forall_not_lt.mpr ?_,(paths_all y x).mpr hy⟩
  exact fun z hz ↦ hm z (le_trans hy hz.le) hz

end TerminalGeometry

end

end Saturated

section MaximalComponents

/-!
# Irreducible components of arbitrary unions with finitely many maximal orbits

The union itself can have infinitely many orbits. The converse uses
Noetherianity, so it still applies in positive modality.
-/

noncomputable section
open HilbertModality Topology
namespace TerminalGeometry.Moduli

variable {H : HF} {S : Set (Classes H)}

theorem relative_closure (a : S) : closure {a} = Set.Iic a := by
  ext b
  rw [← specializes_iff_mem_closure,← IsInducing.subtypeVal.specializes_iff,specializes_iff]
  rfl

theorem relative_above (a : S) : ∃ b : S, IsMax b ∧ a ≤ b := by
  letI := ascending H
  letI : WellFoundedGT S := (show StrictMono (Subtype.val : S → Classes H) from
    fun _ _ h ↦ h).wellFoundedGT
  obtain ⟨b,hb,hm⟩ := wellFounded_gt.has_min (Set.Ici a) ⟨a,le_refl a⟩
  exact ⟨b,isMax_iff_forall_not_lt.mpr fun c h ↦ hm c (le_trans hb h.le) h,hb⟩

theorem relative_irreducible (a : S) : IsIrreducible (Set.Iic a) := by
  rw [← relative_closure]
  exact isIrreducible_singleton.closure

theorem relative_max (a : S) (ha : Set.Iic a ∈ irreducibleComponents S) : IsMax a :=
  fun _ h ↦ Set.Iic_subset_Iic.mp
    (ha.2 (relative_irreducible _) (Set.Iic_subset_Iic.mpr h))

theorem relative_in_max [Finite {a : S // IsMax a}] {U : Set S} (h : IsIrreducible U) :
    ∃ a : S, IsMax a ∧ U ⊆ Set.Iic a := by
  classical
  let F : {a : S // IsMax a} → Set S := fun a ↦ Set.Iic a.val
  have hf := Set.finite_range F
  obtain ⟨V,hV,hU⟩ := isIrreducible_iff_sUnion_isClosed.mp h hf.toFinset (by
    intro V hv
    obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp hv
    rw [show F a = Set.Iic a.val from rfl,← relative_closure]
    exact isClosed_closure) (by
      intro b _
      obtain ⟨a,ha,hba⟩ := relative_above b
      exact Set.mem_sUnion.mpr ⟨_,hf.mem_toFinset.mpr ⟨⟨a,ha⟩,rfl⟩,hba⟩)
  obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp hV
  exact ⟨a.val,a.property,hU⟩

theorem relative_component_iff [Finite {a : S // IsMax a}] (a : S) :
    Set.Iic a ∈ irreducibleComponents S ↔ IsMax a := by
  refine ⟨relative_max a,fun ha ↦ ⟨relative_irreducible a,?_⟩⟩
  intro U hU h
  obtain ⟨b,_,hb⟩ := relative_in_max hU
  exact hb.trans (Set.Iic_subset_Iic.mpr (ha (Set.Iic_subset_Iic.mp (h.trans hb))))

def maximalComponents (S : Set (Classes H)) [Finite {a : S // IsMax a}] :
    {a : S // IsMax a} ≃ ↥(irreducibleComponents S) := by
  let f : {a : S // IsMax a} → ↥(irreducibleComponents S) :=
    fun a ↦ ⟨Set.Iic a.val,(relative_component_iff a.val).mpr a.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ he ↦ Subtype.ext
    (Set.Iic_injective (congrArg Subtype.val he)),?_⟩
  rintro ⟨U,h⟩
  obtain ⟨a,ha,hu⟩ := relative_in_max h.1
  exact ⟨⟨a,ha⟩,Subtype.ext (Set.Subset.antisymm (h.2 (relative_irreducible a) hu) hu)⟩

theorem finite_maxima_iff (S : Set (Classes H)) :
    Finite {a : S // IsMax a} ↔
      ∀ U ∈ irreducibleComponents S, ∃ a : S, closure {a} = U := by
  constructor
  · intro h U hU
    obtain ⟨a,_,ha⟩ := relative_in_max hU.1
    exact ⟨a,(relative_closure a).trans (Set.Subset.antisymm
      (hU.2 (relative_irreducible _) ha) ha)⟩
  intro h
  choose f hf using fun U : ↥(irreducibleComponents S) ↦ h U.val U.property
  letI := (components_finite S).to_subtype
  have he (a : {a : S // IsMax a}) : a.val ∈ Set.range f := by
    let U : ↥(irreducibleComponents S) :=
      ⟨irreducibleComponent a.val,irreducibleComponent_mem_irreducibleComponents _⟩
    have ha : a.val ∈ U.val := mem_irreducibleComponent
    rw [← hf U,relative_closure] at ha
    exact ⟨U,le_antisymm (a.property ha) ha⟩
  exact Finite.of_injective (fun a ↦ (⟨a.val,he a⟩ : ↥(Set.range f)))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun t : ↥(Set.range f) ↦ t.val) e))

end TerminalGeometry.Moduli

end

end MaximalComponents

section LocallyClosed

/-! Relative boundaries and locally closed orbits in all three spaces. -/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Moduli

variable {H : HF}

theorem closure_singleton (a : Classes H) : closure {a} = Set.Iic a := by
  ext b
  exact specializes_iff_mem_closure.symm.trans (specializes_iff a b)

theorem boundary_laws (a : Classes H) :
    Presentation.laws (Set.Iio a) = X H ∩ orbitBoundary (rep a).val := by
  ext z
  by_cases hz : z ∈ X H
  · let b : Locus H := ⟨z,hz⟩
    rw [show z ∈ Presentation.laws (Set.Iio a) ↔ ofLaw b < a from Presentation.mem_laws _ b,
      lt_iff_le_and_ne,ne_eq,eq_comm (a := ofLaw b) (b := a)]
    exact and_congr (relative_closure_iff b a).symm
      (not_congr (eq_ofLaw_iff a b)) |>.trans and_assoc
  exact iff_of_false (fun h ↦ hz (Presentation.laws_subset _ h)) (fun h ↦ hz h.1)

theorem boundary_closed (a : Classes H) : IsClosed (Set.Iio a) := by
  apply isClosed_of_closure_subset
  intro b hb
  obtain ⟨z,rfl⟩ := LawSpace.surjective H b
  rw [mem_closure,boundary_laws] at hb
  have he := lawClosure_mono Set.inter_subset_right hb
  rw [TerminalGeometry.boundary_closed] at he
  exact (Presentation.mem_laws _ z.locus).mp (by rw [boundary_laws]; exact ⟨z.mem,he⟩)

/-- The point of the class space is locally closed even at positive modality. -/
theorem locallyClosed (a : Classes H) : IsLocallyClosed ({a} : Set (Classes H)) := by
  refine ⟨(Set.Iio a)ᶜ,closure {a},(boundary_closed a).isOpen_compl,isClosed_closure,?_⟩
  rw [closure_singleton]
  ext b
  change b = a ↔ ¬ b < a ∧ b ≤ a
  exact ⟨by rintro rfl; exact ⟨lt_irrefl _,le_rfl⟩,fun h ↦ h.2.eq_or_lt.resolve_right h.1⟩

theorem law_locallyClosed (a : Classes H) :
    IsLocallyClosed (LawSpace.classOf ⁻¹' {a}) :=
  (locallyClosed a).preimage (quotient_laws H).continuous

theorem ideal_locallyClosed (a : Classes H) :
    IsLocallyClosed (Presentation.fiber a) :=
  (locallyClosed a).preimage (quotient_ideals H).continuous

theorem law_boundary_dim (a : Classes H) :
    lawDim (Presentation.laws (Set.Iio a)) < lawDim (orbit a) := by
  rw [boundary_laws]
  exact lt_of_le_of_lt (lawDim_mono Set.inter_subset_right) (boundary_dim_lt _)

private theorem add_natDim_lt (a b : Dim) (n : ℕ) :
    a + natDim n < b + natDim n ↔ a < b := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp only [natDim,WithBot.bot_add,← WithBot.coe_add,WithBot.coe_lt_coe,
      ENat.add_lt_add_iff_right (ENat.coe_ne_top n),WithBot.bot_lt_coe,not_lt_bot]

/-- Dimension comparisons transport even when the unions are empty or infinite. -/
theorem dim_lt_iff (S T : Set (Classes H)) :
    lawDim (Presentation.laws S) < lawDim (Presentation.laws T) ↔
      idealDim H (Presentation.Space.J '' (Presentation.classOf ⁻¹' S)) <
        idealDim H (Presentation.Space.J '' (Presentation.classOf ⁻¹' T)) := by
  rw [← add_natDim_lt _ _ (embDim H * radicalDim H),Presentation.dimension,
    Presentation.dimension,add_natDim_lt]

theorem ideal_boundary_dim (a : Classes H) :
    idealDim H (Presentation.Space.J '' (Presentation.classOf ⁻¹' Set.Iio a)) <
      idealDim H (Presentation.Space.J '' Presentation.fiber a) := by
  apply (dim_lt_iff (Set.Iio a) {a}).mp
  rw [Presentation.laws_singleton]
  exact law_boundary_dim a

/-- This applies to any finite collection of distinct classes of the
same orbit dimension, also when there are infinitely many other orbits. -/
theorem antichain_locallyClosed {S : Set (Classes H)} (hs : S.Finite)
    (ha : IsAntichain (· ≤ ·) S) : IsLocallyClosed S := by
  refine ⟨(⋃ x ∈ S, Set.Iio x)ᶜ, closure S,
    (hs.isClosed_biUnion (f := Set.Iio) fun x _ ↦ boundary_closed x).isOpen_compl,
    isClosed_closure,?_⟩
  ext b
  constructor
  · intro hb
    refine ⟨fun h ↦ ?_,subset_closure hb⟩
    obtain ⟨x,hx,hlt⟩ := Set.mem_iUnion₂.mp h
    exact hlt.ne (ha.eq hb hx hlt.le)
  rintro ⟨hb,h⟩
  rw [closure_eq hs] at h
  obtain ⟨a,ha,hba⟩ := mem_lowerClosure.mp h
  rcases hba.eq_or_lt with rfl|hl
  · exact ha
  exact (hb (Set.mem_iUnion₂.mpr ⟨a,ha,hl⟩)).elim

end TerminalGeometry.Moduli

end

end LocallyClosed
