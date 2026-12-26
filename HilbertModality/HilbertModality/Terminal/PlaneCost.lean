import HilbertModality.Terminal.Fields
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

section FreeCoordinates

/-!
# Independent coordinates on an affine subspace

Some of the ambient coordinate projections restrict to affine coordinates.
This choice makes descent transparent even if the initial parametrization
uses transcendental coefficients.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Coordinates

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem projections [Fintype ι] (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) :
    ∃ (j : Fin (finrank ℂ V) → ι) (e : V ≃ₗ[ℂ] Vec (finrank ℂ V)),
      ∀ x i, e x i = f x (j i) := by
  classical
  let B := (Pi.basisFun ℂ ι).dualBasis
  have hs : Submodule.span ℂ (Set.range (f.dualMap ∘ B)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective hf)
  obtain ⟨j,b,hb⟩ := Presentation.select_basis (f.dualMap ∘ B) hs
    (finBasis ℂ V).toDualEquiv.finrank_eq.symm
  refine ⟨j,(evalEquiv ℂ V).trans b.dualBasis.equivFun,fun x i ↦ ?_⟩
  rw [LinearEquiv.trans_apply,Basis.dualBasis_equivFun,hb]
  change B (j i) (f x) = _
  simp only [B,Basis.coe_dualBasis,Basis.coord_apply,Pi.basisFun_repr]

/-- A global polynomial graph over a selection of ambient coordinates. -/
structure Graph (S : Set (ι → ℂ)) (d : ℕ) where
  j : Fin d → ι
  sectionMap : Vec d → ι → ℂ
  mem (y) : sectionMap y ∈ S
  project (y) : sectionMap y ∘ j = y
  recover {z} : z ∈ S → sectionMap (z ∘ j) = z
  poly (i) : PolyOn id (fun y ↦ sectionMap y i)

theorem affine_graph [Fintype ι] {S : Set (ι → ℂ)} (a : ι → ℂ) (f : V →ₗ[ℂ] (ι → ℂ))
    (hf : Function.Injective f) (hs : S = Set.range (fun x ↦ a - f x)) :
    Nonempty (Graph S (finrank ℂ V)) := by
  classical
  obtain ⟨j,e,he⟩ := projections f hf
  let x (y : Vec (finrank ℂ V)) := e.symm (a ∘ j - y)
  have h (v) : (a - f v) ∘ j = a ∘ j - e v := by
    ext i
    simp only [Function.comp_apply,Pi.sub_apply,he]
  refine ⟨⟨j,fun y ↦ a - f (x y),?_,?_,?_,?_⟩⟩
  · intro y
    rw [hs]
    exact Set.mem_range_self (x y)
  · intro y
    rw [h]
    simp [x]
  · rw [hs]
    rintro _ ⟨v,rfl⟩
    simp only [x,h,sub_sub_cancel,LinearEquiv.symm_apply_apply]
  · intro i
    let L := (LinearMap.proj i).comp (f.comp e.symm.toLinearMap)
    have hp (i) : PolyOn id (fun y : Vec (finrank ℂ V) ↦ (a ∘ j - y) i) :=
      (PolyOn.const id (a (j i))).sub (PolyOn.coord id i)
    exact (PolyOn.const id (a i)).sub (polynomial_linear (y := fun y ↦ a ∘ j - y) hp L)

variable {S : Set (ι → ℂ)} {d : ℕ} (g : Graph S d)

theorem Graph.equivariant (σ : ℂ ≃+* ℂ) (hs : ∀ z ∈ S, σ ∘ z ∈ S) (y : Vec d) :
    σ ∘ g.sectionMap y = g.sectionMap (σ ∘ y) := by
  have he := g.recover (hs _ (g.mem y))
  rw [Function.comp_assoc,g.project] at he
  exact he.symm

theorem Graph.over (k : Subfield ℂ) (hs : ∀ σ : ℂ ≃+* ℂ, ∀ z ∈ S, σ ∘ z ∈ S)
    (y : Fin d → k) : Set.range (g.sectionMap (fun i ↦ (y i : ℂ))) ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply Parameters.fixed_iff_mem.mp
  intro σ hσ
  have he := g.equivariant σ (hs σ) (fun j ↦ (y j : ℂ))
  rw [show σ ∘ (fun j ↦ (y j : ℂ)) = (fun j ↦ (y j : ℂ)) from
        funext fun j ↦ hσ.1 _ (y j).property] at he
  exact congrFun he i

end TerminalGeometry.Coordinates

end

end FreeCoordinates

section FlagCoordinates

/-!
# Choosing coordinates on an intermediate plane

For U ≤ W ≤ X, first pick normalized generators of W modulo U.
Only dim W - dim U generators and dim X - dim W coordinates of
each will be needed.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Coordinates

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {U W X : Submodule ℂ V}

theorem quotient_generators (h : U ≤ W) (b : Basis (Fin (finrank ℂ W)) ℂ W) :
    ∃ j : Fin (finrank ℂ W - finrank ℂ U) → Fin (finrank ℂ W),
      ∀ x : W, ∃ c : Vec (finrank ℂ W - finrank ℂ U),
        x.val - ∑ i, c i • (b (j i)).val ∈ U := by
  let L := U.comap W.subtype
  have hl : finrank ℂ L = finrank ℂ U := by
    rw [← W.finrank_map_subtype_eq L,Submodule.map_comap_subtype,inf_eq_right.mpr h]
  have hd : finrank ℂ (↥W ⧸ L) = finrank ℂ W - finrank ℂ U := by
    have := L.finrank_quotient_add_finrank
    omega
  have hs : Submodule.span ℂ (Set.range (L.mkQ ∘ b)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr L.mkQ_surjective
  obtain ⟨j,d,he⟩ := Presentation.select_basis (L.mkQ ∘ b) hs hd
  refine ⟨j,fun x ↦ ?_⟩
  let c := fun i ↦ d.repr (L.mkQ x) i
  refine ⟨c,?_⟩
  have hv : L.mkQ x = L.mkQ (∑ i, c i • b (j i)) := by
    rw [map_sum]
    simpa only [he,Function.comp_apply,c,map_smul] using (d.sum_repr (L.mkQ x)).symm
  have hx : x - ∑ i, c i • b (j i) ∈ L := (Submodule.Quotient.eq L).mp hv
  change (x - ∑ i, c i • b (j i)).val ∈ U at hx
  simpa only [Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul] using hx

variable [Fintype ι] (F : V →ₗ[ℂ] (ι → ℂ)) (hi : Function.Injective F)

include hi in
theorem normalized_basis (W : Submodule ℂ V) :
    ∃ (b : Basis (Fin (finrank ℂ W)) ℂ W) (j : Fin (finrank ℂ W) → ι),
      (∀ i l, F (b i).val (j l) = if l = i then 1 else 0) ∧
      (∀ y : Vec (finrank ℂ W), ∃ x ∈ W, ∀ l, F x (j l) = y l) := by
  obtain ⟨j,e,he⟩ := projections (V := ↥W) (ι := ι) (F.comp W.subtype)
    (hi.comp W.subtype_injective)
  have he' (x : W) (l) : e x l = F x.val (j l) := he x l
  refine ⟨(Pi.basisFun ℂ _).map e.symm,j,fun i l ↦ ?_,fun y ↦ ?_⟩
  · rw [← he',Basis.map_apply,e.apply_symm_apply,Pi.basisFun_apply,Pi.single_apply]
  exact ⟨(e.symm y).val,(e.symm y).property,fun l ↦ by rw [← he',e.apply_symm_apply]⟩

include hi in
theorem supplement {m : ℕ} (j : Fin m → ι)
    (hs : ∀ y : Vec m, ∃ x ∈ X, ∀ l, F x (j l) = y l) :
    ∃ t : Fin (finrank ℂ X - m) → ι, ∀ x ∈ X, ∀ y ∈ X,
      (∀ l, F x (j l) = F y (j l)) → (∀ i, F x (t i) = F y (t i)) → x = y := by
  let P : ↥X →ₗ[ℂ] Vec m :=
    { toFun := fun x l ↦ F x.val (j l)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hp : Function.Surjective P := by
    intro y
    obtain ⟨x,hx,he⟩ := hs y
    exact ⟨⟨x,hx⟩,funext he⟩
  let L := LinearMap.ker P
  have hd : finrank ℂ X - m = finrank ℂ L := by
    have hh := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top,Module.finrank_pi,Fintype.card_fin] at hh
    exact Nat.sub_eq_of_eq_add' hh.symm
  rw [hd]
  obtain ⟨t,e,he⟩ := projections (V := ↥L) (ι := ι) (F.comp (X.subtype.comp L.subtype))
    (hi.comp (X.subtype_injective.comp L.subtype_injective))
  refine ⟨t,fun x hx y hy hj ht ↦ ?_⟩
  have hm : (⟨x,hx⟩ : X) - ⟨y,hy⟩ ∈ L := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact funext hj
  let z : L := ⟨_,hm⟩
  have hz : e z = 0 := by
    funext i
    rw [he]
    change F (x-y) (t i) = 0
    rw [map_sub,Pi.sub_apply,ht,sub_self]
  have heq : z = 0 := e.injective (hz.trans (map_zero e).symm)
  exact sub_eq_zero.mp (congrArg (fun l : L ↦ l.val.val) heq)

end TerminalGeometry.Coordinates

end

end FlagCoordinates

section PlaneTransport

/-!
# Plane coordinates under coefficient automorphisms

A separating linear system of coordinates specifies how complex
automorphisms act. A single finite set of scalars suffices for all
automorphisms that preserve the two ends of an interval of subspaces.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Coordinates

variable {V ι : Type} [AddCommGroup V] [Module ℂ V]
variable {U W X : Submodule ℂ V}

structure Transport (V ι : Type) [AddCommGroup V] [Module ℂ V] where
  read : V →ₗ[ℂ] (ι → ℂ)
  injective : Function.Injective read
  act : (ℂ ≃+* ℂ) → V → V
  coord (σ x i) : read (act σ x) i = σ (read x i)

namespace Transport

variable (C : Transport V ι) (σ : ℂ ≃+* ℂ)

def preserves (W : Submodule ℂ V) := ∀ x ∈ W, C.act σ x ∈ W

theorem sub (x y : V) : C.act σ (x-y) = C.act σ x - C.act σ y := by
  apply C.injective
  funext i
  simp only [C.coord,map_sub,Pi.sub_apply]

theorem combination {m : ℕ} (c : Vec m) (v : Fin m → V) :
    C.act σ (∑ i, c i • v i) = ∑ i, σ (c i) • C.act σ (v i) := by
  apply C.injective
  funext l
  simp only [C.coord,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

theorem of_generators (hu : C.preserves σ U) {m : ℕ} (v : Fin m → V) (hv : ∀ i, v i ∈ W)
    (hg : ∀ x : W, ∃ c : Vec m, x.val - ∑ i, c i • v i ∈ U)
    (h : U ≤ W) (he : ∀ i, C.act σ (v i) = v i) : C.preserves σ W := by
  intro x hx
  obtain ⟨c,hc⟩ := hg ⟨x,hx⟩
  have hi := h (hu _ hc)
  rw [C.sub,C.combination] at hi
  simp only [he] at hi
  exact (Submodule.sub_mem_iff_left _ (W.sum_mem (fun i _ ↦ W.smul_mem _ (hv i)))).mp hi

end Transport

end TerminalGeometry.Coordinates

end

end PlaneTransport

section FlagCost

/-!
# Relative parameter count for a Grassmannian

Once U and X are preserved, at most (w-u)(x-w) further scalars
force preservation of W. This includes both endpoints of the interval.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable [Fintype ι]

theorem flag_cost (h : U ≤ W) (hx : W ≤ X) :
    ∃ Z : Set ℂ, Z.Finite ∧
      Z.ncard ≤ (finrank ℂ W - finrank ℂ U) * (finrank ℂ X - finrank ℂ W) ∧
      ∀ σ : ℂ ≃+* ℂ, C.preserves σ U → C.preserves σ X →
        (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  obtain ⟨b,j,hb,hj⟩ := normalized_basis C.read C.injective W
  obtain ⟨u,hu⟩ := quotient_generators h b
  obtain ⟨t,ht⟩ := supplement (X := X) C.read C.injective j (by
    intro y
    obtain ⟨x,he,hv⟩ := hj y
    exact ⟨x,hx he,hv⟩)
  let v := fun i ↦ (b (u i)).val
  let z := fun p : Fin (finrank ℂ W - finrank ℂ U) × Fin (finrank ℂ X - finrank ℂ W) ↦
    C.read (v p.1) (t p.2)
  refine ⟨Set.range z,Set.finite_range z,?_,?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
    simp only [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,le_refl]
  intro σ hU hX hz
  apply C.of_generators σ hU v (fun i ↦ (b (u i)).property) hu h
  intro i
  have hv : v i ∈ X := hx (b (u i)).property
  apply ht _ (hX _ hv) _ hv
  · intro l
    simp only [C.coord,v,hb]
    split <;> simp
  intro l
  rw [C.coord]
  exact hz _ (Set.mem_range_self (f := z) (i,l))

end TerminalGeometry.Coordinates.Transport

end

end FlagCost

section InvariantPlaneCost

/-!
# A two-stage count for planes invariant under a linear operator

First choose the image of W inside the range of A. Then choose W
between that image and its whole inverse image.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable (A : Module.End ℂ V)

theorem image_rank (W : Submodule ℂ V) :
    finrank ℂ (W.map A) + finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V) =
      finrank ℂ W := by
  have he := (A.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← W.finrank_map_subtype_eq,Submodule.map_comap_subtype] at he
  exact he

theorem preimage_rank (h : U ≤ LinearMap.range A) :
    finrank ℂ (U.comap A) = finrank ℂ U + finrank ℂ (LinearMap.ker A) := by
  have he : LinearMap.ker A ≤ U.comap A := by
    intro x hx
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  rw [← image_rank A (U.comap A),Submodule.map_comap_eq,inf_eq_right.mpr h,inf_eq_right.mpr he]

def commutes (σ : ℂ ≃+* ℂ) := ∀ v, C.act σ (A v) = A (C.act σ v)

omit [FiniteDimensional ℂ V] in
theorem commutes.range {σ : ℂ ≃+* ℂ} (h : C.commutes A σ) :
    C.preserves σ (LinearMap.range A) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(h x).symm⟩

omit [FiniteDimensional ℂ V] in
theorem commutes.preimage {σ : ℂ ≃+* ℂ} (h : C.commutes A σ) (hu : C.preserves σ U) :
    C.preserves σ (U.comap A) := by
  intro x hx
  rw [Submodule.mem_comap,← h x]
  exact hu _ hx

theorem invariant_cost [Fintype ι] (hw : W.map A ≤ W) :
    let x := finrank ℂ (W.map A)
    let y := finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V)
    ∃ Z : Set ℂ, Z.Finite ∧
      Z.ncard ≤ x * (finrank ℂ (LinearMap.range A) - x) +
        y * (finrank ℂ (LinearMap.ker A) - y) ∧
      ∀ σ : ℂ ≃+* ℂ, C.commutes A σ → (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  have hr : W.map A ≤ LinearMap.range A := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  have hi : W ≤ (W.map A).comap A := fun x hx ↦ ⟨x,hx,rfl⟩
  obtain ⟨Z,hz,hc,hf⟩ := C.flag_cost bot_le hr
  obtain ⟨Y,hy,hd,hg⟩ := C.flag_cost hw hi
  refine ⟨Z ∪ Y,hz.union hy,?_,fun σ hs he ↦ ?_⟩
  · rw [finrank_bot,Nat.sub_zero] at hc
    have hx := image_rank A W
    rw [preimage_rank A hr,← hx,Nat.add_sub_cancel_left,Nat.add_sub_add_left] at hd
    exact (Set.ncard_union_le Z Y).trans (Nat.add_le_add hc hd)
  have h₀ : C.preserves σ (⊥ : Submodule ℂ V) := by
    intro v hv
    rw [Submodule.mem_bot] at hv
    rw [Submodule.mem_bot,hv]
    apply C.injective
    funext l
    rw [C.coord,map_zero,Pi.zero_apply,map_zero]
  have ha := hf σ h₀ (hs.range C A) (fun z hz' ↦ he z (.inl hz'))
  exact hg σ ha (hs.preimage C A ha) (fun y hy' ↦ he y (.inr hy'))

end TerminalGeometry.Coordinates.Transport

end

end InvariantPlaneCost

section PreservedBasis

/-!
# Coordinates on a subspace stable under coefficient automorphisms

Any automorphism preserving the plane fixes its normalized basis.
A vector known to lie in that plane therefore needs at most its
dimension in extra coordinates.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable [Fintype ι]

theorem fixed_basis (W : Submodule ℂ V) :
    ∃ b : Basis (Fin (finrank ℂ W)) ℂ W,
      ∀ σ, C.preserves σ W → ∀ i, C.act σ (b i).val = (b i).val := by
  obtain ⟨j,e,he⟩ := projections (C.read.comp W.subtype)
    (C.injective.comp W.subtype_injective)
  let b := (Pi.basisFun ℂ (Fin (finrank ℂ W))).map e.symm
  refine ⟨b,fun σ hσ i ↦ ?_⟩
  have hb (l : Fin (finrank ℂ W)) :
      C.read (b i).val (j l) = if l=i then 1 else 0 := by
    change C.read.comp W.subtype (b i) _ = _
    rw [← he,Basis.map_apply,e.apply_symm_apply,Pi.basisFun_apply,Pi.single_apply]
  suffices he' : e ⟨C.act σ (b i).val,hσ _ (b i).property⟩ = e (b i) from
    congrArg Subtype.val (e.injective he')
  funext l
  rw [he,he]
  change C.read (C.act σ (b i).val) (j l) = C.read (b i).val (j l)
  rw [C.coord,hb]
  split <;> simp

theorem fixed_vectors {m : ℕ} (v : Fin m → V) (h : ∀ i, v i ∈ W) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ m * finrank ℂ W ∧
      ∀ σ, C.preserves σ W → (∀ z ∈ Z, σ z = z) → ∀ i, C.act σ (v i) = v i := by
  obtain ⟨j,e,he⟩ := projections (C.read.comp W.subtype)
    (C.injective.comp W.subtype_injective)
  let a := fun p : Fin m × Fin (finrank ℂ W) ↦ C.read (v p.1) (j p.2)
  refine ⟨Set.range a,Set.finite_range _,?_,fun σ hσ hs i ↦ ?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  have he' : e ⟨C.act σ (v i),hσ _ (h i)⟩ = e ⟨v i,h i⟩ := by
    funext l
    rw [he,he]
    change C.read (C.act σ (v i)) (j l) = C.read (v i) (j l)
    rw [C.coord]
    exact hs _ (Set.mem_range_self (f := a) (i,l))
  exact congrArg Subtype.val (e.injective he')

end TerminalGeometry.Coordinates.Transport

end

end PreservedBasis

section OperatorField

/-!
# Eigenvalues under coefficient automorphisms

Eigenvalues of a linear operator defined over a field of coefficients
are algebraic over those coefficients. This follows by permuting its
finite spectrum.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {k : Subfield ℂ} {B : Set ℂ} {D A : Module.End ℂ V} {σ : ℂ ≃+* ℂ}

omit [FiniteDimensional ℂ V] in
theorem scalar_action (σ : ℂ ≃+* ℂ) (t : ℂ) (v : V) :
    C.act σ (t • v) = σ t • C.act σ v := by
  apply C.injective
  funext l
  simp only [C.coord,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

omit [FiniteDimensional ℂ V] in
theorem nonzero (σ : ℂ ≃+* ℂ) {v : V} (hv : v ≠ 0) : C.act σ v ≠ 0 := by
  intro h
  apply hv
  apply C.injective
  funext i
  have hi := C.coord σ v i
  rw [h,map_zero,Pi.zero_apply] at hi
  rw [map_zero,Pi.zero_apply]
  exact σ.injective (hi.symm.trans (map_zero σ).symm)

theorem eigen_field (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    {t : ℂ} (ht : D.HasEigenvalue t) : t ∈ fieldOf k B := by
  apply algebraic_of_finite D.finite_spectrum
  intro σ hσ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := C.act σ v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,C.nonzero σ hv.2⟩
  rw [← h σ hσ v,hv.apply_eq_smul,C.scalar_action]

omit [FiniteDimensional ℂ V] in
theorem shift_commutes (h : C.commutes D σ) {t : ℂ} (ht : σ t = t) :
    C.commutes (D - t • 1) σ := by
  intro v
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    C.sub,C.scalar_action,h v,ht]

end TerminalGeometry.Coordinates.Transport

end

end OperatorField

section OperatorLift

/-!
# Reconstructing an operator after passing to a shifted image

Suppose R = (A-a)W has dimension r and codimension h in W.
The image uses at most rh parameters. Once A is known on R, the
values of A-a on h additional generators use at most another rh.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {A : Module.End ℂ V} {a : ℂ}

def onPlane (σ : ℂ ≃+* ℂ) (A : Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∀ x ∈ W, C.act σ (A x) = A (C.act σ x)

def records (A : Module.End ℂ V) (W : Submodule ℂ V) (Z : Set ℂ) : Prop :=
  ∀ σ, C.preserves σ W → (∀ z ∈ Z, σ z = z) → C.onPlane σ A W

omit [FiniteDimensional ℂ V] in
theorem onPlane.shift {σ : ℂ ≃+* ℂ} (h : C.onPlane σ A W) (ha : σ a = a) :
    C.onPlane σ (A - a • 1) W := by
  intro v hv
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    C.sub,C.scalar_action,h v hv,ha]

omit [FiniteDimensional ℂ V] in
theorem onPlane.unshift {σ : ℂ ≃+* ℂ} (h : C.onPlane σ (A - a • 1) W)
    (ha : σ a = a) : C.onPlane σ A W := by
  simpa only [neg_smul,sub_neg_eq_add,sub_add_cancel] using
    onPlane.shift C h (show σ (-a) = -a by rw [map_neg,ha])

variable [Fintype ι]

theorem extra (h : W.map A ≤ W) :
    let r := finrank ℂ (W.map A)
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ 2*r*(finrank ℂ W-r) ∧
      ∀ σ, C.preserves σ W → (∀ z ∈ Z, σ z = z) →
        C.preserves σ (W.map A) ∧ (C.onPlane σ A (W.map A) → C.onPlane σ A W) := by
  let R := W.map A
  obtain ⟨b,hb⟩ := C.fixed_basis W
  obtain ⟨j,hj⟩ := quotient_generators h b
  let v := fun i ↦ (b (j i)).val
  obtain ⟨Z,hz,hs,he⟩ := C.flag_cost bot_le h
  obtain ⟨Y,hy,hr,hy'⟩ := C.fixed_vectors (W := R) (fun i ↦ A (v i))
    (fun i ↦ ⟨v i,(b (j i)).property,rfl⟩)
  refine ⟨Z ∪ Y,hz.union hy,?_,fun σ hσ hv ↦ ?_⟩
  · rw [finrank_bot,Nat.sub_zero] at hs
    refine (Set.ncard_union_le _ _).trans ((Nat.add_le_add hs hr).trans ?_)
    dsimp only [R]
    exact le_of_eq (by ring)
  have h₀ : C.preserves σ (⊥ : Submodule ℂ V) := by
    intro x hx
    rw [Submodule.mem_bot] at hx
    rw [Submodule.mem_bot,hx]
    apply C.injective
    funext i
    rw [C.coord,map_zero,Pi.zero_apply,map_zero]
  have hR := he σ h₀ hσ (fun z hz ↦ hv z (.inl hz))
  refine ⟨hR,fun ha x hx ↦ ?_⟩
  obtain ⟨c,hc⟩ := hj ⟨x,hx⟩
  have hh := ha _ hc
  have hy'' := hy' σ hR (fun z hz ↦ hv z (.inr hz))
  change C.act σ (A (x - ∑ i, c i • v i)) = A (C.act σ (x - ∑ i, c i • v i)) at hh
  have hf (i) : C.act σ (v i) = v i := hb σ hσ _
  simp only [map_sub,map_sum,map_smul,C.sub,C.combination,hy'',hf] at hh
  exact sub_left_inj.mp hh


theorem records.lift {Z : Set ℂ} (h : W.map (A-a • 1) ≤ W)
    (hz : C.records A (W.map (A-a • 1)) Z) (hf : Z.Finite) :
    let r := finrank ℂ (W.map (A-a • 1))
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ Y.ncard ≤ Z.ncard + 2*r*(finrank ℂ W-r) ∧
      ∀ σ, C.preserves σ W → (∀ z ∈ Y, σ z = z) → σ a = a → C.onPlane σ A W := by
  obtain ⟨Y,hy,hs,he⟩ := C.extra h
  refine ⟨Z ∪ Y,hf.union hy,Set.subset_union_left,(Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left hs _),fun σ hσ hv ha ↦ ?_⟩
  obtain ⟨hr,hg⟩ := he σ hσ (fun z hz ↦ hv z (.inr hz))
  exact onPlane.unshift C (hg (onPlane.shift C (hz σ hr (fun z hz ↦ hv z (.inl hz))) ha)) ha

end TerminalGeometry.Coordinates.Transport

end

end OperatorLift
