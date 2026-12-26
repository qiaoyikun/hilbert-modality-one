import HilbertModality.FiberCells
import HilbertModality.OrbitRelation
import HilbertModality.QuadraticRank
import HilbertModality.Terminal.Stabilizers

section IsomMatrix

/-!
# Matrix coordinates for isomorphisms of bilinear products

The change of coordinates is an ordinary invertible matrix. We do
not impose associativity, commutativity, or an identity element.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.LawIsom

variable {d : ℕ}

abbrev Coeff (d : ℕ) := Fin d × Fin d
abbrev Entries (d : ℕ) := Coeff d → ℂ

def mat (x : Entries d) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ x (i,j)

def lin (x : Entries d) : Vec d →ₗ[ℂ] Vec d := Matrix.toLin' (mat x)

def coords (T : Vec d →ₗ[ℂ] Vec d) : Entries d := fun p ↦ LinearMap.toMatrix' T p.1 p.2

@[simp] theorem lin_coords (T : Vec d →ₗ[ℂ] Vec d) : lin (coords T) = T :=
  Matrix.toLin'_toMatrix' T

@[simp] theorem coords_lin (x : Entries d) : coords (lin x) = x := by
  funext p
  simp only [coords,lin,LinearMap.toMatrix'_toLin']
  rfl

theorem lin_injective : Function.Injective (lin (d := d)) :=
  Function.LeftInverse.injective coords_lin

def gl (d : ℕ) : Set (Entries d) := {x | Function.Bijective (lin x)}

theorem mem_gl (x : Entries d) : x ∈ gl d ↔ (mat x).det ≠ 0 := by
  have he : Function.Bijective (lin x) ↔ Function.Injective (lin x) :=
    ⟨And.left,fun h ↦ ⟨h,LinearMap.injective_iff_surjective.mp h⟩⟩
  change Function.Bijective (lin x) ↔ _
  rw [he]
  change Function.Injective (mat x).mulVec ↔ _
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

def equiv {x : Entries d} (h : x ∈ gl d) : Vec d ≃ₗ[ℂ] Vec d :=
  LinearEquiv.ofBijective (lin x) h

theorem coords_gl (q : Vec d ≃ₗ[ℂ] Vec d) : coords q.toLinearMap ∈ gl d := by
  change Function.Bijective (lin _)
  rw [lin_coords]
  exact q.bijective

theorem gl_nonempty (d : ℕ) : (gl d).Nonempty :=
  ⟨_,coords_gl (LinearEquiv.refl _ _)⟩

theorem algebraic_singular (d : ℕ) : AlgebraicSet (gl d)ᶜ := by
  have h : (gl d)ᶜ = {x : Entries d | (mat x).det = 0} := by
    ext x
    simp [mem_gl]
  rw [h]
  exact algebraic_equation (PolyOn.det (M := mat) (fun i j ↦ PolyOn.coord id (i,j)))
    (PolyOn.const id 0)

theorem gl_dim (d : ℕ) : affineDim (gl d) = natDim (d^2) := by
  rw [Quad.dim_of_algebraic_compl (algebraic_singular d) (gl_nonempty d)]
  simp [Coeff,sq]

theorem lin_poly {Ω ι : Type} {r : Ω → ι → ℂ} {x : Ω → Entries d}
    (hx : ∀ i, PolyOn r (fun t ↦ x t i)) (u : Vec d) (k : Fin d) :
    PolyOn r (fun t ↦ lin (x t) u k) :=
  PolyOn.sum (f := fun t i ↦ x t (k,i)*u i) fun i ↦
    (hx (k,i)).mul (PolyOn.const _ (u i))

end TerminalGeometry.LawIsom

end

end IsomMatrix

section IsomSpace

/-!
# Isomorphism spaces are locally closed

Fix the source product. The graph with varying target and the
individual spaces are defined by multiplication equations and one
nonvanishing determinant. A change of target acts linearly.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.LawIsom

variable {d : ℕ} {b c a : Law d} {x : Entries d}

def homs (b c : Law d) : Set (Entries d) :=
  {x | ∀ u v, lin x (b u v) = c (lin x u) (lin x v)}

def space (b c : Law d) := gl d ∩ homs b c

def stabilizer (b : Law d) := space b b

theorem nonempty_iff : (space b c).Nonempty ↔ c ∈ lawOrbit b := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨equiv hx,h⟩
  rintro ⟨q,hq⟩
  refine ⟨_,coords_gl q,?_⟩
  change ∀ u v, lin _ (b u v) = c (lin _ u) (lin _ v)
  rw [lin_coords]
  exact hq

theorem stabilizer_nonempty (b : Law d) : (stabilizer b).Nonempty :=
  nonempty_iff.mpr (lawOrbit_refl b)

theorem homs_equations {ι : Type} (b : Law d)
    {X : (ι → ℂ) → Entries d} {C : (ι → ℂ) → Law d}
    (hx : ∀ i, PolyOn id (fun z ↦ X z i))
    (hc : ∀ i, PolyOn id (fun z ↦ lawCoordinates (C z) i)) :
    AlgebraicSet {z | X z ∈ homs b (C z)} := by
  unfold homs
  refine algebraic_forall fun u ↦ algebraic_forall fun v ↦ ?_
  exact algebraic_vec_eq (f := fun z ↦ lin (X z) (b u v))
    (g := fun z ↦ C z (lin (X z) u) (lin (X z) v))
    (lin_poly hx _) (PolyOn.law_apply (β := C)
      (u := fun z ↦ lin (X z) u) (v := fun z ↦ lin (X z) v)
      hc (lin_poly hx u) (lin_poly hx v))

theorem algebraic_homs (b c : Law d) : AlgebraicSet (homs b c) :=
  homs_equations b (X := id) (C := fun _ ↦ c)
    (PolyOn.coord _) (fun _ ↦ PolyOn.const id _)

theorem constructible_gl (d : ℕ) : ConstructibleSet (gl d) := by
  simpa only [compl_compl] using (algebraic_singular d).constructible.compl

theorem constructible_space (b c : Law d) : ConstructibleSet (space b c) :=
  (constructible_gl d).inter (algebraic_homs b c).constructible

def post (q : Vec d ≃ₗ[ℂ] Vec d) (x : Entries d) :=
  coords (q.toLinearMap.comp (lin x))

@[simp] theorem lin_post (q : Vec d ≃ₗ[ℂ] Vec d) (x : Entries d) :
    lin (post q x) = q.toLinearMap.comp (lin x) := lin_coords _

theorem post_poly (q : Vec d ≃ₗ[ℂ] Vec d) (i : Coeff d) :
    PolyOn id (fun x ↦ post q x i) := by
  simp only [post,coords,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
  exact PolyOn.linear_apply (lin_poly (PolyOn.coord id) _) q.toLinearMap i.1

theorem post_mem (q : Vec d ≃ₗ[ℂ] Vec d)
    (h : ∀ u v, q (c u v) = a (q u) (q v)) (hx : x ∈ space b c) :
    post q x ∈ space b a := by
  obtain ⟨hi,hm⟩ := hx
  constructor
  · change Function.Bijective (lin _)
    rw [lin_post]
    exact q.bijective.comp hi
  intro u v
  simp only [lin_post,LinearMap.comp_apply,LinearEquiv.coe_coe,hm u v,h]

@[simp] theorem post_left (q : Vec d ≃ₗ[ℂ] Vec d) (x : Entries d) :
    post q.symm (post q x) = x := by
  apply lin_injective
  ext u i
  simp

theorem image_space (b : Law d) (q : Vec d ≃ₗ[ℂ] Vec d)
    (h : ∀ u v, q (c u v) = a (q u) (q v)) :
    post q '' space b c = space b a := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hx ↦ post_mem q h hx)) ?_
  intro x hx
  have hh (u v) : q.symm (a u v) = c (q.symm u) (q.symm v) := by
    apply q.injective
    rw [h,q.apply_symm_apply,q.apply_symm_apply,q.apply_symm_apply]
  exact ⟨post q.symm x,post_mem _ hh hx,post_left q.symm x⟩

theorem space_dim_le (b : Law d) (h : a ∈ lawOrbit c) :
    affineDim (space b a) ≤ affineDim (space b c) := by
  obtain ⟨q,hq⟩ := h
  rw [← image_space b q hq]
  exact affineDim_polynomial_image _ (post_poly q)

theorem space_dim (h : c ∈ lawOrbit b) :
    affineDim (space b c) = affineDim (stabilizer b) :=
  le_antisymm (space_dim_le b h) (space_dim_le b (lawOrbit_symm h))

end TerminalGeometry.LawIsom

end

end IsomSpace

section IsomExtension

/-!
# Isomorphisms of unital local algebras in radical coordinates

Extension fixes the scalars, and restriction is computed by projecting
onto the radical summand. The two constructions are inverse on maps.
-/

noncomputable section
open HilbertModality TerminalGeometry.LawIsom
namespace TerminalGeometry.RadicalFrame

variable {d : ℕ} {A B : LocalModel} {b c : Law d}
  (F : RadicalFrame A b) (G : RadicalFrame B c)

def radicalMap (e : A.carrier ≃ₐ[ℂ] B.carrier) : Vec d →ₗ[ℂ] Vec d :=
  G.coord.comp (e.toLinearMap.comp F.f)

theorem map_radical (e : A.carrier ≃ₐ[ℂ] B.carrier) (u : Vec d) :
    G.f (F.radicalMap G e u) = e (F.f u) := by
  have h : e (F.f u) ∈ maximal B := by
    change ¬IsUnit (e (F.f u))
    have hn : ¬IsUnit (F.f u) := (F.mem _).mp ⟨u,rfl⟩
    exact fun h ↦ hn (by simpa using h.map e.symm)
  obtain ⟨v,hv⟩ := (G.mem _).mpr h
  change G.f (G.coord (e (F.f u))) = _
  rw [← hv,G.coord_f]

theorem radicalMap_bijective (e : A.carrier ≃ₐ[ℂ] B.carrier) :
    Function.Bijective (F.radicalMap G e) := by
  have hi : Function.Injective (F.radicalMap G e) := by
    intro u v h
    apply F.inj
    apply e.injective
    rw [← F.map_radical G, ← F.map_radical G e v, h]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

def isoCoords (e : A.carrier ≃ₐ[ℂ] B.carrier) : Entries d := coords (F.radicalMap G e)

theorem isoCoords_mem (e : A.carrier ≃ₐ[ℂ] B.carrier) :
    F.isoCoords G e ∈ space b c := by
  constructor
  · change Function.Bijective (lin (coords _))
    rw [lin_coords]
    exact F.radicalMap_bijective G e
  intro u v
  rw [isoCoords,lin_coords]
  apply G.inj
  rw [F.map_radical,G.mul,F.map_radical,F.map_radical,F.mul,map_mul]

theorem isoCoords_injective : Function.Injective (F.isoCoords G) := by
  intro e f h
  have hm : F.radicalMap G e = F.radicalMap G f := by
    simpa only [isoCoords,lin_coords] using congrArg lin h
  apply AlgEquiv.ext
  intro x
  obtain ⟨s,u,rfl⟩ := F.decompose x
  rw [map_add,map_add,e.commutes,f.commutes,← F.map_radical G,← F.map_radical G f,hm]

def liftLinear (q : Vec d ≃ₗ[ℂ] Vec d) : A.carrier ≃ₗ[ℂ] B.carrier :=
  F.split.symm.trans (((LinearEquiv.refl ℂ ℂ).prodCongr q).trans G.split)

theorem liftLinear_apply (q : Vec d ≃ₗ[ℂ] Vec d) (s : ℂ) (u : Vec d) :
    F.liftLinear G q (algebraMap ℂ A.carrier s + F.f u) =
      algebraMap ℂ B.carrier s + G.f (q u) :=
  congrArg (((LinearEquiv.refl ℂ ℂ).prodCongr q).trans G.split)
    (F.split.symm_apply_apply (s,u))

theorem product_split (s t : ℂ) (u v : Vec d) :
    (algebraMap ℂ A.carrier s + F.f u) * (algebraMap ℂ A.carrier t + F.f v) =
      algebraMap ℂ A.carrier (s*t) + F.f (s • v + t • u + b u v) := by
  rw [map_mul,map_add,map_add,map_smul,map_smul,F.mul,Algebra.smul_def,Algebra.smul_def]
  ring

def liftIso (x : space b c) : A.carrier ≃ₐ[ℂ] B.carrier := by
  let q := equiv x.property.1
  refine AlgEquiv.ofLinearEquiv (F.liftLinear G q) ?_ ?_
  · simpa using F.liftLinear_apply G q 1 0
  intro a a'
  obtain ⟨s,u,rfl⟩ := F.decompose a
  obtain ⟨t,v,rfl⟩ := F.decompose a'
  have hm : q (b u v) = c (q u) (q v) := x.property.2 u v
  rw [F.product_split,F.liftLinear_apply,F.liftLinear_apply,F.liftLinear_apply,
    G.product_split,map_add q,map_add q,map_smul q,map_smul q,hm]

theorem liftIso_f (x : space b c) (u : Vec d) :
    F.liftIso G x (F.f u) = G.f (lin x.val u) := by
  simpa using F.liftLinear_apply G (equiv x.property.1) 0 u

theorem isoCoords_lift (x : space b c) : F.isoCoords G (F.liftIso G x) = x.val := by
  apply lin_injective
  rw [isoCoords,lin_coords]
  apply LinearMap.ext
  intro u
  apply G.inj
  rw [map_radical,liftIso_f]

def isoEquiv : (A.carrier ≃ₐ[ℂ] B.carrier) ≃ space b c where
  toFun e := ⟨F.isoCoords G e,F.isoCoords_mem G e⟩
  invFun := F.liftIso G
  left_inv e := F.isoCoords_injective G (F.isoCoords_lift G ⟨_,F.isoCoords_mem G e⟩)
  right_inv x := Subtype.ext (F.isoCoords_lift G x)

theorem isoCoords_range : Set.range (F.isoCoords G) = space b c :=
  Set.Subset.antisymm (Set.range_subset_iff.mpr (F.isoCoords_mem G))
    (fun x h ↦ ⟨_,F.isoCoords_lift G ⟨x,h⟩⟩)

end TerminalGeometry.RadicalFrame

end

end IsomExtension

section IsomFull

/-!
# Comparing full matrices with radical matrices

Take arbitrary bases, possibly mixing the unit and the radical.
Each coordinate system on algebra isomorphisms is polynomial in
the other. In particular their affine dimensions agree.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {A B : LocalModel} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Full unital isomorphisms in the specified bases. -/
def fullMatrix (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (e : A.carrier ≃ₐ[ℂ] B.carrier) : κ × ι → ℂ :=
  fun p ↦ V.coord p.1 (e (U p.2))

variable (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)

theorem fullMatrix_eval (a : A.carrier) (L : B.carrier →ₗ[ℂ] ℂ) :
    PolyOn (fullMatrix U V) (fun e ↦ L (e a)) := by
  have hh (i : ι) : PolyOn (fullMatrix U V) (fun e ↦ L (e (U i))) := by
    refine (PolyOn.sum (f := fun e j ↦ fullMatrix U V e (j,i) * L (V j))
      (fun j ↦ (PolyOn.coord _ (j,i)).mul (PolyOn.const _ _))).congr fun e ↦ ?_
    rw [← show L (∑ j, V.repr (e (U i)) j • V j) = L (e (U i)) from
      congrArg L (V.sum_repr _)]
    simp only [map_sum,map_smul,smul_eq_mul,fullMatrix,Basis.coord_apply]
  refine (PolyOn.sum (f := fun (e : A.carrier ≃ₐ[ℂ] B.carrier) i ↦
    U.repr a i * L (e (U i)))
    (fun i ↦ (PolyOn.const _ _).mul (hh i))).congr fun e ↦ ?_
  rw [← show L (e (∑ i, U.repr a i • U i)) = L (e a) from
    congrArg (fun x ↦ L (e x)) (U.sum_repr _)]
  simp only [map_sum,map_smul,smul_eq_mul]

namespace RadicalFrame

open LawIsom
variable {d : ℕ} {b c : Law d} (F : RadicalFrame A b) (G : RadicalFrame B c)

theorem radical_from_full (i : Coeff d) :
    PolyOn (fullMatrix U V) (fun e ↦ F.isoCoords G e i) := by
  simp only [isoCoords,coords,LinearMap.toMatrix'_apply]
  exact fullMatrix_eval U V (F.f _) ((LinearMap.proj i.1).comp G.coord)

omit [Fintype ι] [Fintype κ] in
theorem full_from_radical (i : κ × ι) :
    PolyOn (F.isoCoords G) (fun e ↦ fullMatrix U V e i) := by
  obtain ⟨s,u,h⟩ := F.decompose (U i.2)
  have hpoly := polynomial_linear (lin_poly (PolyOn.coord (F.isoCoords G)) u)
    ((V.coord i.1).comp G.f)
  refine ((PolyOn.const _ (V.coord i.1 (algebraMap ℂ B.carrier s))).add hpoly).congr
    (fun e ↦ ?_)
  rw [fullMatrix,h,map_add,e.commutes,map_add,LinearMap.comp_apply,isoCoords,
    lin_coords,F.map_radical]

include F G in
theorem full_dim : affineDim (Set.range (fullMatrix U V)) = affineDim (space b c) := by
  rw [← F.isoCoords_range G]
  exact le_antisymm (affineDim_param_le (full_from_radical U V F G))
    (affineDim_param_le (radical_from_full U V F G))

end RadicalFrame

end TerminalGeometry

end

end IsomFull

section IsomIncidence

/-!
# The two projections of the isomorphism incidence

Over an orbit point we see the isomorphism matrices. Over an
invertible matrix we see just its transported product.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.LawIsom

variable {d : ℕ}
open Fibers

def incidence (b : Law d) : Relation (LawIndex d) (Coeff d) :=
  fun z ↦ space b (lawOfCoordinates z)

def targets (b : Law d) : Set (LawIndex d → ℂ) := lawCoordinates '' lawOrbit b

theorem incidence_graph (b : Law d) : ConstructibleSet (graph (incidence b)) := by
  let X := fun z : LawIndex d ⊕ Coeff d → ℂ ↦ z ∘ Sum.inr
  let C := fun z : LawIndex d ⊕ Coeff d → ℂ ↦ lawOfCoordinates (z ∘ Sum.inl)
  have hx (i) : PolyOn id (fun z ↦ X z i) := PolyOn.coord id _
  have hc (i) : PolyOn id (fun z ↦ lawCoordinates (C z) i) := by
    simp only [C,lawCoordinates_lawOfCoordinates]
    exact PolyOn.coord id _
  exact ((constructible_gl d).preimage hx).inter (homs_equations b hx hc).constructible

theorem targets_iff (b : Law d) (z : LawIndex d → ℂ) :
    z ∈ targets b ↔ (incidence b z).Nonempty := by
  rw [incidence, nonempty_iff]
  constructor
  · rintro ⟨c,h,rfl⟩
    rwa [lawOfCoordinates_lawCoordinates]
  exact fun h ↦ ⟨_,h,lawCoordinates_lawOfCoordinates _⟩

theorem targets_constructible (b : Law d) : ConstructibleSet (targets b) := by
  convert (incidence_graph b).project using 1
  ext z
  rw [targets_iff]
  simp [graph,Set.Nonempty,Function.comp_def]

theorem targets_nonempty (b : Law d) : (targets b).Nonempty :=
  ⟨_,_,lawOrbit_refl _,rfl⟩

theorem reverse_singleton (b : Law d) {x : Entries d} (hx : x ∈ gl d) :
    reverse (incidence b) (targets b) x =
      {lawCoordinates (transport (equiv hx) b)} := by
  let q := equiv hx
  ext z
  constructor
  · rintro ⟨⟨c,_,rfl⟩,h⟩
    rw [incidence,lawOfCoordinates_lawCoordinates] at h
    have hm : ∀ u v, q (b u v) = c (q u) (q v) := h.2
    have he : c = transport q b := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      rw [transport_apply,hm,q.apply_symm_apply,q.apply_symm_apply]
    exact congrArg lawCoordinates he
  rintro (rfl : z = _)
  refine ⟨⟨_,transport_mem q b,rfl⟩,?_⟩
  rw [incidence,lawOfCoordinates_lawCoordinates]
  refine ⟨hx,fun u v ↦ ?_⟩
  change q (b u v) = transport q b (q u) (q v)
  rw [transport_apply,q.symm_apply_apply,q.symm_apply_apply]

theorem incidence_dim (b : Law d) :
    affineDim (overSet (incidence b) (targets b)) = natDim (d^2) := by
  have h : ∀ z ∈ targets b, incidence b z ⊆ gl d := fun _ _ _ h ↦ h.1
  rw [reverse_dim h]
  have hd := decomposition _ (reverse_def (incidence_graph b) (targets_constructible b))
  have he : ∀ x ∈ gl d, affineDim (reverse (incidence b) (targets b) x) = natDim 0 :=
    fun _ hx ↦ (congrArg affineDim (reverse_singleton b hx)).trans (affineDim_singleton _)
  rw [hd.dimension (gl_nonempty d) he,gl_dim,← natDim_add,Nat.add_zero]

theorem orbit_stabilizer (b : Law d) :
    lawDim (lawOrbit b) + affineDim (stabilizer b) = natDim (d^2) := by
  obtain ⟨n,hn⟩ := affine_nat (stabilizer_nonempty b)
  have hd := decomposition _ (incidence_graph b)
  have he : ∀ z ∈ targets b, affineDim (incidence b z) = natDim n := by
    rintro _ ⟨c,h,rfl⟩
    rw [incidence,lawOfCoordinates_lawCoordinates,space_dim h,hn]
  rw [hn, ← incidence_dim b,hd.dimension (targets_nonempty b) he]
  rfl

end TerminalGeometry.LawIsom

end

end IsomIncidence

section IsomDimension

/-!
# Dimension of a nonempty space of isomorphisms

The two independent calculations of orbit dimension identify the
dimension of the stabilizer with that of the derivation space.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.LawIsom

variable {d : ℕ} {b c : Law d}

theorem stabilizer_dimension (b : Law d) :
    affineDim (stabilizer b) = natDim (derivationDim b) := by
  obtain ⟨m,hm⟩ := Fibers.affine_nat (stabilizer_nonempty b)
  have h := orbit_stabilizer b
  rw [orbit_rank,hm,← natDim_add] at h
  exact hm.trans (congrArg natDim (Nat.add_left_cancel
    ((natDim_injective h).trans (tangent_dimensions b).symm)))

theorem dimension (h : c ∈ lawOrbit b) :
    affineDim (space b c) = natDim (derivationDim b) :=
  (space_dim h).trans (stabilizer_dimension b)

theorem dimension_target (h : c ∈ lawOrbit b) :
    affineDim (space b c) = natDim (derivationDim c) := by
  have hb := orbit_rank c
  rw [lawOrbit_eq h, orbit_rank] at hb
  have he := natDim_injective hb
  have := tangent_dimensions b
  have := tangent_dimensions c
  rw [dimension h,show derivationDim b = derivationDim c by omega]

theorem class_stabilizer {H : HF} (a : Classes H)
    (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    affineDim (stabilizer b) = natDim (derivations a) := by
  rw [derivations_eq a b h, stabilizer_dimension]

end TerminalGeometry.LawIsom

end

end IsomDimension

section AutomorphismDimension

/-!
# Dimension of the group of unital algebra automorphisms

The full matrix locus uses actual algebra equivalences as its
parameters. The result holds in every pair of bases, which may be
unrelated to one another or to the radical filtration.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

variable {A B : LocalModel} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace RadicalFrame

variable {d : ℕ} {b : Law d} (F : RadicalFrame A b)

def transfer (e : A.carrier ≃ₐ[ℂ] B.carrier) : RadicalFrame B b where
  f := e.toLinearMap.comp F.f
  inj := e.injective.comp F.inj
  range := by
    ext y
    rw [powerSpace,pow_one]
    change (∃ u, e (F.f u) = y) ↔ ¬ IsUnit y
    constructor
    · rintro ⟨u,rfl⟩ h
      exact (show ¬IsUnit (F.f u) from (F.mem _).mp ⟨u,rfl⟩) (by simpa using h.map e.symm)
    intro h
    have hh : e.symm y ∈ maximal A := by
      change ¬IsUnit (e.symm y)
      exact fun k ↦ h (by simpa using k.map e)
    obtain ⟨u,hu⟩ := (F.mem _).mpr hh
    exact ⟨u,by rw [hu,e.apply_symm_apply]⟩
  mul := by intro u v; simp [F.mul]

theorem aut_dim : affineDim (Set.range (F.isoCoords F)) =
    natDim (finrank ℂ (Derivation ℂ A.carrier A.carrier)) := by
  rw [F.isoCoords_range, ← F.equivalence.finrank_eq]
  exact LawIsom.stabilizer_dimension b

end RadicalFrame

theorem isomorphism_dimension (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : Isomorphic A B) :
    affineDim (Set.range (fullMatrix U V)) =
      natDim (finrank ℂ (Derivation ℂ A.carrier A.carrier)) := by
  obtain ⟨e⟩ := h
  obtain ⟨b,hb⟩ := exists_law_of_rank A _ rfl
  obtain ⟨F⟩ := RadicalFrame.nonempty hb
  rw [RadicalFrame.full_dim U V F (F.transfer e), ← local_derivations hb]
  exact LawIsom.stabilizer_dimension b

/-- The automorphism group in an arbitrary basis, including the unit. -/
theorem automorphism_dimension (U : Basis ι ℂ A.carrier) :
    affineDim (Set.range (fullMatrix U U)) =
      natDim (finrank ℂ (Derivation ℂ A.carrier A.carrier)) :=
  isomorphism_dimension U U ⟨AlgEquiv.refl⟩

omit [Fintype ι] [Fintype κ] in
theorem empty_isomorphism_dimension (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : ¬ Isomorphic A B) : affineDim (Set.range (fullMatrix U V)) = ⊥ := by
  have he : Set.range (fullMatrix U V) = ∅ := by
    ext x
    exact ⟨fun ⟨e,_⟩ ↦ (h ⟨e⟩).elim,False.elim⟩
  rw [he,affineDim_empty]

end TerminalGeometry

end

end AutomorphismDimension
