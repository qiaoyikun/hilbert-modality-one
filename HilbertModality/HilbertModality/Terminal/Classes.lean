import HilbertModality.BinaryPair
import HilbertModality.Chart
import HilbertModality.Chevalley
import HilbertModality.Components
import HilbertModality.FamilyComparison
import HilbertModality.FiniteDecision
import HilbertModality.IncidenceChange
import HilbertModality.Isomorphism
import HilbertModality.LawLocus
import HilbertModality.LawToIdeal
import HilbertModality.Terminal.OrbitRanks
import HilbertModality.TransportProof
import HilbertModality.TruncationRanks
import Mathlib.Data.Complex.Cardinality
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Cover
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Irreducible

section Classes

/-!
# Unmarked isomorphism classes

The carrier is the companion library's quotient of actual local algebras. The chosen
radical basis used to define the order disappears in the criterion for any two laws.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

abbrev Classes := IsomorphismClasses
abbrev Locus (H : HF) := ↥(X H)

variable {H : HF}

/-- A choice of radical coordinates for the class. -/
def rep (a : Classes H) : Locus H :=
  ⟨a.out.property.exists_law.choose, a.out.property.exists_law.choose_spec.1⟩

theorem rep_models (a : Classes H) : ModelsLaw a.out.val (rep a).val :=
  a.out.property.exists_law.choose_spec.2

private def model (b : Locus H) : {A : LocalModel // HasHilbert A H} :=
  ⟨((lawRealization H).2.1 b b.property).choose,
    ((lawRealization H).2.1 b b.property).choose_spec.1⟩

private theorem model_models (b : Locus H) : ModelsLaw (model b).val b.val :=
  ((lawRealization H).2.1 b b.property).choose_spec.2

/-- Unitization followed by passage to the unmarked isomorphism class. -/
def ofLaw (b : Locus H) : Classes H := Quotient.mk (algebraIsomorphism H) (model b)

theorem eq_ofLaw_iff (a : Classes H) (b : Locus H) :
    a = ofLaw b ↔ b.val ∈ lawOrbit (rep a).val := by
  calc
    a = ofLaw b ↔ Quotient.mk (algebraIsomorphism H) a.out = ofLaw b := by
      rw [Quotient.out_eq]
    _ ↔ Isomorphic a.out.val (model b).val := Quotient.eq
    _ ↔ _ := isomorphic_iff_lawOrbit (rep_models a) (model_models b)

@[simp] theorem ofLaw_rep (a : Classes H) : ofLaw (rep a) = a :=
  ((eq_ofLaw_iff a _).mpr (lawOrbit_refl _)).symm

theorem ofLaw_surjective (H : HF) : Function.Surjective (ofLaw (H := H)) :=
  fun a ↦ ⟨rep a, ofLaw_rep a⟩

theorem rep_injective (H : HF) : Function.Injective (rep (H := H)) :=
  Function.LeftInverse.injective ofLaw_rep

theorem ofLaw_eq_iff (b c : Locus H) :
    ofLaw b = ofLaw c ↔ c.val ∈ lawOrbit b.val :=
  Quotient.eq.trans (isomorphic_iff_lawOrbit (model_models b) (model_models c))

theorem rep_ofLaw_orbit (b : Locus H) : (rep (ofLaw b)).val ∈ lawOrbit b.val :=
  lawOrbit_symm ((eq_ofLaw_iff _ b).mp rfl)

/-- The more special class is lower. -/
scoped instance classOrder (H : HF) : PartialOrder (Classes H) where
  le a b := Degenerates (rep b).val (rep a).val
  le_refl _ := Degenerates.refl _
  le_trans _ _ _ h k := Degenerates.trans k h
  le_antisymm a b h k := by
    have he := (ofLaw_eq_iff (rep a) (rep b)).mpr (Degenerates.antisymm k h)
    simpa only [ofLaw_rep] using he

theorem le_iff (a b : Classes H) :
    a ≤ b ↔ Degenerates (rep b).val (rep a).val := Iff.rfl

/-- This characterizes the order with no hypothesis on the chosen representatives. -/
theorem ofLaw_le_iff (b c : Locus H) :
    ofLaw c ≤ ofLaw b ↔ Degenerates b.val c.val := by
  rw [le_iff, degenerates_iff, lawOrbit_eq (rep_ofLaw_orbit b),
    lawOrbit_eq (rep_ofLaw_orbit c), degenerates_iff]

theorem ofLaw_le_iff_relative_closure (b c : Locus H) :
    ofLaw c ≤ ofLaw b ↔ c.val ∈ X H ∩ lawClosure (lawOrbit b.val) :=
  (ofLaw_le_iff b c).trans (and_iff_right c.property).symm

/-- Construct the classification from a complete family of representatives and
an exact specialization criterion. Antisymmetry then proves separation. -/
def labelIso {V : Type} [PartialOrder V] (f : V → Locus H)
    (exhaustive : ∀ b : Locus H, ∃ v, b.val ∈ lawOrbit (f v).val)
    (order : ∀ v w, Degenerates (f v).val (f w).val ↔ w ≤ v) : V ≃o Classes H := by
  have ho (v w : V) : ofLaw (f v) ≤ ofLaw (f w) ↔ v ≤ w :=
    (ofLaw_le_iff _ _).trans (order w v)
  have hinj : Function.Injective (fun v ↦ ofLaw (f v)) := by
    intro v w h
    exact le_antisymm ((ho v w).mp (le_of_eq h)) ((ho w v).mp (le_of_eq h.symm))
  have hsurj : Function.Surjective (fun v ↦ ofLaw (f v)) := by
    intro b
    obtain ⟨v, hv⟩ := exhaustive (rep b)
    exact ⟨v, ((ofLaw_eq_iff _ _).mpr hv).trans (ofLaw_rep b)⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun {v w} ↦ ho v w⟩

/-- The finite-list criterion, including existence, on arbitrary input lists. -/
theorem finite_list (H : HF) : Nonempty (Classes H) ∧ Finite (Classes H) ↔ FiniteShape H :=
  finite_nonempty_classes_iff_shape H

end TerminalGeometry

end

end Classes

section PresentationSpace

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Presentations without a choice of generators

The topology is generated by the principal opens in all quotient charts.
Each mark is a vector in the truncated polynomial ring, and its image is
prescribed in the quotient. No homogeneity condition is imposed.
-/

/-- A point of the Grassmannian locus of ideals giving the function H. -/
@[ext] structure Space (H : HF) where
  J : Ideal (HilbertModality.Trunc H)
  mem : J ∈ Y H

variable {H : HF}

def law (K : Space H) : Locus H :=
  ⟨(exists_presents_of_mem_Y K.mem).choose, (exists_presents_of_mem_Y K.mem).choose_spec.1⟩

theorem law_presents (K : Space H) : Presents H (law K).val K.J :=
  (exists_presents_of_mem_Y K.mem).choose_spec

def classOf (K : Space H) : Classes H := ofLaw (law K)

theorem classOf_eq {K : Space H} {b : Locus H} (h : Presents H b.val K.J) :
    classOf K = ofLaw b :=
  (ofLaw_eq_iff _ _).mpr ((presents_orbit_iff (law_presents K) h).mpr (idealOrbit_refl _ _))

theorem classOf_surjective (H : HF) : Function.Surjective (classOf (H := H)) := by
  intro a
  obtain ⟨J,h⟩ := exists_presents_of_mem_X (rep a).property
  exact ⟨⟨J,h.2.1⟩,(classOf_eq (b := rep a) h).trans (ofLaw_rep a)⟩

def fiber (a : Classes H) : Set (Space H) := {K | classOf K = a}

theorem fiber_nonempty (a : Classes H) : (fiber a).Nonempty := classOf_surjective H a

/-- The orbit is for the full group of substitutions of the truncated ring. -/
theorem mem_fiber_iff (K J : Space H) :
    K ∈ fiber (classOf J) ↔ K.J ∈ idealOrbit H J.J :=
  eq_comm.trans ((ofLaw_eq_iff (law J) (law K)).trans
    (presents_orbit_iff (law_presents J) (law_presents K)))

abbrev QuotMap (H : HF) := HilbertModality.Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)
abbrev ChartPoly (H : HF) := MvPolynomial (ChartIndex H) ℂ

def Normalized (K : Space H) (u : Marks H) (q : QuotMap H) : Prop :=
  (∀ i, q (u i) = basisVector i) ∧ ∀ x, q x = 0 ↔ x ∈ K.J

theorem has_chart (K : Space H) : ∃ u q, Normalized K u q := by
  obtain ⟨u,_,J,hJ,q,hq,hk,_⟩ := exists_chart (Set.mem_singleton K.J) K.mem
  obtain rfl : J = K.J := hJ
  exact ⟨u,q,hq,hk⟩

def coords (q : QuotMap H) (j : ChartIndex H) : ℂ := q (wordValue H j.1) j.2

def basic (u : Marks H) (p : ChartPoly H) : Set (Space H) :=
  {K | ∃ q, Normalized K u q ∧ MvPolynomial.eval (coords q) p ≠ 0}

def generators (H : HF) : Set (Set (Space H)) := {U | ∃ u p, basic u p = U}

instance (H : HF) : TopologicalSpace (Space H) :=
  TopologicalSpace.generateFrom (generators H)

theorem basic_open (u : Marks H) (p : ChartPoly H) : IsOpen (basic u p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := generators H) ⟨u,p,rfl⟩

theorem Normalized.unique {K : Space H} {u : Marks H} {q q' : QuotMap H}
    (h : Normalized K u q) (h' : Normalized K u q') : q = q' :=
  normalized_map_unique h.1 h.2 h'.1 h'.2

theorem Normalized.mem_basic {K : Space H} {u : Marks H} {q : QuotMap H}
    (h : Normalized K u q) (p : ChartPoly H) :
    K ∈ basic u p ↔ MvPolynomial.eval (coords q) p ≠ 0 := by
  constructor
  · rintro ⟨q',hq',hp⟩
    rwa [h.unique hq']
  exact fun hp ↦ ⟨q,h,hp⟩

theorem mem_basic_iff (K : Space H) (u : Marks H) (p : ChartPoly H) :
    K ∈ basic u p ↔ ∃ z ∈ chart H {K.J} u, MvPolynomial.eval z p ≠ 0 := by
  constructor
  · rintro ⟨q,hq,hp⟩
    exact ⟨coords q,⟨K.J,rfl,q,hq.1,hq.2,fun _ _ ↦ rfl⟩,hp⟩
  rintro ⟨z,⟨J,hJ,q,hq,hk,he⟩,hp⟩
  obtain rfl : J = K.J := hJ
  obtain rfl : z = coords q := funext fun i ↦ he i.1 i.2
  exact ⟨q,⟨hq,hk⟩,hp⟩

end TerminalGeometry.Presentation

end

end PresentationSpace

section PresentationParams

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Evaluating words in a varying law

A parameter consists of a law, images of generators and a translation
of the unit. The latter lets us work with any quotient frame. We keep
the evaluated linear map in the parameter so its kernel is canonical.
-/

structure Param (H : HF) where
  b : Locus H
  L : BottomMap H
  compat : Compatible H b.val L

abbrev Input (H : HF) := LawIndex (radicalDim H) ⊕ GeneratorIndex H
abbrev InputPoly (H : HF) := MvPolynomial (Input H) ℂ

variable {H : HF}

def input (t : Param H) : Input H → ℂ :=
  Sum.elim (lawCoordinates t.b.val) (generatorData t.L)

theorem vary (b : Locus H) (v : GeneratorIndex H → ℂ) :
    ∃ t : Param H, t.b = b ∧ generatorData t.L = v := by
  obtain ⟨L,h,hv,h1⟩ := exists_compatible b.property
    (fun i j ↦ v (some i,j)) (fun j ↦ v (none,j))
  refine ⟨⟨b,L,h⟩,rfl,?_⟩
  funext ⟨i,j⟩
  cases i with
  | none => exact congrFun h1 j
  | some i => exact congrFun (hv i) j

structure Maps (t : Param H) (K : Space H) : Prop where
  presents : Presents H t.b.val K.J
  surj : Function.Surjective (wide H t.L)
  kernel : ∀ x, wide H t.L x = 0 ↔ x ∈ K.J

variable {t : Param H} {K J : Space H} {u : Marks H} {q : QuotMap H}

theorem Maps.unique (h : Maps t K) (h' : Maps t J) : K = J :=
  Space.ext (Ideal.ext fun x ↦ (h.kernel x).symm.trans (h'.kernel x))

theorem Maps.class_eq (h : Maps t K) : classOf K = ofLaw t.b :=
  classOf_eq h.presents

theorem Maps.good (h : Maps t K) (hn : Normalized K u q) : GoodFrame u t.L := by
  refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp ?_))
  intro v
  obtain ⟨x,rfl⟩ := h.surj v
  exact ⟨q x,(wide_eq_frame hn.1 hn.2 h.kernel x).symm⟩

theorem good_maps (h : GoodFrame u t.L) :
    ∃ K q, Maps t K ∧ Normalized K u q := by
  have hs := goodFrame_surjective h
  obtain ⟨J,hp,hk⟩ := compatible_presents t.b.property t.compat hs
  obtain ⟨q,hq,hkq⟩ := exists_frame_chart h hk
  exact ⟨⟨J,hp.2.1⟩,q,⟨hp,hs,hk⟩,hq,hkq⟩

theorem Normalized.lift (hn : Normalized K u q)
    {r : FrameIndex H → ℂ} (hr : (frame u r).det ≠ 0) :
    ∃ t, Maps t K ∧ rows u t.L = r := by
  obtain ⟨L,hL,hl⟩ := exists_chart_frame K.mem hn.1 hn.2 r hr
  have hg : GoodFrame u L := by unfold GoodFrame; rwa [hL]
  have hs := goodFrame_surjective hg
  obtain ⟨b,hp,hc⟩ := exists_law_of_wide K.mem hs hl
  exact ⟨⟨⟨b,hp.1⟩,L,hc⟩,⟨hp,hs,hl⟩,hL⟩

theorem has_param (K : Space H) : ∃ t, Maps t K := by
  obtain ⟨u,q,hn⟩ := has_chart K
  obtain ⟨_,hr⟩ := exists_frame K.mem hn.1 hn.2
  obtain ⟨t,h,_⟩ := hn.lift hr
  exact ⟨t,h⟩

theorem poly_bottom {Ω ι : Type} {x : Ω → ι → ℂ} (f : Ω → Param H)
    (h : ∀ i, PolyOn x (fun t ↦ input (f t) i)) (a j) :
    PolyOn x (fun t ↦ (f t).L a j) :=
  polyOn_bottom x (fun t ↦ (f t).b.val) (fun t ↦ (f t).L)
    (fun t ↦ (f t).compat) (fun i ↦ h (.inl i))
    (fun i k ↦ h (.inr (some i,k))) (fun k ↦ h (.inr (none,k))) a j

def det (u : Marks H) (t : Param H) : ℂ := (frame u (rows u t.L)).det

theorem poly_det (u : Marks H) : PolyOn input (det u) :=
  PolyOn.det (M := fun t : Param H ↦ frame u (rows u t.L))
    (polyOn_frame u (fun t : Param H ↦ rows u t.L)
      (fun j ↦ poly_bottom id (PolyOn.coord input) (u j.1) j.2))

end TerminalGeometry.Presentation

end

end PresentationParams

section PresentationPullback

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Pulling open sets back to laws and generators

Every open condition is locally detected by a single polynomial in the law
and the generator data. In particular the determinant used to express the
quotient map can be included among the nonvanishing conditions.
-/

open MvPolynomial

/-- Clear a single inverse coordinate on a principal open. -/
theorem clear_inverse {Ω ι : Type} {x : Ω → ι → ℂ} {d f : Ω → ℂ}
    (hd : PolyOn x d) (hn : ∀ t, d t ≠ 0) (hf : PolyOn (invertCoord x d) f) :
    ∃ n : ℕ, PolyOn x (fun t ↦ f t * d t ^ n) := by
  have hcoord (i : ι ⊕ Unit) :
      ∃ n : ℕ, PolyOn x (fun t ↦ invertCoord x d t i * d t ^ n) := by
    cases i with
    | inl i =>
      exact ⟨0,(PolyOn.coord x i).congr fun t ↦ by rw [pow_zero,mul_one]; rfl⟩
    | inr i =>
      refine ⟨1,(PolyOn.const x 1).congr fun t ↦ ?_⟩
      rw [pow_one]
      exact (inv_mul_cancel₀ (hn t)).symm
  obtain ⟨p,hp⟩ := hf
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,(PolyOn.const x c).congr fun t ↦ by rw [eval_C,pow_zero,mul_one]⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hq⟩ := hq
    refine ⟨m+n,((hm.mul (hd.pow n)).add (hq.mul (hd.pow m))).congr fun t ↦ ?_⟩
    rw [map_add,add_mul,pow_add,← mul_assoc,mul_comm (d t ^ m),← mul_assoc]
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hi⟩ := hcoord i
    refine ⟨m+n,(hm.mul hi).congr fun t ↦ ?_⟩
    rw [map_mul,eval_X,pow_add,mul_mul_mul_comm]

variable {H : HF}

/-- A principal open in quotient coordinates pulls back to a principal open. -/
theorem basic_pullback (u : Marks H) (p : ChartPoly H) :
    ∃ R : InputPoly H, ∀ t : Param H,
      eval (input t) R ≠ 0 ↔ ∃ K, Maps t K ∧ K ∈ basic u p := by
  let D := {t : Param H // det u t ≠ 0}
  let d : D → ℂ := fun t ↦ det u t.val
  let x : D → Input H → ℂ := fun t ↦ input t.val
  choose J q hJ hn using fun t : D ↦ good_maps (u := u) (t := t.val) t.property
  have hp : PolyOn (invertCoord x d) (fun t ↦ eval (coords (q t)) p) := by
    have hl := poly_bottom (fun t : D ↦ t.val)
      (fun i ↦ PolyOn.coord (invertCoord x d) (.inl i))
    have hz := polyOn_chart (u := u) (J := fun t ↦ (J t).J) (q := q)
      (L := fun t : D ↦ t.val.L) (fun t ↦ (hn t).1) (fun t ↦ (hn t).2)
      (fun t ↦ (hJ t).kernel) (fun t ↦ t.property)
      (PolyOn.coord (invertCoord x d) (.inr ())) hl
    exact PolyOn.eval (y := fun t ↦ coords (q t)) (fun i ↦ hz i.1 i.2) p
  obtain ⟨δ,hδ⟩ := poly_det u
  have hd : PolyOn x d := ⟨δ,fun t ↦ hδ t.val⟩
  obtain ⟨m,P,hP⟩ := clear_inverse hd (fun t ↦ t.property) hp
  refine ⟨δ * P, fun t ↦ ?_⟩
  rw [map_mul,← hδ, mul_ne_zero_iff]
  by_cases ht : det u t ≠ 0
  · let s : D := ⟨t,ht⟩
    have hR : eval (input t) P ≠ 0 ↔ J s ∈ basic u p := by
      change eval (x s) P ≠ 0 ↔ _
      rw [← hP, mul_ne_zero_iff, (hn s).mem_basic, and_iff_left (pow_ne_zero m s.property)]
    rw [and_iff_right ht,hR]
    constructor
    · exact fun hj ↦ ⟨J s,hJ s,hj⟩
    rintro ⟨K,hk,hb⟩
    rwa [(hJ s).unique hk]
  constructor
  · exact fun h ↦ (ht h.1).elim
  rintro ⟨K,hk,q,hq,_⟩
  exact (ht (hk.good hq)).elim

/-- A neighbourhood in the parameter space can be taken to be principal,
even if the open set of ideals involves several different charts. -/
theorem open_pullback {U : Set (Space H)} (hU : IsOpen U)
    {t : Param H} {K : Space H} (h : Maps t K) (hk : K ∈ U) :
    ∃ R : InputPoly H, eval (input t) R ≠ 0 ∧
      ∀ s : Param H, eval (input s) R ≠ 0 → ∃ J, Maps s J ∧ J ∈ U := by
  have hb (u : Marks H) (p : ChartPoly H) (hp : K ∈ basic u p) :
      ∃ R : InputPoly H, eval (input t) R ≠ 0 ∧
        ∀ s : Param H, eval (input s) R ≠ 0 → ∃ J, Maps s J ∧ J ∈ basic u p := by
    obtain ⟨R,hR⟩ := basic_pullback u p
    exact ⟨R,(hR t).mpr ⟨K,h,hp⟩,fun s ↦ (hR s).mp⟩
  change TopologicalSpace.GenerateOpen (generators H) U at hU
  induction hU with
  | basic U hgen =>
    obtain ⟨u,p,rfl⟩ := hgen
    exact hb u p hk
  | univ =>
    obtain ⟨u,q,hn⟩ := has_chart K
    obtain ⟨R,hr,hh⟩ := hb u 1 ((hn.mem_basic 1).mpr (by simp))
    refine ⟨R,hr,fun s hs ↦ ?_⟩
    obtain ⟨J,hJ,_⟩ := hh s hs
    exact ⟨J,hJ,Set.mem_univ _⟩
  | inter A B _ _ hA hB =>
    obtain ⟨p,hp,h⟩ := hA hk.1
    obtain ⟨q,hq,k⟩ := hB hk.2
    refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero hp hq,fun s hs ↦ ?_⟩
    rw [map_mul,mul_ne_zero_iff] at hs
    obtain ⟨I,hI,hi⟩ := h s hs.1
    obtain ⟨J,hJ,hj⟩ := k s hs.2
    obtain rfl := hI.unique hJ
    exact ⟨I,hI,hi,hj⟩
  | sUnion A _ ih =>
    obtain ⟨B,hB,hk⟩ := Set.mem_sUnion.mp hk
    obtain ⟨p,hp,h⟩ := ih B hB hk
    refine ⟨p,hp,fun s hs ↦ ?_⟩
    obtain ⟨J,hJ,hj⟩ := h s hs
    exact ⟨J,hJ,Set.mem_sUnion.mpr ⟨B,hB,hj⟩⟩

end TerminalGeometry.Presentation

end

end PresentationPullback

section PresentationSection

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Polynomial sections over quotient charts

On a given chart we can take the same frame at every point. Its determinant
and reciprocal are constants. Thus a law and generators giving the prescribed
presentation can be chosen polynomially in the chart coordinates.
-/

open MvPolynomial
variable {H : HF}

structure Entry (u : Marks H) where
  point : Space H
  q : QuotMap H
  norm : Normalized point u q

def chartCoords {u : Marks H} (a : Entry u) := coords a.q

theorem chart_section {u : Marks H} (a : Entry u) :
    ∃ f : Entry u → Param H, (∀ y, Maps (f y) y.point) ∧
      ∀ i, PolyOn chartCoords (fun y ↦ input (f y) i) := by
  obtain ⟨r,hr⟩ := exists_frame a.point.mem a.norm.1 a.norm.2
  choose f h hrow using fun y : Entry u ↦ y.norm.lift hr
  have hi : PolyOn chartCoords (fun y ↦ (det u (f y))⁻¹) :=
    (PolyOn.const _ (frame u r).det⁻¹).congr fun y ↦ by rw [det,hrow]
  have hp (j) : PolyOn chartCoords (fun y ↦ rows u (f y).L j) :=
    (PolyOn.const _ (r j)).congr fun y ↦ (congrFun (hrow y) _).symm
  obtain ⟨hb,hL⟩ := polyOn_law_of_chart (u := u)
    (L := fun y ↦ (f y).L) (q := Entry.q) (J := fun y ↦ y.point.J)
    (β := fun y ↦ (f y).b.val) (fun y ↦ y.norm.1) (fun y ↦ y.norm.2)
    (fun y ↦ (h y).kernel) (fun y ↦ (h y).good y.norm) hi
    (fun y ↦ (f y).compat) (fun w j ↦ PolyOn.coord chartCoords (w,j)) hp
  refine ⟨f,h,?_⟩
  rintro (i|i)
  · exact hb i
  exact hL (i.1.elim 1 (varT H)) i.2

/-- Equivalently, openness is ordinary Zariski openness in each
normalized quotient chart, with the relative topology of that chart. -/
theorem open_iff_chart (U : Set (Space H)) :
    IsOpen U ↔ ∀ (u : Marks H) (a : Entry u), a.point ∈ U →
      ∃ p : ChartPoly H, eval (chartCoords a) p ≠ 0 ∧
        ∀ b : Entry u, eval (chartCoords b) p ≠ 0 → b.point ∈ U := by
  constructor
  · intro ho u a ha
    obtain ⟨f,h,hp⟩ := chart_section a
    obtain ⟨R,hr,hR⟩ := open_pullback ho (h a) ha
    obtain ⟨p,he⟩ := PolyOn.eval (y := fun y ↦ input (f y)) hp R
    refine ⟨p,(he a).symm.trans_ne hr,fun b hb ↦ ?_⟩
    obtain ⟨J,hJ,hj⟩ := hR (f b) ((he b).trans_ne hb)
    rwa [(h b).unique hJ]
  intro h
  apply isOpen_iff_forall_mem_open.mpr
  intro K hk
  obtain ⟨u,q,hn⟩ := has_chart K
  obtain ⟨p,hp,h⟩ := h u ⟨K,q,hn⟩ hk
  refine ⟨basic u p,?_,basic_open u p,⟨q,hn,hp⟩⟩
  rintro J ⟨r,hj,hr⟩
  exact h ⟨J,r,hj⟩ hr

theorem closure_iff_chart (U : Set (Space H)) {u : Marks H} (a : Entry u) :
    a.point ∈ closure U ↔ ∀ p : ChartPoly H,
      (∀ b : Entry u, b.point ∈ U → eval (chartCoords b) p = 0) →
      eval (chartCoords a) p = 0 := by
  rw [mem_closure_iff]
  constructor
  · intro h p hp
    by_contra ha
    obtain ⟨J,⟨q,hq,hn⟩,hj⟩ := h _ (basic_open u p) ⟨a.q,a.norm,ha⟩
    exact hn (hp ⟨J,q,hq⟩ hj)
  intro h V ho ha
  obtain ⟨p,hp,hV⟩ := (open_iff_chart V).mp ho u a ha
  by_contra hempty
  apply hp
  apply h p
  intro b hb
  by_contra hne
  exact hempty ⟨b.point,hV b hne,hb⟩

end TerminalGeometry.Presentation

end

end PresentationSection

section Components

/-!
# Components of the fixed-function law locus

An irreducible subset of an affine space is characterized by primality of its
vanishing ideal. Components of a subspace are its maximal irreducible subsets.
This formulation also applies when the subspace itself is only locally closed.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {H : HF}

def orbit (a : Classes H) : Set (Law (radicalDim H)) := lawOrbit (rep a).val

def orbitClosure (a : Classes H) : Set (Law (radicalDim H)) :=
  X H ∩ lawClosure (orbit a)

/-- Closed in the fixed-function locus. -/
def ClosedOrbit (a : Classes H) : Prop := orbitClosure a = orbit a

def IrreducibleIn (H : HF) (S : Set (Law (radicalDim H))) : Prop :=
  S ⊆ X H ∧ (equations S).IsPrime

abbrev Components (H : HF) := {S // Maximal (IrreducibleIn H) S}

theorem orbit_subset (a : Classes H) : orbit a ⊆ X H :=
  lawOrbit_subset_X (rep a).property

theorem orbit_subset_own_closure (a : Classes H) : orbit a ⊆ orbitClosure a :=
  Set.subset_inter (orbit_subset a) (subset_lawClosure _)

theorem equations_orbitClosure (a : Classes H) :
    equations (orbitClosure a) = equations (orbit a) := by
  apply le_antisymm (equations_anti (orbit_subset_own_closure a))
  exact subset_lawClosure_iff.mp Set.inter_subset_right

theorem orbitClosure_irreducible (a : Classes H) : IrreducibleIn H (orbitClosure a) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  rw [equations_orbitClosure]
  exact orbit_prime _

theorem law_in_orbit (b : Locus H) : b.val ∈ orbit (ofLaw b) :=
  (eq_ofLaw_iff _ _).mp rfl

theorem relative_closure_iff (b : Locus H) (a : Classes H) :
    b.val ∈ orbitClosure a ↔ ofLaw b ≤ a := by
  rw [← ofLaw_rep a, ofLaw_le_iff, ofLaw_rep]
  exact and_iff_right b.property

theorem le_iff_equations (a b : Classes H) :
    a ≤ b ↔ equations (orbit b) ≤ equations (orbit a) := degenerates_iff

theorem orbitClosure_subset_iff (a b : Classes H) :
    orbitClosure a ⊆ orbitClosure b ↔ a ≤ b := by
  constructor
  · intro h
    have he := equations_anti h
    rw [equations_orbitClosure, equations_orbitClosure] at he
    exact (le_iff_equations a b).mpr he
  intro h c hc
  let z : Locus H := ⟨c, hc.1⟩
  exact (relative_closure_iff z _).mpr (((relative_closure_iff z _).mp hc).trans h)

theorem orbitClosure_injective (H : HF) : Function.Injective (orbitClosure (H := H)) :=
  fun _ _ h ↦ le_antisymm ((orbitClosure_subset_iff _ _).mp h.le)
    ((orbitClosure_subset_iff _ _).mp h.ge)

theorem closedOrbit_iff (a : Classes H) : ClosedOrbit a ↔ IsMin a := by
  constructor
  · intro h b hb
    have he : (rep b).val ∈ orbitClosure a := ⟨(rep b).property, hb⟩
    rw [show orbitClosure a = orbit a from h] at he
    exact le_of_eq (((eq_ofLaw_iff a (rep b)).mpr he).trans (ofLaw_rep b))
  intro h
  refine Set.Subset.antisymm ?_ (orbit_subset_own_closure _)
  intro b hb
  let z : Locus H := ⟨b, hb.1⟩
  have hz := (relative_closure_iff z a).mp hb
  exact (eq_ofLaw_iff a z).mp (le_antisymm (h hz) hz)

def closedOrbitEquiv (H : HF) : {a : Classes H // ClosedOrbit a} ≃ {a : Classes H // IsMin a} :=
  Equiv.subtypeEquiv (Equiv.refl _) closedOrbit_iff

/-- Finiteness is only needed here. A prime containing a finite intersection
contains one of the ideals, even if the orbits have different dimensions. -/
theorem irreducible_subset_orbitClosure [Finite (Classes H)]
    {S : Set (Law (radicalDim H))} (hs : IrreducibleIn H S) :
    ∃ a : Classes H, S ⊆ orbitClosure a := by
  classical
  letI := Fintype.ofFinite (Classes H)
  let I := fun a : Classes H ↦ equations (orbit a)
  have h : Finset.univ.inf I ≤ equations S := by
    intro p hp
    apply mem_equations.mpr
    intro b hb
    let z : Locus H := ⟨b, hs.1 hb⟩
    have he : p ∈ I (ofLaw z) := (Finset.inf_le (f := I) (Finset.mem_univ (ofLaw z))) hp
    exact mem_equations.mp he _ (law_in_orbit z)
  obtain ⟨a, _, ha⟩ := hs.2.inf_le'.mp h
  exact ⟨a, Set.subset_inter hs.1 (subset_lawClosure_iff.mpr ha)⟩

theorem component_iff_max [Finite (Classes H)] (a : Classes H) :
    Maximal (IrreducibleIn H) (orbitClosure a) ↔ IsMax a := by
  constructor
  · intro h b hb
    exact (orbitClosure_subset_iff _ _).mp
      (h.2 (orbitClosure_irreducible b) ((orbitClosure_subset_iff a b).mpr hb))
  intro h
  refine ⟨orbitClosure_irreducible a, ?_⟩
  intro S hs ha
  obtain ⟨b, hb⟩ := irreducible_subset_orbitClosure hs
  exact hb.trans ((orbitClosure_subset_iff _ _).mpr
    (h ((orbitClosure_subset_iff _ _).mp (ha.trans hb))))

/-- The correspondence takes a maximal class to the closure of its orbit. -/
def componentEquiv (H : HF) [Finite (Classes H)] :
    {a : Classes H // IsMax a} ≃ Components H := by
  let f : {a : Classes H // IsMax a} → Components H :=
    fun a ↦ ⟨orbitClosure a.val, (component_iff_max a.val).mpr a.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (orbitClosure_injective H
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨S, hs⟩
  obtain ⟨a, ha⟩ := irreducible_subset_orbitClosure hs.1
  have he := Set.Subset.antisymm (hs.2 (orbitClosure_irreducible a) ha) ha
  subst S
  exact ⟨⟨a, (component_iff_max a).mp hs⟩, rfl⟩

theorem irreducible_locus_iff [Finite (Classes H)] :
    (equations (X H)).IsPrime ↔ ∃ a : Classes H, ∀ b, b ≤ a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := irreducible_subset_orbitClosure (H := H) ⟨Set.Subset.rfl, h⟩
    exact ⟨a, fun b ↦ (orbitClosure_subset_iff b a).mp (Set.inter_subset_left.trans ha)⟩
  rintro ⟨a, ha⟩
  have he : X H = orbitClosure a :=
    Set.Subset.antisymm (fun b hb ↦ (relative_closure_iff ⟨b, hb⟩ a).mpr (ha _))
      Set.inter_subset_left
  rw [he]
  exact (orbitClosure_irreducible a).2

end TerminalGeometry

end

end Components

section PresentationClosure

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Closure comparison for arbitrary unions of orbits

Let S be any collection of isomorphism classes. Being a limit of the
presentations of classes in S is equivalent to being a limit of their laws.
In particular this does not require finitely many orbits.
-/

open MvPolynomial
variable {H : HF}

def laws (S : Set (Classes H)) : Set (Law (radicalDim H)) :=
  ⋃ a ∈ S, orbit a

theorem laws_subset (S : Set (Classes H)) : laws S ⊆ X H :=
  Set.iUnion₂_subset fun a _ ↦ orbit_subset a

theorem mem_laws (S : Set (Classes H)) (b : Locus H) :
    b.val ∈ laws S ↔ ofLaw b ∈ S := by
  simp only [laws,Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨a,ha,h⟩
    exact (eq_ofLaw_iff a b).mpr h ▸ ha
  exact fun h ↦ ⟨_,h,law_in_orbit b⟩

@[simp] theorem laws_singleton (a : Classes H) : laws {a} = orbit a := by
  simp [laws]

@[simp] theorem laws_univ (H : HF) : laws (Set.univ : Set (Classes H)) = X H :=
  Set.Subset.antisymm (laws_subset _) fun b hb ↦ (mem_laws _ ⟨b,hb⟩).mpr trivial

theorem closure_congr {S : Set (Classes H)} {b c : Locus H}
    (he : ofLaw b = ofLaw c) (h : b.val ∈ lawClosure (laws S)) :
    c.val ∈ lawClosure (laws S) := by
  obtain ⟨g,hg⟩ := (ofLaw_eq_iff b c).mp he
  have hc : transport g b.val = c.val := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  rw [← hc]
  apply map_closure (transport g) (transport_poly g) _ h
  intro z hz
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨a,ha,lawOrbit_trans ho (transport_mem g z)⟩

def combine (b : Law (radicalDim H)) (v : GeneratorIndex H → ℂ) : Input H → ℂ :=
  Sum.elim (lawCoordinates b) v

theorem fix_generators (v : GeneratorIndex H → ℂ) (R : InputPoly H) :
    PolyOn lawCoordinates (fun b ↦ eval (combine (H := H) b v) R) := by
  refine PolyOn.eval (y := fun b ↦ combine (H := H) b v) ?_ R
  rintro (i|i)
  · exact PolyOn.coord lawCoordinates i
  exact PolyOn.const _ (v i)

theorem fix_law (b : Law (radicalDim H)) (R : InputPoly H) :
    PolyOn id (fun v ↦ eval (combine (H := H) b v) R) := by
  refine PolyOn.eval (y := combine (H := H) b) ?_ R
  rintro (i|i)
  · exact PolyOn.const _ (lawCoordinates b i)
  exact PolyOn.coord id i

theorem closure_to_laws {S : Set (Classes H)} {K : Space H} {b : Locus H}
    (he : classOf K = ofLaw b) (hk : K ∈ closure (classOf ⁻¹' S)) :
    b.val ∈ lawClosure (laws S) := by
  obtain ⟨u,q,hn⟩ := has_chart K
  let a : Entry u := ⟨K,q,hn⟩
  obtain ⟨f,h,hp⟩ := chart_section a
  apply closure_congr ((h a).class_eq.symm.trans he)
  refine mem_lawClosure.mpr fun p hvan ↦ ?_
  obtain ⟨R,hR⟩ := PolyOn.eval (y := fun y ↦ lawCoordinates (f y).b.val)
    (fun i ↦ hp (.inl i)) p
  refine (hR a).trans ?_
  refine (closure_iff_chart _ a).mp hk R fun y hy ↦ ?_
  rw [← hR]
  exact mem_equations.mp hvan _ ((mem_laws _ (f y).b).mpr ((h y).class_eq ▸
    (show classOf y.point ∈ S from hy)))

theorem closure_to_ideals {S : Set (Classes H)} {K : Space H} {b : Locus H}
    (he : classOf K = ofLaw b) (hb : b.val ∈ lawClosure (laws S)) :
    K ∈ closure (classOf ⁻¹' S) := by
  obtain ⟨t,ht⟩ := has_param K
  have h := closure_congr (he.symm.trans ht.class_eq) hb
  refine mem_closure_iff.mpr fun U ho hu ↦ ?_
  obtain ⟨R,hr,hR⟩ := open_pullback ho ht hu
  obtain ⟨p,hp⟩ := fix_generators (generatorData t.L) R
  by_contra hempty
  apply hr
  refine (hp t.b.val).trans (mem_lawClosure.mp h p (mem_equations.mpr ?_))
  intro c hc
  let d : Locus H := ⟨c,laws_subset _ hc⟩
  obtain ⟨s,hs,hv⟩ := vary d (generatorData t.L)
  have hin : input s = combine (H := H) c (generatorData t.L) := by
    unfold input
    rw [hs,hv]
    rfl
  by_contra hn
  obtain ⟨J,hJ,hj⟩ := hR s (by rw [hin]; exact (hp c).trans_ne hn)
  refine hempty ⟨J,hj,?_⟩
  change classOf J ∈ S
  rw [hJ.class_eq,hs]
  exact (mem_laws _ d).mp hc

/-- Closure comparison with any representative of the algebra, for
arbitrary collections of classes, including those of infinite type. -/
theorem closure_comparison (S : Set (Classes H)) {K : Space H} {b : Locus H}
    (he : classOf K = ofLaw b) :
    K ∈ closure (classOf ⁻¹' S) ↔ b.val ∈ lawClosure (laws S) :=
  ⟨closure_to_laws he,closure_to_ideals he⟩

theorem mem_orbit_closure (K : Space H) (a : Classes H) :
    K ∈ closure (fiber a) ↔ classOf K ≤ a := by
  have h := closure_comparison {a} (K := K) (b := law K) rfl
  rw [laws_singleton] at h
  exact h.trans ((and_iff_right (law K).property).symm.trans (relative_closure_iff (law K) a))

/-- The orbit orders agree for all H, including off the finite list. -/
theorem ideal_order (K J : Space H) :
    K ∈ closure {I : Space H | I.J ∈ idealOrbit H J.J} ↔ classOf K ≤ classOf J := by
  rw [show {I : Space H | I.J ∈ idealOrbit H J.J} = fiber (classOf J) from
    Set.ext fun I ↦ (mem_fiber_iff I J).symm]
  exact mem_orbit_closure K _

end TerminalGeometry.Presentation

end

end PresentationClosure

section PresentationPrime

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Irreducibility under changes of generators

The open conditions on generators are imposed simultaneously, using
irreducibility of the law set and then that of affine generator space.
The converse uses the closed condition that a polynomial vanish on the
entire change-of-basis orbit of a law.
-/

open MvPolynomial
variable {H : HF}

theorem common_law {d : ℕ} {S : Set (Law d)} (h : (equations S).IsPrime)
    {p q : LawPoly d} {b c : Law d} (hb : b ∈ S) (hc : c ∈ S)
    (hp : eval (lawCoordinates b) p ≠ 0) (hq : eval (lawCoordinates c) q ≠ 0) :
    ∃ z ∈ S, eval (lawCoordinates z) p ≠ 0 ∧ eval (lawCoordinates z) q ≠ 0 := by
  by_contra he
  have hv : p*q ∈ equations S := by
    refine mem_equations.mpr fun z hz ↦ ?_
    rw [map_mul]
    by_contra hn
    exact he ⟨z,hz,mul_ne_zero_iff.mp hn⟩
  exact (h.mem_or_mem hv).elim (fun h ↦ hp (mem_equations.mp h b hb))
    (fun h ↦ hq (mem_equations.mp h c hc))

theorem common_point {ι : Type} {p q : MvPolynomial ι ℂ} {v w : ι → ℂ}
    (hp : eval v p ≠ 0) (hq : eval w q ≠ 0) :
    ∃ u, eval u p ≠ 0 ∧ eval u q ≠ 0 := by
  by_contra he
  have h : p*q = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul,map_zero]
    by_contra hn
    exact he ⟨u,mul_ne_zero_iff.mp hn⟩
  rcases mul_eq_zero.mp h with rfl|rfl
  · exact hp (map_zero _)
  exact hq (map_zero _)

theorem common_param {S : Set (Classes H)} (h : (equations (laws S)).IsPrime)
    {R T : InputPoly H} {s t : Param H} (hs : ofLaw s.b ∈ S) (ht : ofLaw t.b ∈ S)
    (hr : eval (input s) R ≠ 0) (ht' : eval (input t) T ≠ 0) :
    ∃ z : Param H, ofLaw z.b ∈ S ∧ eval (input z) R ≠ 0 ∧ eval (input z) T ≠ 0 := by
  obtain ⟨p,hp⟩ := fix_generators (generatorData s.L) R
  obtain ⟨q,hq⟩ := fix_generators (generatorData t.L) T
  obtain ⟨b,hb,hp',hq'⟩ := common_law h ((mem_laws _ s.b).mpr hs) ((mem_laws _ t.b).mpr ht)
    ((hp _).symm.trans_ne hr) ((hq _).symm.trans_ne ht')
  obtain ⟨u,hu⟩ := fix_law b R
  obtain ⟨v,hv⟩ := fix_law b T
  obtain ⟨w,hw,hw'⟩ := common_point ((hu (generatorData s.L)).symm.trans_ne ((hp b).trans_ne hp'))
    ((hv (generatorData t.L)).symm.trans_ne ((hq b).trans_ne hq'))
  let c : Locus H := ⟨b,laws_subset _ hb⟩
  obtain ⟨z,hz,hg⟩ := vary c w
  refine ⟨z,?_,?_⟩
  · rw [hz]
    exact (mem_laws _ c).mp hb
  unfold input
  rw [hz,hg]
  exact ⟨(hu w).trans_ne hw,(hv w).trans_ne hw'⟩

theorem prime_to_irreducible {S : Set (Classes H)} (h : (equations (laws S)).IsPrime) :
    IsIrreducible (classOf ⁻¹' S) := by
  have hs : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at h
    apply h.ne_top
    exact (Ideal.eq_top_iff_one _).mpr (mem_equations.mpr (by simp [laws]))
  refine ⟨hs.preimage (classOf_surjective H),?_⟩
  rintro U V ho hv ⟨I,hi,hu⟩ ⟨J,hj,hv'⟩
  obtain ⟨s,hs⟩ := has_param I
  obtain ⟨t,ht⟩ := has_param J
  obtain ⟨R,hr,hR⟩ := open_pullback ho hs hu
  obtain ⟨T,ht',hT⟩ := open_pullback hv ht hv'
  obtain ⟨z,hz,hr',ht''⟩ := common_param h
    (by rw [← hs.class_eq]; exact hi) (by rw [← ht.class_eq]; exact hj) hr ht'
  obtain ⟨K,hK,hk⟩ := hR z hr'
  obtain ⟨K',hK',hk'⟩ := hT z ht''
  obtain rfl := hK.unique hK'
  exact ⟨K,show classOf K ∈ S by rw [hK.class_eq]; exact hz,hk,hk'⟩

/-- The classes on whose entire orbit p vanishes. -/
def zeroClasses (p : LawPoly (radicalDim H)) : Set (Classes H) :=
  {a | p ∈ equations (orbit a)}

theorem mem_equations_laws (S : Set (Classes H)) (p : LawPoly (radicalDim H)) :
    p ∈ equations (laws S) ↔ S ⊆ zeroClasses p := by
  constructor
  · intro h a ha
    exact mem_equations.mpr fun z hz ↦ mem_equations.mp h z (Set.mem_iUnion₂.mpr ⟨a,ha,hz⟩)
  intro h
  refine mem_equations.mpr fun z hz ↦ ?_
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  exact mem_equations.mp (h ha) z ho

theorem zeroClasses_closed (p : LawPoly (radicalDim H)) :
    IsClosed (classOf ⁻¹' zeroClasses (H := H) p) := by
  apply isClosed_of_closure_subset
  intro K hk
  have h := (closure_comparison _ (K := K) (b := rep (classOf K))
    (ofLaw_rep _).symm).mp hk
  refine mem_equations.mpr fun b hb ↦ ?_
  let c : Locus H := ⟨b,orbit_subset _ hb⟩
  have he : ofLaw (rep (classOf K)) = ofLaw c :=
    (ofLaw_rep _).trans ((eq_ofLaw_iff _ c).mpr hb)
  exact mem_lawClosure.mp (closure_congr he h) p
    ((mem_equations_laws _ p).mpr Set.Subset.rfl)

def toLaws (U : Set (Space H)) := laws (classOf '' U)

/-- The union of the law orbits associated to an irreducible set of
presentations is irreducible, even for a set not closed under substitutions. -/
theorem irreducible_to_prime {U : Set (Space H)} (h : IsIrreducible U) :
    IrreducibleIn H (toLaws U) := by
  refine ⟨laws_subset _,equations_ne_top ?_,?_⟩
  · obtain ⟨K,hk⟩ := h.1
    exact ⟨(law K).val,(mem_laws _ (law K)).mpr ⟨K,hk,rfl⟩⟩
  intro p q hpq
  have hc : U ⊆ (classOf ⁻¹' zeroClasses p) ∪ (classOf ⁻¹' zeroClasses q) := by
    intro K hk
    have hv := (mem_equations_laws _ (p*q)).mp hpq (Set.mem_image_of_mem classOf hk)
    exact (orbit_prime (rep (classOf K)).val).mem_or_mem hv
  have hu := isPreirreducible_iff_isClosed_union_isClosed.mp h.2 _ _
    (zeroClasses_closed p) (zeroClasses_closed q) hc
  simpa only [toLaws,mem_equations_laws,Set.image_subset_iff] using hu

theorem irreducible_iff (S : Set (Classes H)) :
    IsIrreducible (classOf ⁻¹' S) ↔ (equations (laws S)).IsPrime := by
  refine ⟨fun h ↦ ?_,prime_to_irreducible⟩
  simpa only [toLaws,(classOf_surjective H).image_preimage] using
    (irreducible_to_prime h).2

theorem fiber_irreducible (a : Classes H) : IsIrreducible (fiber a) := by
  apply (irreducible_iff {a}).mpr
  rw [laws_singleton]
  exact orbit_prime _

theorem space_irreducible (H : HF) :
    IsIrreducible (Set.univ : Set (Space H)) ↔ (equations (X H)).IsPrime := by
  simpa only [Set.preimage_univ,laws_univ] using
    (irreducible_iff (Set.univ : Set (Classes H)))

end TerminalGeometry.Presentation

end

end PresentationPrime

section PresentationComponents

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Components in arbitrary modality

Taking all presentations and taking all laws are monotone operations.
They preserve irreducibility and their composites enlarge the original set.
On maximal irreducible subsets these operations are therefore inverse.
-/

open MvPolynomial
variable {H : HF}

def classesMeeting (H : HF) (T : Set (Law (radicalDim H))) : Set (Classes H) :=
  {a | ∃ b ∈ T, b ∈ orbit a}

def toIdeals (H : HF) (T : Set (Law (radicalDim H))) : Set (Space H) :=
  classOf ⁻¹' classesMeeting H T

variable {T T' : Set (Law (radicalDim H))} {U V : Set (Space H)}

theorem toIdeals_mono (h : T ⊆ T') : toIdeals H T ⊆ toIdeals H T' := by
  rintro K ⟨b,hb,ho⟩
  exact ⟨b,h hb,ho⟩

theorem toLaws_mono (h : U ⊆ V) : toLaws U ⊆ toLaws V := by
  intro b hb
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
  exact Set.mem_iUnion₂.mpr ⟨a,Set.image_mono h ha,ho⟩

theorem ideals_unit (U : Set (Space H)) : U ⊆ toIdeals H (toLaws U) := by
  intro K hk
  exact ⟨(law K).val,(mem_laws _ (law K)).mpr ⟨K,hk,rfl⟩,law_in_orbit (law K)⟩

theorem laws_unit (h : T ⊆ X H) : T ⊆ toLaws (toIdeals H T) := by
  intro z hz
  let b : Locus H := ⟨z,h hz⟩
  apply (mem_laws _ b).mpr
  rw [toIdeals,(classOf_surjective H).image_preimage]
  exact ⟨z,hz,law_in_orbit b⟩

private theorem moved {p : LawPoly (radicalDim H)}
    (hp : p ∉ equations (laws (classesMeeting H T))) :
    ∃ b ∈ T, ∃ g : Vec (radicalDim H) ≃ₗ[ℂ] Vec (radicalDim H),
      eval (lawCoordinates (transport g b)) p ≠ 0 := by
  rw [mem_equations_laws] at hp
  obtain ⟨a,⟨b,hb,ho⟩,hn⟩ := Set.not_subset.mp hp
  change p ∉ equations (orbit a) at hn
  rw [mem_equations] at hn
  push_neg at hn
  obtain ⟨z,hz,hp⟩ := hn
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm ho) hz
  have he : transport g b = z := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  exact ⟨b,hb,g,he.symm ▸ hp⟩

/-- Saturation under change of radical coordinates preserves irreducibility. -/
theorem saturation_prime (h : IrreducibleIn H T) :
    (equations (laws (classesMeeting H T))).IsPrime := by
  have hsub : T ⊆ laws (classesMeeting H T) := by
    intro z hz
    let b : Locus H := ⟨z,h.1 hz⟩
    exact (mem_laws _ b).mpr ⟨z,hz,law_in_orbit b⟩
  refine ⟨ne_top_of_le_ne_top h.2.ne_top (equations_anti hsub),?_⟩
  intro p q hpq
  by_contra hn
  obtain ⟨b,hb,g,hg⟩ := moved (not_or.mp hn).1
  obtain ⟨c,hc,f,hf⟩ := moved (not_or.mp hn).2
  obtain ⟨P,hP⟩ := PolyOn.eval (y := fun b ↦ lawCoordinates (transport g b)) (transport_poly g) p
  obtain ⟨Q,hQ⟩ := PolyOn.eval (y := fun b ↦ lawCoordinates (transport f b)) (transport_poly f) q
  obtain ⟨z,hz,hp,hq⟩ := common_law h.2 hb hc ((hP b).symm.trans_ne hg) ((hQ c).symm.trans_ne hf)
  let d : Locus H := ⟨z,h.1 hz⟩
  have ho : p*q ∈ equations (lawOrbit z) := by
    have hh : ofLaw d ∈ classesMeeting H T := ⟨z,hz,law_in_orbit d⟩
    rw [← lawOrbit_eq (rep_ofLaw_orbit d)]
    exact (mem_equations_laws _ _).mp hpq hh
  rcases (orbit_prime z).mem_or_mem ho with h|h
  · exact ((hP z).trans_ne hp) (mem_equations.mp h _ (transport_mem g z))
  exact ((hQ z).trans_ne hq) (mem_equations.mp h _ (transport_mem f z))

theorem irreducible_toIdeals (h : IrreducibleIn H T) : IsIrreducible (toIdeals H T) :=
  prime_to_irreducible (saturation_prime h)

theorem component_toIdeals (h : Maximal (IrreducibleIn H) T) :
    toIdeals H T ∈ irreducibleComponents (Space H) := by
  refine ⟨irreducible_toIdeals h.1,?_⟩
  intro U hu hi
  exact (ideals_unit U).trans (toIdeals_mono (h.2 (irreducible_to_prime hu)
    ((laws_unit h.1.1).trans (toLaws_mono hi))))

theorem component_toLaws (h : U ∈ irreducibleComponents (Space H)) :
    Maximal (IrreducibleIn H) (toLaws U) := by
  refine ⟨irreducible_to_prime h.1,?_⟩
  intro T ht hi
  exact (laws_unit ht.1).trans (toLaws_mono (h.2 (irreducible_toIdeals ht)
    ((ideals_unit U).trans (toIdeals_mono hi))))

/-- For every function, an irreducible component of the law locus
corresponds to the component consisting of its possible presentations. -/
def componentsEquiv (H : HF) :
    Components H ≃ ↥(irreducibleComponents (Space H)) where
  toFun T := ⟨toIdeals H T.val,component_toIdeals T.property⟩
  invFun U := ⟨toLaws U.val,component_toLaws U.property⟩
  left_inv T := Subtype.ext (T.property.eq_of_le
    (irreducible_to_prime (irreducible_toIdeals T.property.1)) (laws_unit T.property.1.1)).symm
  right_inv U := Subtype.ext (U.property.eq_of_le
    (irreducible_toIdeals (irreducible_to_prime U.property.1)) (ideals_unit U.val)).symm

theorem toIdeals_closure (a : Classes H) :
    toIdeals H (orbitClosure a) = closure (fiber a) := by
  ext K
  rw [mem_orbit_closure]
  constructor
  · rintro ⟨b,hb,ho⟩
    let c : Locus H := ⟨b,hb.1⟩
    rw [(eq_ofLaw_iff (classOf K) c).mpr ho]
    exact (relative_closure_iff c a).mp hb
  intro h
  exact ⟨(law K).val,(relative_closure_iff (law K) a).mpr h,law_in_orbit (law K)⟩

theorem toLaws_closure (a : Classes H) :
    toLaws (closure (fiber a)) = orbitClosure a := by
  refine Set.Subset.antisymm ?_ ?_
  · intro b hb
    obtain ⟨c,⟨K,hk,rfl⟩,ho⟩ := Set.mem_iUnion₂.mp hb
    let z : Locus H := ⟨b,orbit_subset _ ho⟩
    rw [relative_closure_iff z,← (eq_ofLaw_iff _ z).mpr ho]
    exact (mem_orbit_closure _ _).mp hk
  rw [← toIdeals_closure]
  exact laws_unit Set.inter_subset_left

end TerminalGeometry.Presentation

end

end PresentationComponents

section AffineCardinal

/-!
# Cardinality of constructible subsets

Projection onto one coordinate reduces the lower bound for an infinite constructible set
to the finite/cofinite alternative on an affine line. No continuum hypothesis is used.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry

variable {ι : Type}

/-- Composing a polynomial with a polynomial curve gives a univariate polynomial. -/
theorem eval_curve (f : ℂ → ι → ℂ)
    (hf : ∀ i, ∃ p : Polynomial ℂ, ∀ t, f t i = p.eval t) (p : MvPolynomial ι ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, MvPolynomial.eval (f t) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u + v, fun t ↦ by rw [map_add, hu, hv, Polynomial.eval_add]⟩
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hf i
    exact ⟨u * v, fun t ↦ by rw [map_mul, hu, MvPolynomial.eval_X, hv, Polynomial.eval_mul]⟩

/-- A constructible condition on a polynomial curve holds finitely or cofinitely often. -/
theorem curve_dichotomy [Fintype ι] {S : Set (ι → ℂ)} (h : ConstructibleSet S)
    (f : ℂ → ι → ℂ) (hf : ∀ i, ∃ p : Polynomial ℂ, ∀ t, f t i = p.eval t) :
    (f ⁻¹' S).Finite ∨ (f ⁻¹' S)ᶜ.Finite := by
  apply h.induction_on (P := fun A ↦ (f ⁻¹' A).Finite ∨ (f ⁻¹' A)ᶜ.Finite)
  · intro p
    obtain ⟨q, hq⟩ := eval_curve f hf p
    by_cases hz : q = 0
    · right
      simp [Set.preimage_setOf_eq, hq, hz]
    · left
      exact (Polynomial.finite_setOf_isRoot hz).subset fun t ht ↦ (hq t).symm.trans ht
  · simp
  · intro A B ha hb
    rw [Set.preimage_inter, Set.compl_inter]
    rcases ha with ha | ha
    · exact .inl (ha.subset Set.inter_subset_left)
    rcases hb with hb | hb
    · exact .inl (hb.subset Set.inter_subset_right)
    exact .inr (ha.union hb)
  · intro A B ha hb
    rw [Set.preimage_union, Set.compl_union]
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact .inl (ha.union hb)
      exact .inr (hb.subset Set.inter_subset_right)
    exact .inr (ha.subset Set.inter_subset_left)
  · intro A ha
    rwa [Set.preimage_compl, compl_compl, or_comm]

theorem affine_card_le [Fintype ι] : #(ι → ℂ) ≤ #ℂ := by
  rw [mk_arrow, lift_id, lift_id, mk_fintype ι]
  exact power_nat_le (aleph0_le_mk ℂ)

/-- One coordinate projection has infinite image, even for reducible sets. -/
theorem infinite_projection [Fintype ι] {S : Set (ι → ℂ)} (hi : S.Infinite) :
    ∃ i, ((fun x ↦ x i) '' S).Infinite := by
  by_contra! h
  let B (i : ι) := (fun x ↦ x i) '' S
  haveI (i : ι) : Finite (B i) := (show (B i).Finite from not_not.mp (h i)).to_subtype
  let g : S → ((i : ι) → B i) := fun x i ↦ ⟨x.val i, x.val, x.property, rfl⟩
  exact hi (Set.finite_coe_iff.mp (Finite.of_injective g fun x y hxy ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hxy i))))

theorem constructible_card [Fintype ι] {S : Set (ι → ℂ)}
    (hc : ConstructibleSet S) (hi : S.Infinite) : #S = #ℂ := by
  refine le_antisymm ((mk_set_le S).trans affine_card_le) ?_
  obtain ⟨i, h⟩ := infinite_projection hi
  let f : (ι → ℂ) → Unit → ℂ := fun x _ ↦ x i
  let g : ℂ → Unit → ℂ := fun t _ ↦ t
  have hfg : g ⁻¹' (f '' S) = (fun x ↦ x i) '' S := by
    ext t
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, congrFun he ()⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hd := curve_dichotomy (hc.image (f := f) (fun _ ↦ PolyOn.coord id i)) g
    (fun _ ↦ ⟨Polynomial.X, fun _ ↦ Polynomial.eval_X.symm⟩)
  rw [hfg] at hd
  have he := mk_compl_of_infinite _ ((hd.resolve_left h).lt_aleph0.trans_le (aleph0_le_mk ℂ))
  rw [compl_compl] at he
  exact he.ge.trans (mk_image_le)

end TerminalGeometry

end

end AffineCardinal

section FiniteFibres

/-!
# Transferring cardinality along maps with finite fibres

The source is typically a set of tables and the target a set of
unmarked classes. The target can live in a larger universe.
-/

open Cardinal
namespace TerminalGeometry

theorem infinite_of_finite_fibres {A B : Type*} {f : A → B} [Infinite A]
    (hf : ∀ b, (f ⁻¹' {b}).Finite) : Infinite B := by
  apply not_finite_iff_infinite.mp
  intro h
  apply Set.infinite_univ (α := A)
  exact (Set.finite_iUnion hf).subset fun x _ ↦ Set.mem_iUnion.mpr ⟨f x,rfl⟩

universe v

theorem many_of_finite_fibres {A : Type} {B : Type v} {f : A → B}
    (hf : ∀ b, (f ⁻¹' {b}).Finite) (ha : #ℂ ≤ #A) : lift.{v} #ℂ ≤ #B := by
  letI : Infinite A := aleph0_le_mk_iff.mp ((aleph0_le_mk ℂ).trans ha)
  letI := infinite_of_finite_fibres hf
  have hh := lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le (c := ℵ₀) f
    (fun a ↦ lift_le_aleph0.mpr (hf a).lt_aleph0.le)
  rw [lift_uzero,mk_mul_aleph0_eq] at hh
  exact (lift_le.mpr ha).trans hh

theorem continuum_of_finite_fibres {A : Type} {B : Type v} {f : A → B}
    (hf : ∀ b, (f ⁻¹' {b}).Finite) (ha : #ℂ ≤ #A) (hb : #B ≤ lift.{v} #ℂ) :
    Nonempty (B ≃ ℂ) :=
  lift_mk_eq'.mp (by rw [lift_uzero]; exact le_antisymm hb (many_of_finite_fibres hf ha))

end TerminalGeometry

end FiniteFibres

section Cardinality

/-!
# The infinite case of Theorem 1.1

The parameter space and the unmarked quotient live in different universes. The final
statement is an actual equinumerosity with the complex numbers.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry

variable {H : HF}

/-- A bound on all isomorphism classes at fixed Hilbert function, by their tables. -/
theorem classes_le_complex (H : HF) : #(Classes H) ≤ lift.{1} #ℂ := by
  let f (a : Classes H) := lawCoordinates (rep a).val
  have hi : Function.Injective f := fun _ _ he ↦ rep_injective H
    (Subtype.ext (lawCoordinates_injective he))
  have h := lift_mk_le_lift_mk_of_injective hi
  rw [lift_uzero] at h
  exact h.trans (lift_le.mpr affine_card_le)

/-- A family with finite inverse images of all orbits has finite inverse
images of unmarked isomorphism classes. -/
theorem family_finite_fibers {m : ℕ} {P : Set (Vec m)} {f : Vec m → Law (radicalDim H)}
    (h : LawFamily H P f) (a : Classes H) :
    ((fun x : P ↦ ofLaw (H := H) ⟨f x.val, h.2.1 _ x.property⟩) ⁻¹' {a}).Finite := by
  have hf := h.2.2.2 (rep a).val (rep a).property
  apply (hf.preimage (Set.injOn_of_injective (f := fun x : P ↦ x.val)
    Subtype.val_injective)).subset
  intro x hx
  exact ⟨x.property, (eq_ofLaw_iff a ⟨f x.val, h.2.1 _ x.property⟩).mp
    (Set.mem_singleton_iff.mp hx).symm⟩

theorem complex_le_classes_of_family (h : FamilyAtLeast H 1) :
    lift.{1} #ℂ ≤ #(Classes H) := by
  obtain ⟨m, P, f, hf, hd⟩ := h
  have hi : P.Infinite := fun hp ↦ Nat.not_succ_le_zero 0
    (natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite hp)))
  have hp := constructible_card hf.1.2.1.constructible hi
  exact many_of_finite_fibres (family_finite_fibers hf) hp.ge

/-- Infinitude already implies cardinality continuum, without a table lookup. -/
theorem infinite_classes_continuum (h : Infinite (Classes H)) :
    Nonempty (Classes H ≃ ℂ) := by
  have hf : FamilyAtLeast H 1 := by
    apply (familyThresholds H 1).mp
    by_contra hn
    exact (not_finite_iff_infinite.mpr h) ((classes_finite_iff H).mpr
      ((finitelyManyClasses_iff_not_one H).mpr hn))
  exact lift_mk_eq'.mp (by
    rw [lift_uzero]
    exact le_antisymm (classes_le_complex H) (complex_le_classes_of_family hf))

/-- The continuum alternative off the finite list. Admissibility is essential. -/
theorem off_list (ha : Admissible H) (h : ¬ FiniteShape H) :
    Nonempty (Classes H ≃ ℂ) :=
  infinite_classes_continuum (not_finite_iff_infinite.mp (mt (finite_classes_iff_shape ha).mp h))

theorem classification (ha : Admissible H) :
    (Finite (Classes H) ↔ FiniteShape H) ∧
    (Nonempty (Classes H ≃ ℂ) ↔ ¬ FiniteShape H) := by
  refine ⟨finite_classes_iff_shape ha, ?_, off_list ha⟩
  rintro ⟨e⟩ h
  haveI := (finite_classes_iff_shape ha).mpr h
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ))
    (Finite.of_surjective e e.surjective)

end TerminalGeometry

end

end Cardinality

section Correspondence

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

/-!
# Comparing the two geometric models on arbitrary unions of orbits

This combines the dimension theorem of HilbertModality with closure
and irreducibility. Dimensions of arbitrary subsets are those of their
Zariski closures. No constructibility or equidimensionality is assumed.
-/

variable {H : HF}

theorem counterpart (S : Set (Classes H)) :
    idealCounterpart H (laws S) = Space.J '' (classOf ⁻¹' S) := by
  ext J
  constructor
  · rintro ⟨b,hb,hp⟩
    let K : Space H := ⟨J,hp.2.1⟩
    let c : Locus H := ⟨b,hp.1⟩
    refine ⟨K,?_,rfl⟩
    change classOf K ∈ S
    rw [classOf_eq (K := K) (b := c) hp]
    exact (mem_laws _ c).mp hb
  rintro ⟨K,hk,rfl⟩
  exact ⟨(law K).val,(mem_laws _ (law K)).mpr hk,law_presents K⟩

theorem dimension (S : Set (Classes H)) :
    lawDim (laws S) + natDim (embDim H * radicalDim H) =
      idealDim H (Space.J '' (classOf ⁻¹' S)) + natDim (radicalDim H ^ 2) := by
  rw [← counterpart]
  apply transportShift H _ (laws_subset S)
  intro b hb z hz
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
  exact Set.mem_iUnion₂.mpr ⟨a,ha,lawOrbit_trans ho hz⟩

theorem closure_toLaws (S : Set (Classes H)) :
    toLaws (closure (classOf ⁻¹' S)) = X H ∩ lawClosure (laws S) := by
  apply Set.Subset.antisymm
  · intro b hb
    obtain ⟨a,⟨K,hk,rfl⟩,ho⟩ := Set.mem_iUnion₂.mp hb
    let c : Locus H := ⟨b,orbit_subset _ ho⟩
    exact ⟨c.property,closure_to_laws (S := S) (K := K) (b := c)
      ((eq_ofLaw_iff (classOf K) c).mpr ho) hk⟩
  intro b hb
  let c : Locus H := ⟨b,hb.1⟩
  obtain ⟨K,hk⟩ := classOf_surjective H (ofLaw c)
  exact (mem_laws _ c).mpr ⟨K,closure_to_ideals (K := K) (b := c) hk hb.2,hk⟩

theorem closure_toIdeals (S : Set (Classes H)) :
    toIdeals H (X H ∩ lawClosure (laws S)) = closure (classOf ⁻¹' S) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro K ⟨b,hb,ho⟩
    exact closure_to_ideals (K := K) (b := ⟨b,hb.1⟩)
      ((eq_ofLaw_iff (classOf K) ⟨b,hb.1⟩).mpr ho) hb.2
  rw [← closure_toLaws]
  exact ideals_unit _

/-- One incidence comparison, for all collections of unmarked algebras. -/
theorem correspondence (S : Set (Classes H)) :
    (lawDim (laws S) + natDim (embDim H * radicalDim H) =
      idealDim H (Space.J '' (classOf ⁻¹' S)) + natDim (radicalDim H ^ 2)) ∧
    toLaws (closure (classOf ⁻¹' S)) = X H ∩ lawClosure (laws S) ∧
    toIdeals H (X H ∩ lawClosure (laws S)) = closure (classOf ⁻¹' S) ∧
    (IsIrreducible (classOf ⁻¹' S) ↔ (equations (laws S)).IsPrime) :=
  ⟨dimension S,closure_toLaws S,closure_toIdeals S,irreducible_iff S⟩

/-- At positive modality there are
continuum many unmarked algebras. This includes the empty-locus convention. -/
theorem continuum_iff_modality (H : HF) :
    Nonempty (Classes H ≃ ℂ) ↔ ModalityAtLeast H 1 := by
  have hf : Finite (Classes H) ↔ ¬ ModalityAtLeast H 1 :=
    (classes_finite_iff H).trans (finitelyManyClasses_iff_not_one H)
  rw [← not_iff_not]
  rw [← hf]
  constructor
  · intro hn
    by_contra h
    exact hn (infinite_classes_continuum (not_finite_iff_infinite.mp h))
  rintro h ⟨e⟩
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ))
    (Finite.of_surjective e e.surjective)

end TerminalGeometry.Presentation

end

end Correspondence

section Specialization

/-!
# Tools for proving and ruling out specializations

A polynomial curve certifies a specialization. Ranks of polynomial families
of vectors can only drop. In particular the dimension of the annihilator can
only increase and the dimensions of the powers can only decrease.
-/

noncomputable section
open HilbertModality MvPolynomial Module Filter
namespace TerminalGeometry

variable {d : ℕ} {b c : Law d}

def PolynomialCurve (f : ℂ → Law d) : Prop :=
  ∀ i, ∃ p : Polynomial ℂ, ∀ t, lawCoordinates (f t) i = p.eval t

theorem closure_of_curve {S : Set (Law d)} {f : ℂ → Law d}
    (hp : PolynomialCurve f) (hs : ∀ᶠ t in cofinite, f t ∈ S) (a : ℂ) :
    f a ∈ lawClosure S := by
  apply mem_lawClosure.mpr
  intro p h
  obtain ⟨q, hq⟩ := eval_curve (fun t ↦ lawCoordinates (f t)) hp p
  have he : q = 0 := by
    by_contra hn
    have hh : ∀ᶠ t in cofinite, ¬q.IsRoot t := by
      rw [eventually_cofinite]
      simpa using Polynomial.finite_setOf_isRoot hn
    obtain ⟨t, ht, hne⟩ := (hs.and hh).exists
    exact hne ((hq t).symm.trans (mem_equations.mp h _ ht))
  exact (hq a).trans (by rw [he, Polynomial.eval_zero])

theorem degenerates_of_curve {f : ℂ → Law d}
    (hp : PolynomialCurve f) (hs : ∀ t, t ≠ 0 → f t ∈ lawOrbit b) (h : f 0 = c) :
    Degenerates b c := by
  subst c
  apply closure_of_curve hp _ 0
  rw [eventually_cofinite]
  exact (Set.finite_singleton (0 : ℂ)).subset fun t ht ↦
    Set.mem_singleton_iff.mpr (by_contra fun h ↦ ht (hs t h))

theorem Degenerates.preserve {S : Set (LawIndex d → ℂ)} (h : Degenerates b c)
    (hs : AlgebraicSet S) (hb : ∀ a ∈ lawOrbit b, lawCoordinates a ∈ S) :
    lawCoordinates c ∈ S := by
  apply (show zeroLocus (vanishingIdeal S) ⊆ S from hs.ge)
  refine mem_zeroLocus_iff.mpr fun p hp ↦ mem_lawClosure.mp h p ?_
  exact mem_equations.mpr fun a ha ↦ mem_vanishingIdeal_iff.mp hp _ (hb a ha)

theorem Degenerates.rank_bound {α : Type} {e : ℕ} (h : Degenerates b c)
    (u : Law d → α → Vec e) (hu : ∀ a i, PolyOn lawCoordinates (fun z ↦ u z a i))
    (r : ℕ) (hr : ∀ a ∈ lawOrbit b, finrank ℂ (Submodule.span ℂ (Set.range (u a))) ≤ r) :
    finrank ℂ (Submodule.span ℂ (Set.range (u c))) ≤ r := by
  let v := fun z : LawIndex d → ℂ ↦ u (lawOfCoordinates z)
  have hv (a i) : PolyOn id (fun z ↦ v z a i) := by
    obtain ⟨p, hp⟩ := hu a i
    refine ⟨p, fun z ↦ ?_⟩
    simpa only [lawCoordinates_lawOfCoordinates] using hp (lawOfCoordinates z)
  have ht := LawSpace.algebraic_rank_lt (u := v) hv (r + 1)
  have he (a : Law d) : v (lawCoordinates a) = u a := congrArg u
    (lawOfCoordinates_lawCoordinates a)
  have hh := h.preserve ht (fun a ha ↦ by
    rw [Set.mem_setOf_eq, he]
    exact Nat.lt_succ_of_le (hr a ha))
  rw [Set.mem_setOf_eq, he] at hh
  exact Nat.le_of_lt_succ hh

/-- The left annihilator of a radical multiplication is its kernel as a linear map. -/
def annDim (b : Law d) := finrank ℂ (LinearMap.ker b)

theorem annDim_orbit (h : c ∈ lawOrbit b) : annDim c = annDim b := by
  obtain ⟨g, hg⟩ := h
  have hker : LinearMap.ker c = (LinearMap.ker b).map g.toLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    constructor
    · intro h
      refine ⟨x, LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ g.injective ?_), rfl⟩
      rw [hg, LinearMap.mem_ker.mp h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rintro ⟨y, hy, he⟩
      change g y = g x at he
      obtain rfl := g.injective he
      apply LinearMap.mem_ker.mpr
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨z, rfl⟩ := g.surjective z
      rw [← hg, LinearMap.mem_ker.mp hy, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  rw [annDim, annDim, hker]
  exact g.finrank_map_eq _

/-- A linear functional of a law is polynomial in its structure constants. -/
theorem law_linear (l : Law d →ₗ[ℂ] ℂ) : PolyOn lawCoordinates l := by
  classical
  let φ : Law d →ₗ[ℂ] (LawIndex d → ℂ) :=
    ⟨⟨lawCoordinates, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let e := LinearEquiv.ofBijective φ
    ⟨lawCoordinates_injective, fun z ↦ ⟨lawOfCoordinates z, lawCoordinates_lawOfCoordinates z⟩⟩
  let B := Pi.basisFun ℂ (LawIndex d)
  have h := PolyOn.sum (x := lawCoordinates (d := d))
    (f := fun b i ↦ lawCoordinates b i * l (e.symm (B i))) (fun i ↦
      (PolyOn.coord _ i).mul (PolyOn.const _ _))
  apply h.congr
  intro b
  have he := congrArg (fun v ↦ l (e.symm v)) (B.sum_repr (e b))
  simpa only [map_sum, map_smul, smul_eq_mul, LinearEquiv.symm_apply_apply,
    B, Pi.basisFun_repr] using he

theorem Degenerates.annDim_le (h : Degenerates b c) : annDim b ≤ annDim c := by
  let e := (finBasis ℂ (Vec d →ₗ[ℂ] Vec d)).equivFun
  let u := fun b : Law d ↦ fun v ↦ e (b v)
  have hu (v i) : PolyOn lawCoordinates (fun z ↦ u z v i) := by
    exact law_linear
      ⟨⟨fun z ↦ e (z v) i, fun a b ↦ by simp⟩, fun a b ↦ by simp⟩
  have he (a : Law d) :
      finrank ℂ (Submodule.span ℂ (Set.range (u a))) = finrank ℂ (LinearMap.range a) := by
    change finrank ℂ (Submodule.span ℂ (Set.range (e.toLinearMap.comp a))) = _
    rw [← LinearMap.range_coe, Submodule.span_eq, LinearMap.range_comp]
    exact e.finrank_map_eq _
  have hr := h.rank_bound u hu (finrank ℂ (LinearMap.range b)) fun a ha ↦ by
    rw [he]
    have h1 := a.finrank_range_add_finrank_ker
    have h2 := b.finrank_range_add_finrank_ker
    have h3 := annDim_orbit ha
    unfold annDim at h3
    omega
  rw [he] at hr
  unfold annDim
  have h1 := b.finrank_range_add_finrank_ker
  have h2 := c.finrank_range_add_finrank_ker
  omega

theorem Degenerates.power_le (h : Degenerates b c) (t : ℕ) :
    finrank ℂ (powerFromOne c t) ≤ finrank ℂ (powerFromOne b t) := by
  rw [LawSpace.power_eq_span]
  apply h.rank_bound (fun a ↦ LawSpace.product a t)
    (LawSpace.poly_product (β := id) (PolyOn.coord _) t)
  intro a ha
  rw [← LawSpace.power_eq_span]
  obtain ⟨g, hg⟩ := ha
  have he (t) : powerFromOne a t = (powerFromOne b t).map g.toLinearMap := by
    induction t with
    | zero =>
      rw [powerFromOne, powerFromOne, Submodule.map_top]
      exact (LinearMap.range_eq_top.mpr (show Function.Surjective g.toLinearMap from
        g.surjective)).symm
    | succ t ih =>
      rw [powerFromOne, powerFromOne, ih, Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨u, _, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨u, rfl⟩ := g.surjective u
        exact ⟨_, ⟨u, y, hy, rfl⟩, hg u y⟩
      · rintro ⟨_, ⟨u, y, hy, rfl⟩, rfl⟩
        exact ⟨_, _, ⟨y, hy, rfl⟩, hg u y⟩
  rw [he]
  exact (g.finrank_map_eq _).le

/-- No intermediate law between two laws with the same Hilbert function can
have a different Hilbert function. The intermediate multiplication is arbitrary. -/
theorem intermediate_in_locus {H : HF} {a b c : Law (radicalDim H)}
    (ha : a ∈ X H) (hc : c ∈ X H) (hab : Degenerates a b) (hbc : Degenerates b c) :
    b ∈ X H := by
  have hr (t) (ht : t ≤ lastDegree H) :
      finrank ℂ (powerFromOne b t) = (H.drop (t+1)).sum :=
    le_antisymm ((hab.power_le t).trans_eq (ha.2.2.2.2 t ht))
      ((hc.2.2.2.2 t ht).ge.trans (hbc.power_le t))
  refine ⟨ha.1, ?_, ?_, ?_, hr⟩
  · have h := hab.preserve (LawSpace.algebraic_comm _) fun z hz ↦ by
      rw [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates]
      exact (lawOrbit_subset_X ha hz).2.1
    rwa [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates] at h
  · have h := hab.preserve (LawSpace.algebraic_assoc _) fun z hz ↦ by
      rw [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates]
      exact (lawOrbit_subset_X ha hz).2.2.1
    rwa [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates] at h
  · rw [← Submodule.finrank_eq_zero, hr _ le_rfl, ← ha.2.2.2.2 _ le_rfl, ha.2.2.2.1]
    simp

end TerminalGeometry

end

end Specialization

section OrderCounts

/-! Counting the directed Hasse edges with the general vertex first. -/

noncomputable section
namespace TerminalGeometry

abbrev Edges (P : Type*) [PartialOrder P] := {x : P × P // x.2 ⋖ x.1}

def coverCount (P : Type*) [PartialOrder P] := Nat.card (Edges P)

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def edgeEquiv (e : P ≃o Q) : Edges P ≃ Edges Q :=
  Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) fun _ ↦ (apply_covBy_apply_iff e).symm

theorem coverCount_congr (e : P ≃o Q) : coverCount P = coverCount Q :=
  Nat.card_congr (edgeEquiv e)

theorem chain_cov {n : ℕ} (p r : Fin n) : p ⋖ r ↔ p.val + 1 = r.val := by
  constructor
  · intro h
    have hp := h.lt
    by_contra hne
    let a : Fin n := ⟨p.val + 1, by omega⟩
    exact h.2 (show p < a from Nat.lt_succ_self _) (show a < r from by
      change p.val + 1 < r.val
      omega)
  intro h
  exact ⟨by omega, fun k hk hk' ↦ by omega⟩

def chainEdges (n : ℕ) : Edges (Fin n) ≃ Fin (n-1) where
  toFun e := ⟨e.val.2, by have := (chain_cov _ _).mp e.property; omega⟩
  invFun i := ⟨(⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩), (chain_cov _ _).mpr rfl⟩
  left_inv e := Subtype.ext (Prod.ext (Fin.ext ((chain_cov _ _).mp e.property)) rfl)
  right_inv _ := rfl

@[simp] theorem chain_coverCount (n : ℕ) : coverCount (Fin n) = n-1 :=
  (Nat.card_congr (chainEdges n)).trans (Nat.card_fin _)

theorem chain_counts {n : ℕ} (e : Fin n ≃o P) :
    Nat.card P = n ∧ coverCount P = n-1 :=
  ⟨(Nat.card_congr e.symm.toEquiv).trans (Nat.card_fin n),
    (coverCount_congr e.symm).trans (chain_coverCount n)⟩

/-- All arrows in this development point towards the smaller element. -/
def Arrow (a b : P) := b ⋖ a

/-- The edge list recovers the full order for any finite poset. -/
theorem reach_iff [Finite P] (a b : P) :
    Relation.ReflTransGen Arrow a b ↔ b ≤ a := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact (show _ ⋖ _ from h).le.trans ih
  refine (wellFounded_lt (α := P)).induction (C := fun a ↦ b ≤ a →
    Relation.ReflTransGen Arrow a b) a ?_
  · intro a ih
    intro h
    rcases h.eq_or_lt with h | h
    · subst a
      exact .refl
    obtain ⟨c, hc, hmax⟩ := Finite.exists_le_maximal (p := fun x ↦ x < a) h
    have hca : c ⋖ a := ⟨hmax.1, fun k hk hk' ↦ hk.not_ge (hmax.2 hk' hk.le)⟩
    exact .head hca (ih c hmax.1 hc)

def maximaEquiv (e : P ≃o Q) : {x : P // IsMax x} ≃ {y : Q // IsMax y} :=
  Equiv.subtypeEquiv e.toEquiv fun _ ↦ e.isMax_apply.symm

def minimaEquiv (e : P ≃o Q) : {x : P // IsMin x} ≃ {y : Q // IsMin y} :=
  Equiv.subtypeEquiv e.toEquiv fun _ ↦ e.isMin_apply.symm

theorem one_min_of_bottom (x : P) (hx : ∀ y, x ≤ y) :
    Nat.card {a : P // IsMin a} = 1 := by
  have he (a : {a : P // IsMin a}) : x = a.val := a.property.eq_of_le (hx a.val)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Subtype.ext ((he a).symm.trans (he b))⟩, ⟨⟨x, fun {_} _ ↦ hx _⟩⟩⟩

theorem one_max_of_top (x : P) (hx : ∀ y, y ≤ x) :
    Nat.card {a : P // IsMax a} = 1 := by
  have he (a : {a : P // IsMax a}) : a.val = x := le_antisymm (hx _) (a.property (hx _))
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Subtype.ext ((he a).trans (he b).symm)⟩, ⟨⟨x, fun {_} _ ↦ hx _⟩⟩⟩

end TerminalGeometry

end

end OrderCounts

section Immediate

/-!
# Covers in the ambient space of products

The intermediate tensor in `Immediate` has no Hilbert function,
associativity or commutativity hypothesis.
-/

open HilbertModality
namespace TerminalGeometry

variable {d : ℕ} {H : HF}

def Immediate (a b : Law d) : Prop :=
  Degenerates a b ∧ b ∉ lawOrbit a ∧
    ∀ c : Law d, Degenerates a c → Degenerates c b → c ∈ lawOrbit b ∨ c ∈ lawOrbit a

theorem ofLaw_arrow_iff (a b : Locus H) :
    Arrow (ofLaw a) (ofLaw b) ↔ Immediate a.val b.val := by
  rw [Arrow,covBy_iff_lt_and_eq_or_eq,lt_iff_le_and_ne,ne_comm,
    ofLaw_le_iff,Ne,ofLaw_eq_iff,and_assoc,Immediate]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    intro c hac hcb
    let w : Locus H := ⟨c,intermediate_in_locus a.property b.property hac hcb⟩
    exact (h (ofLaw w) ((ofLaw_le_iff w b).mpr hcb) ((ofLaw_le_iff a w).mpr hac)).imp
      (fun e ↦ (ofLaw_eq_iff b w).mp e.symm) (fun e ↦ (ofLaw_eq_iff a w).mp e.symm)
  intro h
  intro x
  obtain ⟨w,rfl⟩ := ofLaw_surjective H x
  intro hb ha
  exact (h _ ((ofLaw_le_iff a w).mp ha) ((ofLaw_le_iff w b).mp hb)).imp
    (fun e ↦ ((ofLaw_eq_iff b w).mpr e).symm) (fun e ↦ ((ofLaw_eq_iff a w).mpr e).symm)

theorem arrow_iff_immediate (a b : Classes H) :
    Arrow a b ↔ Immediate (rep a).val (rep b).val := by
  simpa only [ofLaw_rep] using ofLaw_arrow_iff (rep a) (rep b)

end TerminalGeometry

end Immediate

section OrbitBoundary

/-!
# Orbits are open in their closures

All bilinear laws are allowed. A constructible subset with prime
vanishing ideal contains a principal open subset of its closure.
Transporting this patch separates each orbit point from the boundary.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry

section
variable {ι : Type} {S T : Set (ι → ℂ)}

private theorem separate (ht : AlgebraicSet T) (h : ¬ S ⊆ T) :
    ∃ p ∈ vanishingIdeal T, p ∉ vanishingIdeal S := by
  by_contra! hn
  rw [show T = _ from ht] at h
  exact h ((zeroLocus_vanishingIdeal_le _).trans (zeroLocus_anti_mono hn))

theorem principal_open_of_constructible (hc : ConstructibleSet S)
    (hp : (vanishingIdeal S).IsPrime) :
    ∃ p ∉ vanishingIdeal S,
      ∀ x ∈ zeroLocus (vanishingIdeal S), eval x p ≠ 0 → x ∈ S := by
  obtain ⟨k,C,D,h,hmem⟩ := hc
  have he : ∃ i, S ⊆ C i ∧ ¬ S ⊆ D i := by
    by_contra! hh
    have hs (i : Fin k) : ∃ p ∉ vanishingIdeal S,
        ∀ x ∈ S, x ∈ C i → x ∉ D i → eval x p = 0 := by
      by_cases hi : S ⊆ C i
      · exact ⟨1,(Ideal.ne_top_iff_one _).mp hp.ne_top,fun _ hx _ hn ↦ (hn (hh i hi hx)).elim⟩
      obtain ⟨p,hp,hq⟩ := separate (h i).1 hi
      exact ⟨p,hq,fun x _ hx _ ↦ mem_vanishingIdeal_iff.mp hp x hx⟩
    choose p hn hz using hs
    have ha : (∏ i, p i) ∈ vanishingIdeal S := by
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      obtain ⟨i,hi,hu⟩ := (hmem x).mp hx
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i x hx hi hu)
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp ha
    exact hn i hi
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨p,hp,hn⟩ := separate (h i).2 hn
  refine ⟨p,hn,fun x hx hx' ↦ (hmem x).mpr ⟨i,?_,fun hh ↦ hx'
    (mem_vanishingIdeal_iff.mp hp x hh)⟩⟩
  rw [show C i = _ from (h i).1]
  exact zeroLocus_anti_mono (vanishingIdeal_anti_mono hi) hx

end

variable {d : ℕ} {a b : Law d}

theorem orbit_constructible (a : Law d) : ConstructibleSet (lawCoordinates '' lawOrbit a) := by
  obtain ⟨ι,_,D,f,hd,hf⟩ := orbit_polynomial a
  rw [hf]
  exact hd.constructible.image fun i ↦ ⟨f i,fun _ ↦ rfl⟩

/-- The boundary is absolute in the ambient affine space of bilinear laws. -/
def orbitBoundary (a : Law d) : Set (Law d) := lawClosure (lawOrbit a) \ lawOrbit a

theorem boundary_invariant (hb : b ∈ orbitBoundary a) :
    lawOrbit b ⊆ orbitBoundary a :=
  fun _ h ↦ ⟨orbit_closure_invariant hb.1 h,fun hh ↦ hb.2 (lawOrbit_trans hh (lawOrbit_symm h))⟩

theorem orbit_patch (hb : b ∈ lawOrbit a) :
    ∃ p ∈ equations (orbitBoundary a), eval (lawCoordinates b) p ≠ 0 := by
  obtain ⟨p,hp,h⟩ := principal_open_of_constructible (orbit_constructible a) (orbit_prime a)
  change p ∉ equations (lawOrbit a) at hp
  rw [mem_equations] at hp
  push_neg at hp
  obtain ⟨c,hc,hp⟩ := hp
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hb) hc
  have he : transport g b = c := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  obtain ⟨q,hq⟩ := PolyOn.eval (y := fun z ↦ lawCoordinates (transport g z)) (transport_poly g) p
  refine ⟨q,mem_equations.mpr ?_,by simpa only [← hq,he] using hp⟩
  intro z hz
  have hu := boundary_invariant hz (transport_mem g z)
  rw [← hq]
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := h _ hu.1 hn
  exact hu.2 (lawCoordinates_injective hy' ▸ hy)

theorem boundary_closed (a : Law d) : lawClosure (orbitBoundary a) = orbitBoundary a := by
  refine Set.Subset.antisymm ?_ (subset_lawClosure _)
  intro b hb
  have hsub : orbitBoundary a ⊆ lawClosure (lawOrbit a) := Set.diff_subset
  have he := subset_lawClosure_iff.mp hsub
  refine ⟨mem_lawClosure.mpr fun p hp ↦ mem_lawClosure.mp hb p (he hp),?_⟩
  intro h
  obtain ⟨p,hp,hn⟩ := orbit_patch h
  exact hn (mem_lawClosure.mp hb p hp)

end TerminalGeometry

end

end OrbitBoundary

section BoundaryDimension

/-! A proper closed part of an irreducible set has smaller dimension. -/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {d : ℕ} {S T : Set (Law d)}

theorem lawDim_closure (S : Set (Law d)) : lawDim (lawClosure S) = lawDim S :=
  congrArg (fun I : Ideal (LawPoly d) ↦ ringKrullDim (LawPoly d ⧸ I))
    (equations_closure S)

theorem lawDim_lt_of_prime (hp : (equations T).IsPrime) (h : S ⊆ lawClosure T)
    (hn : ¬ T ⊆ lawClosure S) : lawDim S < lawDim T := by
  obtain ⟨t,ht,_⟩ := Set.not_subset.mp hn
  rcases S.eq_empty_or_nonempty with rfl|hs
  · obtain ⟨j,hj⟩ := lawDim_eq_nat (show T.Nonempty from ⟨t,ht⟩)
    rw [hj,lawDim,Set.image_empty,affineDim_empty]
    exact WithBot.bot_lt_coe _
  by_contra! he
  obtain ⟨j,hj⟩ := lawDim_eq_nat hs
  have hm : ¬natDim (j+1) ≤ lawDim (lawClosure T) := by
    rw [lawDim_closure]
    intro hu
    have := natDim_le_natDim.mp ((hu.trans he).trans_eq hj)
    omega
  obtain ⟨p,hp',hq⟩ := common_minimalPrime_of_full_dimension
    (Set.image_mono (f := lawCoordinates) h) hj hm
  change p ∈ (equations (lawClosure T)).minimalPrimes at hq
  rw [equations_closure] at hq
  apply hn
  exact subset_lawClosure_iff.mpr (hp'.1.2.trans (hq.2 ⟨hp,le_rfl⟩ hq.1.2))

/-- The dimension bound holds for the entire boundary, even for an
infinite union of proper degenerations. -/
theorem boundary_dim_lt (a : Law d) :
    lawDim (orbitBoundary a) < lawDim (lawOrbit a) := by
  refine lawDim_lt_of_prime (orbit_prime _) Set.diff_subset ?_
  rw [boundary_closed]
  exact fun h ↦ (h (lawOrbit_refl a)).2 (lawOrbit_refl a)

end TerminalGeometry

end

end BoundaryDimension

section OrbitDimension

/-!
# Dimension decreases under every proper specialization

No Hilbert function, commutativity or nilpotence hypothesis is needed
for the assertion about laws. In a fixed Hilbert function the drop
is the same in the presentation space.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {d : ℕ} {H : HF} {a b : Law d}

theorem Degenerates.dim_le (h : Degenerates a b) : lawDim (lawOrbit b) ≤ lawDim (lawOrbit a) :=
  (lawDim_mono (orbit_closure_invariant h)).trans_eq (lawDim_closure _)

theorem Degenerates.dim_lt (h : Degenerates a b) (hne : b ∉ lawOrbit a) :
    lawDim (lawOrbit b) < lawDim (lawOrbit a) :=
  lt_of_le_of_lt (lawDim_mono (boundary_invariant (a := a) (b := b) ⟨h,hne⟩))
    (boundary_dim_lt a)

theorem Degenerates.dim_iff (h : Degenerates a b) :
    lawDim (lawOrbit b) = lawDim (lawOrbit a) ↔ b ∈ lawOrbit a := by
  refine ⟨fun he ↦ by_contra fun hn ↦ (h.dim_lt hn).ne he,?_⟩
  exact fun hb ↦ congrArg lawDim (lawOrbit_eq hb)

theorem orbitDim_strictMono (H : HF) : StrictMono (fun a : Classes H ↦ lawDim (orbit a)) := by
  intro x y hxy
  apply ((le_iff _ _).mp hxy.le).dim_lt
  intro he
  exact hxy.ne' (((eq_ofLaw_iff y (rep x)).mpr he).trans (ofLaw_rep x))


/-- A nonempty orbit has a finite, nonnegative dimension. -/
def orbitDimension (x : Classes H) : ℕ :=
  (lawDim_eq_nat (show (orbit x).Nonempty from ⟨_,lawOrbit_refl _⟩)).choose

theorem orbitDimension_spec (x : Classes H) : lawDim (orbit x) = natDim (orbitDimension x) :=
  (lawDim_eq_nat (show (orbit x).Nonempty from ⟨_,lawOrbit_refl _⟩)).choose_spec

theorem dimension_strictMono (H : HF) : StrictMono (orbitDimension (H := H)) := by
  intro x y h
  have hh := (orbitDim_strictMono H h).not_ge
  simpa only [orbitDimension_spec,natDim_le_natDim,not_le] using hh

namespace Presentation

private theorem idealDim_nonempty (x : Classes H) :
    ∃ n, idealDim H (Space.J '' fiber x) = natDim n := by
  apply idealDim_eq_nat ((fiber_nonempty x).image _)
  rintro J ⟨K,_,rfl⟩
  exact K.mem

def fiberDimension (x : Classes H) : ℕ := (idealDim_nonempty x).choose

theorem fiberDimension_spec (x : Classes H) :
    idealDim H (Space.J '' fiber x) = natDim (fiberDimension x) :=
  (idealDim_nonempty x).choose_spec

theorem shift (x : Classes H) :
    orbitDimension x + embDim H * radicalDim H = fiberDimension x + (radicalDim H)^2 := by
  have he := dimension ({x} : Set (Classes H))
  rw [laws_singleton,orbitDimension_spec,← natDim_add] at he
  change _ = idealDim H (Space.J '' fiber x) + _ at he
  rw [fiberDimension_spec,← natDim_add] at he
  exact natDim_injective he

theorem drop_eq (x y : Classes H) :
    orbitDimension x - orbitDimension y = fiberDimension x - fiberDimension y := by
  have := shift x
  have := shift y
  omega

theorem fiberDimension_strictMono (H : HF) : StrictMono (fiberDimension (H := H)) := by
  intro x y h
  have := dimension_strictMono H h
  have := drop_eq y x
  omega

end Presentation

/-- A one-dimensional drop is sufficient for a cover once the
specialization itself is known. -/
theorem arrow_of_drop {x y : Classes H} (h : y ≤ x)
    (he : orbitDimension x = orbitDimension y + 1) : Arrow x y := by
  refine ⟨lt_of_le_of_ne h (fun e ↦ by rw [e] at he; omega),?_⟩
  intro z hyz hzx
  have := dimension_strictMono H hyz
  have := dimension_strictMono H hzx
  omega

end TerminalGeometry

end

end OrbitDimension

section DerivationDimension

/-!
# The orbit dimension formula

This works for all complex bilinear laws. On a Hilbert locus the same
Leibniz equations also compute dimensions on the presentation side.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

variable {d : ℕ} {H : HF}

namespace OrbitParam
open Tangent

theorem image_orbit (b : Law d) :
    lawCoordinates '' lawOrbit b =
      value (coefficients b) '' {x | MvPolynomial.eval x (multiplier d) ≠ 0} := by
  have he : lawCoordinates ∘ product b = value (coefficients b) :=
    funext fun x ↦ funext (coefficients_spec b x)
  rw [← he,Set.image_comp]
  apply congrArg (Set.image lawCoordinates)
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,h⟩ := onto b c hc
    exact ⟨x,by change MvPolynomial.eval x _ ≠ 0; rwa [← multiplier_spec],h⟩
  rintro ⟨x,hx,rfl⟩
  exact mem b x (by rw [multiplier_spec]; exact hx)

theorem multiplier_ne (d : ℕ) : multiplier d ≠ 0 := by
  obtain ⟨x,hx,_⟩ := onto (0 : Law d) _ (lawOrbit_refl _)
  exact fun h ↦ hx (by rw [multiplier_spec,h,map_zero])

end OrbitParam

open OrbitParam in
theorem orbit_rank (b : Law d) :
    lawDim (lawOrbit b) = natDim (finrank ℂ (LinearMap.range (leibniz b))) := by
  obtain ⟨x,hx,he⟩ := Tangent.image_rank (coefficients b) (multiplier d) (multiplier_ne d)
  rw [← multiplier_spec] at hx
  rw [lawDim,image_orbit,he,rate_rank b hx]

def derivationDim (b : Law d) : ℕ := finrank ℂ (lawDerivations b)

theorem tangent_dimensions (b : Law d) :
    finrank ℂ (LinearMap.range (leibniz b)) + derivationDim b = d^2 := by
  have he := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := OrbitParam.Endom d)
    (V₂ := Law d) (leibniz b)
  rw [finrank_linearMap,finrank_pi,Fintype.card_fin] at he
  exact he.trans (sq _).symm

theorem orbit_derivations (b : Law d) :
    lawDim (lawOrbit b) = natDim (d^2 - derivationDim b) := by
  rw [orbit_rank,← tangent_dimensions b,Nat.add_sub_cancel]

theorem law_rank_at (a : Classes H) (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    orbitDimension a = finrank ℂ (LinearMap.range (leibniz b)) := by
  apply natDim_injective
  rw [← orbitDimension_spec,← orbit_rank]
  exact congrArg lawDim (lawOrbit_eq h).symm

theorem class_dimensions (a : Classes H) (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    orbitDimension a + derivationDim b = (radicalDim H)^2 ∧
    Presentation.fiberDimension a + derivationDim b = embDim H * radicalDim H := by
  have hd := (congrArg (· + derivationDim b) (law_rank_at a b h)).trans (tangent_dimensions b)
  have := Presentation.shift a
  exact ⟨hd,by omega⟩

theorem law_dimensions (b : Locus H) :
    orbitDimension (ofLaw b) + derivationDim b.val = (radicalDim H)^2 ∧
    Presentation.fiberDimension (ofLaw b) + derivationDim b.val = embDim H * radicalDim H :=
  class_dimensions _ _ ((eq_ofLaw_iff (ofLaw b) b).mp rfl)

def derivations (a : Classes H) : ℕ := derivationDim (rep a).val

theorem derivations_eq (a : Classes H) (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    derivations a = derivationDim b :=
  Nat.add_left_cancel ((class_dimensions a _ (lawOrbit_refl _)).1.trans (class_dimensions a b h).1.symm)

theorem derivation_drop (a b : Classes H) :
    orbitDimension a - orbitDimension b = derivations b - derivations a := by
  have := (class_dimensions a _ (lawOrbit_refl _)).1
  have := (class_dimensions b _ (lawOrbit_refl _)).1
  unfold derivations
  omega

theorem derivations_strictAnti (H : HF) : StrictAnti (derivations (H := H)) := by
  intro a b h
  have := dimension_strictMono H h
  have := derivation_drop b a
  omega

end TerminalGeometry

end

end DerivationDimension

section RadicalFrame

/-!
# Extending derivations of a radical law

We use a choice of radical coordinates exactly as in ModelsLaw. The
extension is zero on scalars and agrees with the given map on the radical.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

structure RadicalFrame (A : LocalModel) {d : ℕ} (b : Law d) where
  f : Vec d →ₗ[ℂ] A.carrier
  inj : Function.Injective f
  range : LinearMap.range f = powerSpace A 1
  mul : ∀ u v, f (b u v) = f u * f v

namespace RadicalFrame
variable {A : LocalModel} {d : ℕ} {b : Law d} (F : RadicalFrame A b)
local notation "ι" => algebraMap ℂ A.carrier

theorem nonempty (h : ModelsLaw A b) : Nonempty (RadicalFrame A b) := by
  obtain ⟨f,hi,hr,hf⟩ := h
  exact ⟨f,hi,hr,hf⟩

theorem mem (a : A.carrier) : a ∈ LinearMap.range F.f ↔ a ∈ maximal A := by
  rw [F.range,powerSpace,pow_one]
  rfl

theorem split_surjective : Function.Surjective ((Algebra.linearMap ℂ A.carrier).coprod F.f) := by
  intro a
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  obtain ⟨u,hu⟩ := (F.mem _).mpr hc
  refine ⟨(c,u),?_⟩
  change ι c + F.f u = a
  rw [hu,add_sub_cancel]

theorem split_injective : Function.Injective ((Algebra.linearMap ℂ A.carrier).coprod F.f) := by
  rintro ⟨a,u⟩ ⟨c,v⟩ h
  change ι a + F.f u = ι c + F.f v at h
  have hf (x : Vec d) : IsLocalRing.residue A.carrier (F.f x) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((F.mem _).mp ⟨x,rfl⟩)
  have he := congrArg (IsLocalRing.residue A.carrier) h
  rw [map_add,map_add,hf,hf,add_zero,add_zero] at he
  have : a = c := A.residue.injective he
  subst c
  exact Prod.ext rfl (F.inj (add_left_cancel h))

def split : (ℂ × Vec d) ≃ₗ[ℂ] A.carrier :=
  LinearEquiv.ofBijective _ ⟨F.split_injective,F.split_surjective⟩

def coord : A.carrier →ₗ[ℂ] Vec d := (LinearMap.snd ℂ ℂ _).comp F.split.symm.toLinearMap

theorem coord_add (c : ℂ) (x : Vec d) : F.coord (ι c + F.f x) = x :=
  congrArg Prod.snd (F.split.symm_apply_apply (c,x))

theorem coord_f (x : Vec d) : F.coord (F.f x) = x := by
  simpa using F.coord_add 0 x

theorem decompose (a : A.carrier) : ∃ c u, a = ι c + F.f u := by
  obtain ⟨⟨c,u⟩,e⟩ := F.split_surjective a
  exact ⟨c,u,e.symm⟩

theorem coord_mul (c e : ℂ) (u v : Vec d) :
    F.coord ((ι c + F.f u) * (ι e + F.f v)) = c • v + e • u + b u v := by
  have h : (ι c + F.f u) * (ι e + F.f v) = ι (c*e) + F.f (c • v + e • u + b u v) := by
    rw [map_add,map_add,map_smul,map_smul,F.mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    ring
  rw [h,F.coord_add]

def prolong (T : lawDerivations b) : Derivation ℂ A.carrier A.carrier :=
  Derivation.mk' (F.f.comp (T.val.comp F.coord)) (by
    intro x y
    obtain ⟨c,u,rfl⟩ := F.decompose x
    obtain ⟨e,v,rfl⟩ := F.decompose y
    have ht := (mem_lawDerivations b _).mp T.property
    simp only [LinearMap.comp_apply,F.coord_mul,F.coord_add]
    simp only [map_add,map_smul,ht,F.mul]
    simp only [smul_eq_mul,Algebra.smul_def]
    ring)

theorem prolong_apply (T : lawDerivations b) (a : A.carrier) :
    F.prolong T a = F.f (T.val (F.coord a)) := rfl

def extension : lawDerivations b →ₗ[ℂ] Derivation ℂ A.carrier A.carrier where
  toFun := F.prolong
  map_add' T U := by
    refine Derivation.ext fun a ↦ ?_
    simp [prolong_apply]
  map_smul' c T := by
    refine Derivation.ext fun a ↦ ?_
    simp [prolong_apply]

theorem extension_f (T : lawDerivations b) (v : Vec d) :
    F.extension T (F.f v) = F.f (T.val v) := by
  change F.prolong T (F.f v) = _
  rw [prolong_apply,F.coord_f]

theorem extension_injective : Function.Injective F.extension := by
  intro T U he
  apply Subtype.ext
  refine LinearMap.ext fun v ↦ F.inj ?_
  rw [← F.extension_f,he,F.extension_f]

end RadicalFrame
end TerminalGeometry

end

end RadicalFrame

section ConjugateLaw

/-!
# Scalar conjugation of a radical multiplication law

Conjugation applies a field automorphism to each coefficient and
intertwines multiplication by a semilinear change of coordinates.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {ι : Type} {d : ℕ} (σ : ℂ ≃+* ℂ)

def twist (ι : Type) : (ι → ℂ) ≃ₛₗ[(σ : ℂ →+* ℂ)] (ι → ℂ) where
  toFun x := σ ∘ x
  invFun x := σ.symm ∘ x
  map_add' x y := funext fun i ↦ map_add σ (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul σ a (x i)
  left_inv _ := funext fun _ ↦ σ.symm_apply_apply _
  right_inv _ := funext fun _ ↦ σ.apply_symm_apply _

@[simp] theorem twist_apply (x : ι → ℂ) (i : ι) : twist σ ι x i = σ (x i) := rfl

theorem twist_basis (i : Fin d) : twist σ _ (basisVector i) = basisVector i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [basisVector]
  simp [basisVector,Pi.single_eq_of_ne h]

theorem semilinear_finrank {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₛₗ[(σ : ℂ →+* ℂ)] N) :
    Module.finrank ℂ M = Module.finrank ℂ N := by
  let g := (Module.finBasis ℂ N).equivFun
  let f : M ≃ₗ[ℂ] (Fin (Module.finrank ℂ N) → ℂ) := (e.trans g).trans (twist σ _).symm
  rw [f.finrank_eq,Module.finrank_pi,Fintype.card_fin]

def conjugate (β : Law d) : Law d := lawOfCoordinates (σ ∘ lawCoordinates β)

@[simp] theorem coord_conjugate (β : Law d) :
    lawCoordinates (conjugate σ β) = σ ∘ lawCoordinates β :=
  lawCoordinates_lawOfCoordinates _

theorem sum_basis (x : Vec d) : ∑ i, x i • basisVector i = x := by
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
    (Pi.basisFun ℂ (Fin d)).sum_repr x

theorem conjugate_mul (β : Law d) (x y : Vec d) :
    conjugate σ β (twist σ _ x) (twist σ _ y) = twist σ _ (β x y) := by
  have he (i j : Fin d) :
      conjugate σ β (basisVector i) (basisVector j) = twist σ _ (β (basisVector i) (basisVector j)) :=
    funext fun l ↦ congrFun (coord_conjugate σ β) (i,j,l)
  rw [← sum_basis x,← sum_basis y]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,LinearMap.sum_apply,
    LinearMap.smul_apply,he]

theorem conjugate_orbit {β γ : Law d} (h : γ ∈ lawOrbit β) :
    conjugate σ γ ∈ lawOrbit (conjugate σ β) := by
  obtain ⟨f,hf⟩ := h
  let e := twist σ (Fin d)
  let g : Vec d ≃ₗ[ℂ] Vec d := (e.symm.trans f).trans e
  have hg (v : Vec d) : g (e v) = e (f v) := by
    simp only [g,LinearEquiv.trans_apply,e.symm_apply_apply]
  refine ⟨g,fun u v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  rw [hg,hg,conjugate_mul,conjugate_mul,hg,hf]

theorem twist_power (β : Law d) (n : ℕ) :
    (powerFromOne β n).map (twist σ (Fin d)).toLinearMap =
      powerFromOne (conjugate σ β) n := by
  induction n with
  | zero =>
    rw [powerFromOne,powerFromOne,Submodule.map_top,LinearEquiv.range]
  | succ n ih =>
    rw [powerFromOne,powerFromOne,Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨_,⟨u,v,hv,rfl⟩,rfl⟩
      refine ⟨twist σ _ u,twist σ _ v,?_,(conjugate_mul σ β u v).symm⟩
      rw [← ih]
      exact ⟨v,hv,rfl⟩
    rintro ⟨u,v,hv,rfl⟩
    obtain ⟨x,rfl⟩ := (twist σ _).surjective u
    rw [← ih] at hv
    obtain ⟨y,hy,rfl⟩ := hv
    exact ⟨β x y,⟨_,_,hy,rfl⟩,(conjugate_mul σ β x y).symm⟩

theorem conjugate_locus {H : HF} {β : Law (radicalDim H)} (h : β ∈ X H) :
    conjugate σ β ∈ X H := by
  obtain ⟨hw,hc,ha,hz,hd⟩ := h
  refine ⟨hw,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := (twist σ _).surjective x
    obtain ⟨v,rfl⟩ := (twist σ _).surjective y
    rw [conjugate_mul,conjugate_mul,hc u v]
  · intro x y z
    obtain ⟨u,rfl⟩ := (twist σ _).surjective x
    obtain ⟨v,rfl⟩ := (twist σ _).surjective y
    obtain ⟨w,rfl⟩ := (twist σ _).surjective z
    simp only [conjugate_mul,ha]
  · rw [← twist_power,hz,Submodule.map_bot]
  intro n hn
  rw [← twist_power,← hd n hn]
  exact (semilinear_finrank σ ((twist σ _).submoduleMap _)).symm

end TerminalGeometry.Parameters

end

end ConjugateLaw

section ConjugateModel

/-!
# From automorphisms of an unmarked algebra to conjugate radical laws

The full algebra may be presented on a basis that does not contain the
unit or a basis of the radical. A field automorphism fixing its structure
constants acts semilinearly. Nonunits give an intrinsic description of
the radical and hence the conjugate law belongs to the original orbit.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {ι : Type} {d : ℕ} (σ : ℂ ≃+* ℂ)

section Full

variable [Fintype ι] {A : Type} [CommRing A] [Algebra ℂ A] (B : Basis ι ℂ A)

def twistOn : A ≃ₛₗ[(σ : ℂ →+* ℂ)] A :=
  (B.equivFun.trans (twist σ ι)).trans B.equivFun.symm

theorem twistOn_basis (i : ι) : twistOn σ B (B i) = B i := by
  classical
  apply B.equivFun.injective
  simp only [twistOn,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext j
  rw [twist_apply,B.equivFun_self]
  split <;> simp

theorem twistOn_mul (t : ι → ι → ι → ℂ)
    (hb : ∀ i j, B i * B j = ∑ l, t i j l • B l)
    (ht : ∀ i j l, σ (t i j l) = t i j l) :
    ∀ u v, twistOn σ B (u * v) = twistOn σ B u * twistOn σ B v := by
  have h (i j) : twistOn σ B (B i * B j) = twistOn σ B (B i) * twistOn σ B (B j) := by
    rw [twistOn_basis,twistOn_basis,hb]
    simp only [map_sum,LinearEquiv.map_smulₛₗ,twistOn_basis]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg (· • B l) (ht i j l)
  intro u v
  rw [← B.sum_repr u,← B.sum_repr v]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,
    LinearEquiv.map_smulₛₗ,h]

end Full

theorem conjugate_models {A : LocalModel} {β : Law d} (hm : ModelsLaw A β)
    (e : A.carrier ≃ₛₗ[(σ : ℂ →+* ℂ)] A.carrier)
    (he : ∀ u v, e (u * v) = e u * e v) :
    ModelsLaw A (conjugate σ β) := by
  obtain ⟨f,hi,hr,hf⟩ := hm
  let g : Vec d →ₗ[ℂ] A.carrier :=
    e.toLinearMap.comp (f.comp (twist σ (Fin d)).symm.toLinearMap)
  have hg (x) : g (twist σ _ x) = e (f x) := by
    simp only [g,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  refine ⟨g,e.injective.comp (hi.comp (twist σ _).symm.injective),?_,?_⟩
  · let E : A.carrier ≃+* A.carrier := ⟨e.toEquiv,he,e.map_add⟩
    have hp (x : A.carrier) : e x ∈ powerSpace A 1 ↔ x ∈ powerSpace A 1 := by
      rw [powerSpace,pow_one]
      change E x ∈ IsLocalRing.maximalIdeal _ ↔ x ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
        mem_nonunits_iff,isUnit_map_iff]
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [hp,← hr,LinearMap.mem_range,LinearMap.mem_range]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨z,rfl⟩ := (twist σ _).surjective v
      exact ⟨z,e.injective ((hg z).symm.trans hv)⟩
    rintro ⟨z,rfl⟩
    exact ⟨_,hg z⟩
  intro x y
  obtain ⟨u,rfl⟩ := (twist σ _).surjective x
  obtain ⟨v,rfl⟩ := (twist σ _).surjective y
  rw [conjugate_mul,hg,hg,hg,hf,he]

theorem orbit_of_fixed_table {A : LocalModel} {β : Law d} (hm : ModelsLaw A β)
    [Fintype ι] (B : Basis ι ℂ A.carrier) (t : ι → ι → ι → ℂ)
    (hb : ∀ i j, B i * B j = ∑ l, t i j l • B l)
    (ht : ∀ i j l, σ (t i j l) = t i j l) :
    conjugate σ β ∈ lawOrbit β :=
  (isomorphic_iff_lawOrbit hm (conjugate_models σ hm _ (twistOn_mul σ B t hb ht))).mp
    ⟨AlgEquiv.refl⟩

end TerminalGeometry.Parameters

end

end ConjugateModel

section RadicalProjection

/-!
# Projecting a fixed basis to the radical

The projection is independent of the chosen frame because the splitting
into scalar and radical parts is unique. In particular each automorphism
of a model over a given field preserves this projection semilinearly.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {A : LocalModel} {m : ℕ} {β : Law m} (F : RadicalFrame A β)

def radPart : A.carrier →ₗ[ℂ] powerSpace A 1 :=
  (F.f.comp F.coord).codRestrict _ fun x ↦ F.range ▸
    (show F.f (F.coord x) ∈ LinearMap.range F.f from ⟨_,rfl⟩)

theorem radPart_apply (x : A.carrier) : (radPart F x).val = F.f (F.coord x) := rfl

theorem radPart_onto : Function.Surjective (radPart F) := by
  intro x
  have hx : x.val ∈ LinearMap.range F.f := F.range.ge x.property
  obtain ⟨v,hv⟩ := hx
  refine ⟨F.f v,Subtype.ext ?_⟩
  rw [radPart_apply,F.coord_f,hv]

theorem radPart_fixed (e : A.carrier ≃ₛₗ[(σ : ℂ →+* ℂ)] A.carrier)
    (hm : ∀ a b, e (a*b) = e a * e b) {x : A.carrier} (hx : e x = x) :
    e (radPart F x).val = (radPart F x).val := by
  let E : A.carrier ≃+* A.carrier := ⟨e.toEquiv,hm,e.map_add⟩
  obtain ⟨c,u,rfl⟩ := F.decompose x
  rw [radPart_apply,F.coord_add]
  have hr : e (F.f u) ∈ maximal A := by
    change E (F.f u) ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp ((F.mem _).mp ⟨u,rfl⟩))
  obtain ⟨v,hv⟩ := (F.mem _).mpr hr
  have hs : e (algebraMap ℂ A.carrier c) = algebraMap ℂ A.carrier (σ c) := by
    rw [Algebra.algebraMap_eq_smul_one,LinearEquiv.map_smulₛₗ,show e 1 = 1 from E.map_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  rw [map_add,hs,← hv] at hx
  have he : (σ c,v) = (c,u) := F.split_injective hx
  exact hv.symm.trans (congrArg F.f (congrArg Prod.snd he))

end TerminalGeometry.Presentation

end

end RadicalProjection

section ChosenProjection

/-!
# Presentations with prescribed generators

A surjection out of the truncation with the prescribed number of variables
is automatically minimal. Compare the full kernel rank and its intersection
with the square with those of one minimal presentation.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Presentation

variable {H : HF} {A : LocalModel} {f : Trunc H →ₐ[ℂ] A.carrier}

theorem minimal_projection (ha : HasHilbert A H) (hs : Function.Surjective f)
    (hm : Ideal.map f (plusIdeal H) = maximal A) :
    RingHom.ker f ≤ plusIdeal H ^ 2 := by
  refine late ha hs hm 2 ?_
  obtain ⟨g,hg,hk,hg'⟩ := ha.exists_trunc_projection
  have hw : LinearMap.ker g.toLinearMap ≤ power H 2 := hk
  have he := layers ha hg hg' 2
  rw [inf_eq_right.mpr hw] at he
  have hh := kernel_rank ha hg
  omega

theorem point_of_projection {a : Classes H} {π : Trunc H →ₐ[ℂ] a.out.val.carrier}
    (hs : Function.Surjective π) (hm : Ideal.map π (plusIdeal H) = maximal a.out.val) :
    ∃ b : Space H, b.J = RingHom.ker π ∧ classOf b = a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have he (i : ℕ) : (quotientPower H (RingHom.ker π) i).map e.toLinearMap =
      powerSpace a.out.val i := map_quotientPower_of_projection hs hm i
  have hy : RingHom.ker π ∈ Y H := by
    refine ⟨a.out.property.1,minimal_projection a.out.property hs hm,fun i _ _ ↦ ?_⟩
    rw [← a.out.property.power_rank,← he]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq
  exact ⟨⟨_,hy⟩,rfl,(classOf_eq (b := rep a)
    (presents_of_algEquiv hy (rep a).property (rep_models a) e (he 1))).trans (ofLaw_rep a)⟩


/-- Use a prescribed generating pair without moving it by any change
of variables. -/
theorem binary_projection {L : HF} {a : Classes (1::2::L)} {x y : a.out.val.carrier}
    (hg : Binary.Gen a.out.val x y) :
    ∃ (b : Space (1::2::L)) (π : Trunc (1::2::L) →ₐ[ℂ] a.out.val.carrier),
      b.J = RingHom.ker π ∧ classOf b = a ∧
      π (truncVar (1::2::L) (0 : Fin 2)) = x ∧ π (truncVar (1::2::L) (1 : Fin 2)) = y := by
  let g : Fin 2 → a.out.val.carrier := ![x,y]
  have hm (i) : g i ∈ maximal a.out.val := by
    fin_cases i
    · exact hg.left
    exact hg.right
  obtain ⟨π,hπ,hg'⟩ := exists_trunc_hom (H := 1::2::L)
    (maximal a.out.val) a.out.property.2.2.1 g hm
  have hs := hg.onto a.out.property.2.2.1 π ⟨_,hg' (0 : Fin 2)⟩ ⟨_,hg' (1 : Fin 2)⟩
  have he : Ideal.map π (plusIdeal (1::2::L)) = maximal a.out.val := by
    rw [← comap_maximal_trunc π hπ,Ideal.map_comap_of_surjective π hs]
  obtain ⟨b,hb,he'⟩ := point_of_projection (a := a) hs he
  exact ⟨b,π,hb,he',hg' (0 : Fin 2),hg' (1 : Fin 2)⟩

end TerminalGeometry.Presentation

end

end ChosenProjection

section SelectGenerators

/-!
# Minimal generators chosen from a spanning family
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

theorem select_basis {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι] {n : ℕ}
    (v : ι → V) (hv : Submodule.span ℂ (Set.range v) = ⊤) (hd : finrank ℂ V = n) :
    ∃ (j : Fin n → ι) (B : Basis (Fin n) ℂ V), ∀ i, B i = v (j i) := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℂ v
  rw [hv] at hs
  let B := Basis.mk hi hs.ge
  haveI : Finite κ := Finite.of_injective _ ha
  letI := Fintype.ofFinite κ
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans hd)
  exact ⟨a ∘ e.symm,B.reindex e,fun i ↦ by rw [Basis.reindex_apply]; exact Basis.mk_apply _ _ _⟩

theorem projection_from_basis {A : LocalModel} (ha : HasHilbert A H) {ι : Type} [Fintype ι]
    (B : Basis ι ℂ A.carrier) {d : ℕ} {β : Law d} (F : RadicalFrame A β) :
    ∃ π : Trunc H →ₐ[ℂ] A.carrier, Function.Surjective π ∧
      Ideal.map π (plusIdeal H) = maximal A ∧
      ∀ i, ∃ j, π (truncVar H i) = (radPart F (B j)).val := by
  let U := powerSpace A 1
  let Q := (powerSpace A 2).comap U.subtype
  have hu (x : A.carrier) : x ∈ U ↔ x ∈ maximal A := by
    rw [show U = Submodule.restrictScalars ℂ (maximal A) by simp [U,powerSpace]]
    rfl
  have hd : finrank ℂ (U ⧸ Q) = embDim H := ha.2.2.2 1
  let r := Q.mkQ.comp (radPart F)
  have hs : Submodule.span ℂ (Set.range (r ∘ B)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Q.mkQ_surjective.comp (radPart_onto F))
  obtain ⟨j,C,hC⟩ := select_basis (r ∘ B) hs hd
  let g := fun i ↦ radPart F (B (j i))
  obtain ⟨π,hπ,hv⟩ := exists_trunc_hom (H := H) (maximal A) ha.2.2.1
    (fun i ↦ (g i).val) (fun i ↦ (hu _).mp (g i).property)
  have hp : Function.Surjective π := by
    apply surjective_of_range_mod_sq π (maximal A) ha.2.2.1 A.sub_scalar_mem
    let R := (LinearMap.range π.toLinearMap).comap U.subtype
    have he : ⊤ ≤ R.map Q.mkQ := by
      rw [← C.span_eq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨g i,⟨_,hv i⟩,(hC i).symm⟩
    intro a h
    let x : U := ⟨a,(hu _).mpr h⟩
    obtain ⟨y,hy,hy'⟩ := he (Submodule.mem_top (x := Q.mkQ x))
    refine ⟨y.val,hy,(hu _).mp y.property,?_⟩
    change x - y ∈ Q
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQ (x-y) = 0
    rw [map_sub,hy',sub_self]
  refine ⟨π,hp,?_,fun i ↦ ⟨_,hv i⟩⟩
  rw [← comap_maximal_trunc π hπ,Ideal.map_comap_of_surjective π hp]

end TerminalGeometry.Presentation

end

end SelectGenerators

section PolynomialLinear

/-! Linear combinations of polynomial coordinates. -/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

theorem polynomial_linear {ι κ Ω : Type} [Fintype κ] {x : Ω → ι → ℂ} {y : Ω → κ → ℂ}
    (hy : ∀ i, PolyOn x (fun t ↦ y t i)) (L : Dual ℂ (κ → ℂ)) :
    PolyOn x (fun t ↦ L (y t)) := by
  classical
  let e := Pi.basisFun ℂ κ
  refine (PolyOn.sum (f := fun t i ↦ y t i * L (e i))
    (fun i ↦ (hy i).mul (.const _ _))).congr fun t ↦ ?_
  rw [← show L (∑ i, y t i • e i) = L (y t) from
    congrArg L (by simpa [e] using e.sum_equivFun (y t))]
  simp only [map_sum,map_smul,smul_eq_mul]

end TerminalGeometry

end

end PolynomialLinear
