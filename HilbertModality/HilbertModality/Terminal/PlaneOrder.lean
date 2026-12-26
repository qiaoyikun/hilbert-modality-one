import HilbertModality.ConicCoords
import HilbertModality.CubicTensorLift
import HilbertModality.Terminal.Classes
import HilbertModality.Terminal.Deficit
import HilbertModality.Terminal.Derivations
import HilbertModality.Terminal.Formula
import HilbertModality.Terminal.Grassmannian
import HilbertModality.Terminal.PlaneForms

section WeierSingular

/-! The differential criterion for smoothness, including the two coordinate parameters. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

def Smooth (F : V → ℂ) := ∀ x, Singular F x → x = 0

theorem Smooth.map (h : Smooth F) (he : Equivalent F G) : Smooth G := by
  obtain ⟨M,t,_,rfl⟩ := he.symm.translate_eq
  intro u hu
  exact M.symm.map_eq_zero_iff.mp (h _ (hu.map _ _))

theorem derivatives (a b : ℂ) {u : V} (h : Singular (weier a b) u) :
    u.1*u.2.2 = 0 ∧ 3*u.2.1^2+a*u.2.2^2 = 0 ∧
    u.1^2+2*a*u.2.1*u.2.2+3*b*u.2.2^2 = 0 := by
  have h₁ := h (1,0,0)
  have h₂ := h (0,1,0)
  have h₃ := h (0,0,1)
  simp [diff,weier] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁/4,by linear_combination h₂/2,
    by linear_combination h₃/2⟩

theorem discriminant (a b : ℂ) {u : V} (h : Singular (weier a b) u) (hu : u ≠ 0) :
    4*a^3 + 27*b^2 = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := derivatives a b h
  have hz : u.2.2 ≠ 0 := by
    intro h
    rw [h] at h₂ h₃
    have hy : u.2.1 = 0 := by simpa using h₂
    have hx : u.1 = 0 := by simpa using h₃
    exact hu (by simp [Prod.ext_iff,hx,hy,h])
  have hx := (mul_eq_zero.mp h₁).resolve_right hz
  rw [hx] at h₃
  have hh : b*u.2.2^3 = 2*u.2.1^3 := by
    linear_combination u.2.2/3*h₃ - 2*u.2.1/3*h₂
  have he : a*u.2.2^2 = -3*u.2.1^2 := by linear_combination h₂
  apply mul_right_cancel₀ (pow_ne_zero 6 hz)
  calc
    _ = 4*(a*u.2.2^2)^3 + 27*(b*u.2.2^3)^2 := by ring
    _ = _ := by rw [he,hh]; ring

theorem regular_smooth {t : Option ℂ} (ht : t ≠ nodal) : Smooth (regular t).form := by
  intro u hu
  by_contra hn
  have h := discriminant (A t) (B t) hu hn
  have hb : B t ≠ 0 := by
    intro he
    have ha : A t = 0 := by rw [he] at h; simpa using h
    exact (AB_ne t).elim (· ha) (· he)
  apply ht
  rw [← parameter_spec t,parameter,if_neg hb,nodal,Option.some.injEq,div_eq_iff (pow_ne_zero 2 hb)]
  linear_combination h/4

theorem node_singular : ¬ Smooth node.form := by
  intro h
  have hz := (h.map node_equiv.symm) (1,0,0) (by intro v; simp [crossing,diff]; ring)
  norm_num [Prod.ext_iff] at hz

theorem smooth_iff (v : Vertex) :
    Smooth v.form ↔ ∃ t, v = regular t ∧ t ≠ nodal := by
  constructor
  · intro h
    cases v with
    | regular t =>
      refine ⟨t,rfl,?_⟩
      rintro rfl
      exact node_singular h
    | cusp =>
      have hz := h (0,0,1) (by intro w; simp [form,diff,weier]; ring)
      norm_num [Prod.ext_iff] at hz
    | _ =>
      have hz := h (0,1,0) (by intro w; simp [form,diff] <;> ring)
      norm_num [Prod.ext_iff] at hz
  rintro ⟨t,rfl,ht⟩
  exact regular_smooth ht

end TerminalGeometry.TernaryCubic

/-! The eight singular labels and the one-parameter smooth locus. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

open scoped Classical
open Vertex

def singularSet : Finset Vertex :=
  {.pure,.double,.concurrent,.triangle,.tangent,.secant,.cusp,node}

theorem singularSet_card : singularSet.card = 8 := by
  simp [singularSet,node]

theorem mem_singularSet (v : Vertex) : v ∈ singularSet ↔ ¬Smooth v.form := by
  rw [smooth_iff]
  cases v <;> simp [singularSet, node,nodal]

theorem eight_singular : Nat.card {v : Vertex // ¬Smooth v.form} = 8 := by
  have h : {v : Vertex | ¬Smooth v.form} = (singularSet : Set Vertex) :=
    Set.ext (fun v ↦ (mem_singularSet v).symm)
  change Nat.card ↥({v : Vertex | ¬Smooth v.form}) = _
  rw [h]
  change Nat.card ↥singularSet = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,singularSet_card]

def smoothLabels : {t : Option ℂ // t ≠ nodal} ≃ {v : Vertex // Smooth v.form} :=
  Equiv.ofBijective (fun t ↦ ⟨regular t.val,regular_smooth t.property⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (regular.inj (congrArg Subtype.val h))
    · rintro ⟨v,hv⟩
      obtain ⟨t,rfl,ht⟩ := (smooth_iff v).mp hv
      exact ⟨⟨t,ht⟩,rfl⟩)

end TerminalGeometry.TernaryCubic

end

end

end WeierSingular

section PlaneClasses

/-! The plane cubic as a relation in the truncation. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

abbrev relH : HF := [1,3,6,9]
abbrev outH : HF := [1,3,6,1]

theorem polarPair : Paired relH outH :=
  paired (n := 3) (d := 3) (q := 9) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem relShape : Shape relH 1 := polarPair.left

def evaluate (z : W relH) (x : V) : ℂ := sample (H := relH) (Conics.coords.symm x) z

theorem eval_components (x : V) : coords.symm x = components x := by
  apply coords.injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

theorem eval_injective : Function.Injective evaluate := by
  intro z w he
  apply sample_separates
  intro x
  have hh := congrFun he (coords x)
  simpa [evaluate] using hh

theorem eval_zero : evaluate 0 = 0 := by ext; simp [evaluate]

theorem eval_ne_iff : evaluate z ≠ 0 ↔ z ≠ 0 := by
  rw [← eval_injective.ne_iff,eval_zero]

theorem as_tensor (z : W relH) :
    ∃ S : PlaneCubic.Sym 3, ∀ x, evaluate z (coords x) = S.T x x x := by
  obtain ⟨p,rfl⟩ := (homogeneousEquiv relH).surjective z
  obtain ⟨S,hS⟩ := PlaneCubic.lift (n := 3) p.property
  refine ⟨S,fun x ↦ ?_⟩
  rw [evaluate,LinearEquiv.symm_apply_apply,sample_form,← hS]
  rfl

theorem eval_listed (hz : z ≠ 0) : ∃ v : Vertex, Equivalent (evaluate z) v.form := by
  obtain ⟨S,hS⟩ := as_tensor z
  have hn : ∃ x, S.T x x x ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (eval_ne_iff.mpr hz)
    obtain ⟨y,rfl⟩ := coords.surjective x
    exact ⟨y,(hS y) ▸ hx⟩
  obtain ⟨v,L,t,ht,hL⟩ := normal_form S hn
  exact ⟨v,L.trans coords,t,ht,fun x ↦ (hS _).trans (hL x)⟩

end TerminalGeometry.TernaryCubic

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

theorem eval_action {f : Move relH} {g : Change relH} (hg : Acts f g) (z : W relH) (x : V) :
    evaluate (action f z) x =
      evaluate z (((coords.symm.trans (SymSq.transpose g)).trans coords) x) := by
  rw [evaluate,sample_action hg,evaluate]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem point_iff (hz : z ≠ 0) (hw : w ≠ 0) :
    relShape.point hz = relShape.point hw ↔ Equivalent (evaluate z) (evaluate w) := by
  rw [relShape.point_iff]
  constructor
  · rintro ⟨f,c,hc,h⟩
    obtain ⟨g,hg⟩ := linear_part (show 0 < lastDegree relH by decide) f
    refine ⟨(coords.symm.trans (SymSq.transpose g)).trans coords,c,hc,fun x ↦ ?_⟩
    rw [← eval_action hg,h]
    exact map_smul _ _ _
  rintro ⟨L,c,hc,h⟩
  let g : Change relH := (coords.trans L).trans coords.symm
  obtain ⟨f,hf⟩ := realize (SymSq.transpose g)
  refine ⟨f,c,hc,eval_injective ?_⟩
  funext x
  rw [eval_action hf,SymSq.transpose_transpose]
  simp only [g,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change evaluate z (Conics.coords (Conics.coords.symm
    (L (Conics.coords (Conics.coords.symm x))))) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,h]
  simp only [evaluate,map_smul,smul_eq_mul]

theorem line_of_eval (hv : v.form = evaluate z) : z ≠ 0 :=
  eval_ne_iff.mp (hv ▸ v.nonzero)

end TerminalGeometry.TernaryCubic

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

def mon (i j k : Fin 3) : W relH :=
  Terminal.product relH ![basisVector i,basisVector j,basisVector k]

theorem eval_mon (i j k : Fin 3) (x : V) :
    evaluate (mon i j k) x = components x i * components x j * components x k := by
  rw [evaluate,mon,sample_product,eval_components]
  change (∏ l : Fin 3, SymSq.dual 3 (![basisVector i,basisVector j,basisVector k] l)
    (components x)) = _
  simp [Fin.prod_univ_three,SymSq.dual_basis,mul_assoc]

theorem eval_add (z w : W relH) (x : V) :
    evaluate (z+w) x = evaluate z x + evaluate w x := map_add _ _ _

theorem eval_smul (c : ℂ) (z : W relH) (x : V) :
    evaluate (c • z) x = c*evaluate z x := map_smul _ _ _

def Vertex.relation : Vertex → W relH
  | .pure => mon 2 2 2
  | .double => mon 0 0 2
  | .concurrent => mon 0 0 2 + mon 2 2 2
  | .triangle => mon 0 1 2
  | .tangent => mon 0 0 2 + mon 1 2 2
  | .secant => mon 0 1 2 + mon 2 2 2
  | .cusp => mon 0 0 2 + mon 1 1 1
  | .regular t => mon 0 0 2 + mon 1 1 1 + A t • mon 1 2 2 + B t • mon 2 2 2

theorem Vertex.eval_relation (v : Vertex) : evaluate v.relation = v.form := by
  ext x
  cases v <;> simp [relation,eval_add,eval_smul,eval_mon,components,form,weier,sq] <;> ring

theorem Vertex.ne_zero (v : Vertex) : v.relation ≠ 0 :=
  line_of_eval v.eval_relation.symm

end TerminalGeometry.TernaryCubic

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

def algebra (v : Vertex) : Classes relH := relShape.point v.ne_zero

theorem class_iff (hz : z ≠ 0) (v : Vertex) :
    relShape.point hz = algebra v ↔ Equivalent (evaluate z) v.form := by
  rw [algebra,point_iff,v.eval_relation]

theorem algebra_injective : Function.Injective algebra := by
  intro u v he
  apply separate
  rw [← u.eval_relation]
  exact (class_iff u.ne_zero _).mp he

theorem algebra_surjective : Function.Surjective algebra := by
  intro a
  obtain ⟨b,rfl⟩ := classOf_surjective relH a
  obtain ⟨z,hz,rfl⟩ := relShape.exists_line b
  obtain ⟨v,hv⟩ := eval_listed hz
  exact ⟨v,((class_iff hz v).mpr hv).symm⟩

def classes : Vertex ≃ Classes relH :=
  Equiv.ofBijective algebra ⟨algebra_injective,algebra_surjective⟩

def outputs : Vertex ≃ Classes outH := classes.trans polarPair.dualEquiv

theorem output_le : outputs v ≤ outputs u ↔ algebra v ≤ algebra u :=
  polarPair.dual_le _ _

theorem output_arrow : Arrow (outputs u) (outputs v) ↔ Arrow (algebra u) (algebra v) :=
  polarPair.arrow_iff _ _

theorem singular_classes {H : HF} (e : Vertex ≃ Classes H) :
    Nat.card {a : Classes H // ¬Smooth (e.symm a).form} = 8 := by
  rw [← eight_singular]
  exact Nat.card_congr (Equiv.subtypeEquiv e.symm (fun _ ↦ Iff.rfl))

end TerminalGeometry.TernaryCubic

end

end

end

end

end PlaneClasses

section PlaneMonomialRanks

/-! Three orbit dimensions obtained directly from the monomial theorem. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Flow Finsupp Vertex

theorem mon_dimension (i j k : Fin 3) (v : Vertex) (hv : v.relation = mon i j k) :
    fiberDimension (algebra v) = ({i,j,k} : Finset (Fin 3)).card * 2 := by
  let m : Exponent 3 := single i 1 + single j 1 + single k 1
  have hm : ((homogeneousEquiv relH).symm v.relation).val = unitMon m := by
    rw [hv,mon,Terminal.product,LinearEquiv.symm_apply_apply]
    change (∏ l : Fin 3, linearForm (![basisVector i,basisVector j,basisVector k] l)) = _
    simp [Fin.prod_univ_three,unit_letter,MvPolynomial.X,unitMon,m,
      MvPolynomial.monomial_mul,add_assoc]
  rw [algebra,one_relation relShape _ m hm]
  change m.support.card * 2 = _
  simp [m,support_sum,Finsupp.support_single_ne_zero,Finset.union_assoc]
  rfl

theorem dim_pure : fiberDimension (algebra .pure) = 2 := by
  rw [mon_dimension 2 2 2 _ rfl]
  decide

theorem dim_double : fiberDimension (algebra .double) = 4 := by
  rw [mon_dimension 0 0 2 _ rfl]
  decide

theorem dim_triangle : fiberDimension (algebra .triangle) = 6 := by
  rw [mon_dimension 0 1 2 _ rfl]
  decide

end TerminalGeometry.TernaryCubic

end

end PlaneMonomialRanks

section TerminalSlice

/-!
# The affine slice of the projective space of single relations

Choose the marks in the kernel of a fixed linear functional. Projecting
a vector of value one onto any ideal in this chart gives its unique
representative on the same affine hyperplane.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} (h : Shape H 1)

variable {u : Marks H} {z : W H} {φ : Dual ℂ (W H)}

def liftDual (φ : Dual ℂ (W H)) : Dual ℂ (Trunc H) := φ.comp (retract (W H))

@[simp] theorem liftDual_val (φ : Dual ℂ (W H)) (z : W H) :
    liftDual φ z.val = φ z := by
  change φ (retract _ z.val) = _
  rw [retract_val]

theorem nonzero_of_value (hz : φ z = 1) : z ≠ 0 := by
  intro he
  rw [he,map_zero] at hz
  exact zero_ne_one hz

def Flat (φ : Dual ℂ (W H)) (u : Marks H) : Prop := ∀ i, liftDual φ (u i) = 0

theorem line_mem (hz : z ≠ 0) {x : Trunc H} :
    x ∈ (h.line hz).J ↔ ∃ c : ℂ, c • z.val = x := by
  constructor
  · intro hx
    let w : W H := ⟨x,(h.subspace (h.line hz).mem).1 hx⟩
    have hw : w ∈ plane (h.line hz) := hx
    rw [plane_line,Submodule.mem_span_singleton] at hw
    obtain ⟨c,hc⟩ := hw
    exact ⟨c,congrArg Subtype.val hc⟩
  rintro ⟨c,rfl⟩
  change c • z ∈ plane (h.line hz)
  rw [plane_line,Submodule.mem_span_singleton]
  exact ⟨c,rfl⟩

theorem line_chart (hz : φ z = 1) :
    ∃ (u : Marks H) (a : Entry u), a.point = h.line (nonzero_of_value hz) ∧ Flat φ u := by
  obtain ⟨u,q,hq⟩ := has_chart (h.line (nonzero_of_value hz))
  let v := fun i ↦ u i - liftDual φ (u i) • z.val
  have hn : Normalized (h.line (nonzero_of_value hz)) v q := by
    have he : q z.val = 0 := (hq.2 _).mpr ((h.line_mem _).mpr ⟨1,one_smul _ _⟩)
    refine ⟨fun i ↦ ?_,hq.2⟩
    dsimp only [v]
    rw [map_sub,map_smul,he,smul_zero,sub_zero,hq.1]
  refine ⟨v,⟨_,q,hn⟩,rfl,fun i ↦ ?_⟩
  simp [v,map_smul,hz]

theorem Flat.value (hu : Flat φ u) (b : Entry u) (z : W H) :
    φ (h.restrict b z) = φ z := by
  rw [← liftDual_val,restrict_val,residual_apply,map_sub,liftDual_val]
  simp [section_apply,map_sum,map_smul,hu _]

theorem Flat.select (hu : Flat φ u) (b : Entry u) (hz : φ z = 1) :
    h.line (nonzero_of_value ((hu.value h b z).trans hz)) = b.point :=
  h.line_of_mem _ (h.restrict_mem _ _)


/-- Polynomial tests on the normalized relation detect necessary
conditions for a specialization of unmarked algebras. -/
theorem line_test {a : Classes H} (hz : φ z = 1)
    (hle : h.point (nonzero_of_value hz) ≤ a)
    {ι : Type} (X : ι → Dual ℂ (W H)) (p : MvPolynomial ι ℂ)
    (hp : ∀ (w : W H) (hw : φ w = 1), h.point (nonzero_of_value hw) = a →
      MvPolynomial.eval (fun i ↦ X i w) p = 0) :
    MvPolynomial.eval (fun i ↦ X i z) p = 0 := by
  obtain ⟨u,b,hb,hu⟩ := h.line_chart hz
  have hl : b.point ∈ closure (fiber a) := by
    rw [hb,mem_orbit_closure]
    exact hle
  have hr : h.restrict b z = z := by
    apply h.restrict_fix
    rw [hb,plane_line]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨q,hq⟩ := PolyOn.eval (x := chartCoords (u := u))
    (y := fun c i ↦ X i (h.restrict c z)) (fun i ↦ h.polynomial_restrict (X i) z) p
  rw [← hr]
  refine (hq b).trans ?_
  apply (closure_iff_chart (fiber a) b).mp hl q
  intro c hc
  refine (hq c).symm.trans ?_
  apply hp _ ((hu.value h c z).trans hz)
  unfold point
  rw [hu.select h c hz]
  exact hc

end TerminalGeometry.Terminal.Shape

end

end TerminalSlice

section PlaneCut

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

variable {Ω ι : Type} {c : Ω → ι → ℂ} {f : Ω → V → ℂ}

theorem poly_hess (h : ∀ x, PolyOn c (fun a ↦ f a x)) (x : V) :
    PolyOn c (fun a ↦ Hess (f a) x) := by
  simp only [Hess,div_eq_mul_inv]
  refine PolyOn.mul (PolyOn.det ?_) (.const _ _)
  intro i j
  exact (((((((h _).sub (h _)).sub (h _)).sub (h _)).add (h _)).add (h _)).add (h _))

theorem poly_pencil (h : ∀ x, PolyOn c (fun a ↦ f a x)) (s : ℂ) (x : V) :
    PolyOn c (fun a ↦ pencil (f a) s x) :=
  (h x).add ((PolyOn.const c s).mul (poly_hess h x))

theorem poly_I (h : ∀ x, PolyOn c (fun a ↦ f a x)) (x : V) :
    PolyOn c (fun a ↦ readI (f a) x) := by
  have p (s : ℂ) := poly_hess (poly_pencil h s) x
  simp only [readI,div_eq_mul_inv]
  exact (((p 2).sub (p (-2))).sub
    ((PolyOn.const c 8).mul ((p 1).sub (p (-1))))).mul (.const _ _)

theorem poly_J (h : ∀ x, PolyOn c (fun a ↦ f a x)) (x : V) :
    PolyOn c (fun a ↦ readJ (f a) x) := by
  have p (s : ℂ) := poly_hess (poly_pencil h s) x
  have q := poly_hess h x
  simp only [readJ,div_eq_mul_inv]
  exact ((((PolyOn.const c 2).mul (poly_I h x)).mul q).sub
    ((h x).mul (((p 1).add (p (-1))).sub ((PolyOn.const c 2).mul q)))).mul (.const _ _)

theorem specialize_poly {f : (V → ℂ) → ℂ} (hle : algebra v ≤ algebra u)
    (hp : PolyOn id f) (hf : ∀ F, Equivalent u.form F → f F = 0) : f v.form = 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp v.nonzero
  change v.form x ≠ 0 at hx
  let X := fun y : V ↦ sample (H := relH) (Conics.coords.symm y)
  have hz : ((v.form x)⁻¹ • X x) v.relation = 1 := by
    change (v.form x)⁻¹ * evaluate v.relation x = 1
    rw [v.eval_relation,inv_mul_cancel₀ hx]
  obtain ⟨p,hp⟩ := hp
  rw [← v.eval_relation,hp]
  apply relShape.line_test hz hle X p
  intro z hz h
  change MvPolynomial.eval (id (evaluate z)) p = 0
  rw [← hp]
  exact hf _ ((class_iff _ u).mp h).symm

theorem limit_cut (hle : algebra v ≤ algebra u) : Cut v.form u.key := by
  have ha (F) (h : Equivalent u.form F) : Cut F u.key := Vertex.cut h
  have h (x : V) : PolyOn (id : (V → ℂ) → V → ℂ) (fun f ↦ f x) := PolyOn.coord _ x
  rcases he : u.key with _|(_|t) <;> simp only [he,Cut] at ha ⊢
  · exact fun x ↦ ⟨specialize_poly hle (poly_I h x) (fun F hf ↦ (ha F hf x).1),
      specialize_poly hle (poly_J h x) (fun F hf ↦ (ha F hf x).2)⟩
  · exact fun x ↦ specialize_poly hle (poly_J h x) (fun F hf ↦ ha F hf x)
  intro x
  exact sub_eq_zero.mp (specialize_poly hle (((h x).mul ((poly_I h x).pow 3)).sub
    ((PolyOn.const _ t).mul ((poly_J h x).pow 2))) (fun F hf ↦ sub_eq_zero.mpr (ha F hf x)))

theorem specialization_key (hle : algebra v ≤ algebra u) : v.key = none ∨ v.key = u.key :=
  Vertex.specialize (limit_cut hle)

end TerminalGeometry.TernaryCubic

end

end PlaneCut

section TerminalCoordinates

/-!
# Polynomial coordinates on the slice of a single relation

Given one normalized projection with all marks killed by the
functional, a rank-one correction gives every other projection.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} (h : Shape H 1)

variable {u : Marks H} {φ : Dual ℂ (W H)}

/-- The marks lie in the kernel of the functional. The quotient
projection and functional together separate all vectors. -/
structure Base (φ : Dual ℂ (W H)) (b : Entry u) : Prop where
  flat : Flat φ u
  separates : ∀ x, b.q x = 0 → liftDual φ x = 0 → x = 0

theorem base {z : W H} (hz : φ z = 1) :
    ∃ (u : Marks H) (b : Entry u), Base φ b ∧ b.point = h.line (nonzero_of_value hz) := by
  obtain ⟨u,b,hb,hu⟩ := h.line_chart hz
  refine ⟨u,b,⟨hu,?_⟩,hb⟩
  intro x hx hd
  rw [b.norm.2,hb,h.line_mem] at hx
  obtain ⟨c,rfl⟩ := hx
  rw [map_smul,liftDual_val,hz,smul_eq_mul,mul_one] at hd
  rw [hd,zero_smul]

variable {b : Entry u} (hb : Base φ b)

def adjust (b : Entry u) (φ : Dual ℂ (W H)) (w : W H) : QuotMap H :=
  b.q - (liftDual φ).smulRight (b.q w.val)

theorem adjust_apply (w : W H) (x : Trunc H) :
    adjust b φ w x = b.q x - liftDual φ x • b.q w.val := rfl

include hb in
theorem adjusted {w : W H} (hw : φ w = 1) :
    Normalized (h.line (nonzero_of_value hw)) u (adjust b φ w) := by
  constructor
  · intro i
    rw [adjust_apply,hb.flat i,zero_smul,sub_zero,b.norm.1]
  intro x
  rw [adjust_apply,h.line_mem]
  constructor
  · intro he
    refine ⟨liftDual φ x,Eq.symm (sub_eq_zero.mp (hb.separates _ ?_ ?_))⟩
    · rw [map_sub,map_smul]
      exact he
    rw [map_sub,map_smul,liftDual_val,hw,smul_eq_mul,mul_one,sub_self]
  rintro ⟨c,rfl⟩
  rw [map_smul,map_smul,liftDual_val,hw,smul_eq_mul,mul_one,sub_self]

def insert (hb : Base φ b) {w : W H} (hw : φ w = 1) : Entry u :=
  ⟨_,_,h.adjusted hb hw⟩

theorem insert_coords {w : W H} (hw : φ w = 1) (j : ChartIndex H) :
    chartCoords (h.insert hb hw) j =
      chartCoords b j - liftDual φ (wordValue H j.1) * b.q w.val j.2 := rfl


def quotientDual (b : Entry u) (i : QuotIndex H) : Dual ℂ (W H) :=
  (LinearMap.proj i).comp (b.q.comp (W H).subtype)

theorem polynomial_insert {Ω ι : Type} {x : Ω → ι → ℂ} {w : Ω → W H}
    (hw : ∀ t, φ (w t) = 1) (hp : ∀ L : Dual ℂ (W H), PolyOn x (fun t ↦ L (w t)))
    (j : ChartIndex H) :
    PolyOn x (fun t ↦ chartCoords (h.insert hb (hw t)) j) := by
  exact (PolyOn.const _ (chartCoords b j)).sub
    ((PolyOn.const _ (liftDual φ (wordValue H j.1))).mul (hp (quotientDual b j.2)))

end TerminalGeometry.Terminal.Shape

end

end TerminalCoordinates

section TerminalFamilies

/-!
# Specialization of a polynomial family of normalized single relations

An orbit condition on a nonempty principal open set suffices. The
argument works over a whole affine parameter space.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} (h : Shape H 1)

variable {ι : Type}

theorem vanish {f g : (ι → ℂ) → ℂ} (hf : PolyOn id f) (hg : PolyOn id g)
    (hne : ∃ t, g t ≠ 0) (he : ∀ t, g t ≠ 0 → f t = 0) (t : ι → ℂ) : f t = 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨s,hs⟩ := hne
  have hn : q ≠ 0 := by
    intro e
    exact hs ((hq s).trans (by rw [e,map_zero]))
  have h : p * q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero,← id_eq x,← hp,← hq]
    by_cases h : g x = 0
    · exact mul_eq_zero_of_right _ h
    exact mul_eq_zero_of_left (he x h) _
  rw [hp,(mul_eq_zero.mp h).resolve_right hn,map_zero]

theorem line_family {φ : Dual ℂ (W H)} {a : Classes H}
    {w : (ι → ℂ) → W H} (hw : ∀ t, φ (w t) = 1)
    (hp : ∀ L : Dual ℂ (W H), PolyOn id (fun t ↦ L (w t)))
    {g : (ι → ℂ) → ℂ} (hg : PolyOn id g) (hne : ∃ t, g t ≠ 0)
    (he : ∀ t, g t ≠ 0 → h.point (nonzero_of_value (hw t)) = a) (s) :
    h.point (nonzero_of_value (hw s)) ≤ a := by
  obtain ⟨u,b,hb,_⟩ := h.base (hw s)
  let B := fun t ↦ h.insert hb (hw t)
  change classOf (B s).point ≤ a
  rw [← mem_orbit_closure,closure_iff_chart _ (B s)]
  intro p hz
  have hv := PolyOn.eval (x := id) (y := fun t ↦ chartCoords (B t))
    (h.polynomial_insert hb hw hp) p
  exact vanish hv hg hne (fun t hgt ↦ hz (B t) (he t hgt)) s

end TerminalGeometry.Terminal.Shape

end

end TerminalFamilies

section PlaneArcs

/-! Polynomial arcs of normalized cubic relations in the presentation space. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

def Curve (z : ℂ → W relH) : Prop :=
  ∀ L : Dual ℂ (W relH), PolyOn (id : (Unit → ℂ) → Unit → ℂ)
    (fun t ↦ L (z (t ())))

theorem arc (hz : Curve z) (h₀ : evaluate (z 0) = v.form)
    {φ : Dual ℂ (W relH)} (hφ : ∀ t, φ (z t) = 1)
    (he : ∀ t, t ≠ 0 → Equivalent u.form (evaluate (z t))) :
    algebra v ≤ algebra u := by
  have hne := fun t ↦ Shape.nonzero_of_value (hφ t)
  have hpt : relShape.point (hne 0) = algebra v := (class_iff _ _).mpr
    (by rw [h₀]; exact Equivalent.refl _)
  rw [← hpt]
  refine relShape.line_family (w := fun t : Unit → ℂ ↦ z (t ())) (fun t ↦ hφ _) hz
    (PolyOn.coord id ()) ⟨fun _ ↦ 1,one_ne_zero⟩ (fun t ht ↦ ?_) (fun _ ↦ 0)
  exact (class_iff _ _).mpr (he _ ht).symm

def evalAt (x : V) : Dual ℂ (W relH) := sample (H := relH) (Conics.coords.symm x)

theorem evalAt_eq (x : V) (p : W relH) : evalAt x p = evaluate p x := rfl

theorem arc_at (hz : Curve z) (h₀ : evaluate (z 0) = v.form) (x : V)
    (hx : ∀ t, evaluate (z t) x = 1)
    (he : ∀ t, t ≠ 0 → Equivalent u.form (evaluate (z t))) :
    algebra v ≤ algebra u :=
  arc hz h₀ (φ := evalAt x) hx he

def x2z : Dual ℂ (W relH) :=
  (1/2:ℂ) • (evalAt (1,0,1) + evalAt (-1,0,1)) - evalAt (0,0,1)

theorem x2z_apply (p : W relH) : x2z p =
    (evaluate p (1,0,1) + evaluate p (-1,0,1))/2 - evaluate p (0,0,1) := by
  simp only [x2z,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    evalAt_eq,smul_eq_mul]
  ring

theorem Curve.add {w : ℂ → W relH} (hz : Curve z) (hw : Curve w) :
    Curve (fun t ↦ z t + w t) := by
  intro L
  simp only [map_add]
  exact (hz L).add (hw L)

theorem Curve.times (hz : Curve z) : Curve (fun t ↦ t • z t) := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact (PolyOn.coord id ()).mul (hz L)

theorem Curve.const (p : W relH) : Curve (fun _ ↦ p) :=
  fun _ ↦ .const _ _

theorem Curve.term (p : W relH) (n : ℕ) : Curve (fun t ↦ t^n • p) := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact ((PolyOn.coord id ()).pow n).mul (.const _ _)

end TerminalGeometry.TernaryCubic

end

end PlaneArcs

section PlaneFrames

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

theorem affine_frame {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℂ) :
    InvertibleMap (fun v : V ↦ (a*v.1+c*v.2.2,b*v.2.1+d*v.2.2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff] at h ⊢
  obtain ⟨u,w,rfl⟩ := h
  simp [ha,hb] at u w
  exact ⟨u,w,rfl⟩

theorem factors_frame {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) :
    InvertibleMap (fun v : V ↦
      (a*v.1+b*v.2.1+c*v.2.2,a*v.1-b*v.2.1-c*v.2.2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff] at h ⊢
  obtain ⟨u,w,rfl⟩ := h
  exact ⟨(mul_eq_zero.mp (show a*x=0 by linear_combination u/2+w/2)).resolve_left ha,
    (mul_eq_zero.mp (show b*y=0 by linear_combination u/2-w/2)).resolve_left hb,rfl⟩

theorem cusp_frame {s : ℂ} (hs : s ≠ 0) :
    InvertibleMap (fun v : V ↦
      (v.2.2+s*v.1,-v.2.2-2*s*v.1/3,v.2.2-s^2*v.2.1/3)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h ⊢
  obtain ⟨u,v,w⟩ := h
  have hz : z = 0 := by linear_combination -2*u-3*v
  exact ⟨(mul_eq_zero.mp (show s*x=0 by linear_combination u-hz)).resolve_left hs,
    (mul_eq_zero.mp (show s^2*y=0 by linear_combination 3*hz-3*w)).resolve_left
      (pow_ne_zero 2 hs),hz⟩

end TerminalGeometry.TernaryCubic

end

end PlaneFrames

section PlaneLowArcs

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

theorem pure_le_double : algebra .pure ≤ algebra .double := by
  refine arc_at (z := fun t ↦ mon 2 2 2 + t • ((2 : ℂ) • mon 0 2 2) + t^2 • mon 0 0 2)
    (((Curve.const _).add (Curve.const _).times).add (Curve.term _ 2))
    ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (affine_frame ht one_ne_zero 1 0) one_ne_zero ?_
  intro x; simp [form,eval_add,eval_mon,components,eval_smul,weier]; ring

theorem double_le_concurrent : algebra .double ≤ algebra .concurrent := by
  refine arc (z := fun t ↦ mon 0 0 2 + t^2 • mon 2 2 2)
    ((Curve.const _).add (Curve.term _ 2)) ?_ (φ := x2z) ?_ ?_
  · ext x; simp only [eval_add,eval_mon,eval_smul]; simp [form,eval_mon,components,sq]
  · intro t; rw [x2z_apply]; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (diag one_ne_zero one_ne_zero ht) ht ?_
  intro x; simp [form,eval_add,eval_mon,components,eval_smul,weier]; ring

theorem concurrent_le_tangent : algebra .concurrent ≤ algebra .tangent := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 2 2 2 + t • mon 1 2 2)
    ((Curve.const _).add (Curve.const _).times) ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (affine_frame one_ne_zero ht 0 1) one_ne_zero ?_
  intro x; simp [form,eval_add,eval_mon,components,eval_smul,weier]; ring

theorem concurrent_le_triangle : algebra .concurrent ≤ algebra .triangle := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 2 2 2 +
    t • ((2:ℂ) • mon 1 2 2) + t^2 • mon 1 1 2)
    (((Curve.const _).add (Curve.const _).times).add (Curve.term _ 2)) ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (factors_frame one_ne_zero (mul_ne_zero Complex.I_ne_zero ht) Complex.I)
    one_ne_zero ?_
  intro x
  simp [form,eval_add,eval_mon,components,eval_smul,weier]
  linear_combination -(t*x.2.1+x.2.2)^2*x.2.2*Complex.I_sq

end TerminalGeometry.TernaryCubic

end

end PlaneLowArcs

section PlaneHighArcs

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

theorem tangent_le_cusp : algebra .tangent ≤ algebra .cusp := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 1 2 2 +
    t • ((2:ℂ) • mon 0 1 2 + (8/9:ℂ) • mon 0 0 0) + t^2 • mon 0 0 1)
    (((Curve.const _).add (Curve.const _).times).add (Curve.term _ 2))
    ?_ (0,1,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp only [eval_add,eval_smul,eval_mon]; simp [components]
  intro t ht
  refine via (cusp_frame ht) (show -t^2/3 ≠ 0 from
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht)) (by norm_num)) ?_
  intro x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem tangent_le_secant : algebra .tangent ≤ algebra .secant := by
  refine arc (z := fun t ↦ mon 0 0 2 + mon 1 2 2 + t^2 • ((-1:ℂ) • mon 1 1 2))
    ((Curve.const _).add (Curve.term _ 2)) ?_ (φ := x2z) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; rw [x2z_apply]; simp only [eval_add,eval_smul,eval_mon]; simp [components]
  intro t ht
  have hn : (2:ℂ) ≠ 0 := by norm_num
  refine via (factors_frame (mul_ne_zero hn ht) (mul_ne_zero hn (pow_ne_zero 2 ht)) (-1))
    (mul_ne_zero (show (4:ℂ) ≠ 0 by norm_num) (pow_ne_zero 2 ht)) ?_
  intro x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem triangle_le_secant : algebra .triangle ≤ algebra .secant := by
  refine arc (z := fun t ↦ mon 0 1 2 + t^2 • mon 2 2 2)
    ((Curve.const _).add (Curve.term _ 2)) ?_
    (φ := evalAt (1,1,1) - evalAt (0,0,1)) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
  · intro t
    rw [LinearMap.sub_apply,evalAt_eq,evalAt_eq]
    simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]
  intro t ht
  refine via (diag one_ne_zero one_ne_zero ht) ht ?_
  intro x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem cusp_le_regular (r : Option ℂ) : algebra .cusp ≤ algebra (.regular r) := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 1 1 1 +
    t^4 • (A r • mon 1 2 2) + t^6 • (B r • mon 2 2 2))
    (((Curve.const _).add (Curve.term _ 4)).add (Curve.term _ 6)) ?_ (0,1,0) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components,weier]
    ring
  · intro t; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]
  intro t ht
  have he := weighted (A r) (B r) ht
  convert he using 1
  ext x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem secant_le_node : algebra .secant ≤ algebra node := by
  refine arc_at (z := fun t ↦ mon 0 1 2 + mon 2 2 2 + t^3 • mon 1 1 1)
    ((Curve.const _).add (Curve.term _ 3)) ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]
  intro t ht
  apply node_equiv.symm.trans
  refine via (diag (inv_ne_zero ht) ht one_ne_zero) one_ne_zero ?_
  intro x
  simp [crossing,eval_add,eval_smul,eval_mon,components]
  field_simp
  ring

end TerminalGeometry.TernaryCubic

end

end PlaneHighArcs

section PlaneOrbitRanks

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Vertex
variable {u v w : Vertex}

def rank : Vertex → ℕ
  | .pure => 2
  | .double => 4
  | .concurrent => 5
  | .triangle | .tangent => 6
  | .secant | .cusp => 7
  | .regular _ => 8

def level : Vertex → ℕ
  | .pure => 0
  | .double => 1
  | .concurrent => 2
  | .triangle | .tangent => 3
  | .secant | .cusp => 4
  | .regular _ => 5

theorem jump (h : algebra v ≤ algebra u) (hn : v ≠ u) :
    fiberDimension (algebra v) < fiberDimension (algebra u) :=
  fiberDimension_strictMono relH (lt_of_le_of_ne h (algebra_injective.ne hn))

theorem along (t : Option ℂ) :
    fiberDimension (algebra .concurrent) = 5 ∧
    fiberDimension (algebra .tangent) = 6 ∧
    fiberDimension (algebra .cusp) = 7 ∧
    fiberDimension (algebra (.regular t)) = 8 := by
  have h₁ := jump double_le_concurrent (by simp)
  have h₂ := jump concurrent_le_tangent (by simp)
  have h₃ := jump tangent_le_cusp (by simp)
  have h₄ := jump (cusp_le_regular t) (by simp)
  have hu : fiberDimension (algebra (.regular t)) ≤ 8 := relShape.projective_bound _
  have := dim_double
  omega

theorem dim_secant : fiberDimension (algebra .secant) = 7 := by
  have h₁ := jump triangle_le_secant (by simp)
  have h₂ := jump secant_le_node (by simp [node])
  have hu : fiberDimension (algebra node) ≤ 8 := relShape.projective_bound _
  have := dim_triangle
  omega

theorem dimensions (v : Vertex) : fiberDimension (algebra v) = rank v := by
  cases v with
  | pure => exact dim_pure
  | double => exact dim_double
  | concurrent => exact (along none).1
  | triangle => exact dim_triangle
  | tangent => exact (along none).2.1
  | secant => exact dim_secant
  | cusp => exact (along none).2.2.1
  | regular t => exact (along t).2.2.2

theorem output_dimensions (v : Vertex) : fiberDimension (outputs v) = rank v :=
  (polarPair.fiber_eq _).trans (dimensions v)

theorem law_dimensions (v : Vertex) :
    orbitDimension (algebra v) = 270 + rank v ∧ derivations (algebra v) = 54 - rank v ∧
    orbitDimension (outputs v) = 70 + rank v ∧ derivations (outputs v) = 30 - rank v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have hf := Calculator.dimensionData_spec _ (output_dimensions v)
  have hr : rank v ≤ 8 := by cases v <;> simp [rank]
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    show radicalDim relH = 18 by rfl,show embDim relH = 3 by rfl,
    show radicalDim outH = 10 by rfl,show embDim outH = 3 by rfl] at he hf
  omega

theorem rank_lt : rank v < rank u ↔ level v < level u := by
  cases v <;> cases u <;> simp [rank,level]

theorem necessary (h : algebra v ≤ algebra u) (hne : v ≠ u) :
    level v < level u ∧ (v.key = none ∨ v.key = u.key) := by
  have he := jump h hne
  rw [dimensions,dimensions,rank_lt] at he
  exact ⟨he,specialization_key h⟩

end TerminalGeometry.TernaryCubic

end

end PlaneOrbitRanks

section PlaneReach

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Vertex
variable {u v w : Vertex}

def Edge (u v : Vertex) : Prop :=
  level v + 1 = level u ∧ (v.key = none ∨ v.key = u.key)

theorem edge_list :
    Edge u v ↔
    (v = .pure ∧ u = .double) ∨
    (v = .double ∧ u = .concurrent) ∨
    (v = .concurrent ∧ (u = .triangle ∨ u = .tangent)) ∨
    (v = .triangle ∧ u = .secant) ∨
    (v = .tangent ∧ (u = .secant ∨ u = .cusp)) ∨
    (v = .cusp ∧ ∃ t, u = .regular t) ∨
    (v = .secant ∧ u = node) := by
  cases u <;> cases v <;> simp [Edge,level,key,node,nodal,eq_comm]

theorem Edge.move (h : Edge u v) : algebra v ≤ algebra u := by
  rcases edge_list.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,t,rfl⟩ | ⟨rfl,rfl⟩
  · exact pure_le_double
  · exact double_le_concurrent
  · exact concurrent_le_triangle
  · exact concurrent_le_tangent
  · exact triangle_le_secant
  · exact tangent_le_secant
  · exact tangent_le_cusp
  · exact cusp_le_regular t
  exact secant_le_node

theorem interpolate (h : level v + 1 < level u) :
    ∃ w : Vertex, level w = level v + 1 ∧ w.key = v.key := by
  have hu : level u ≤ 5 := by cases u <;> simp [level]
  have hv : level v < 4 := by omega
  cases v with
  | pure => exact ⟨.double,rfl,rfl⟩
  | double => exact ⟨.concurrent,rfl,rfl⟩
  | concurrent => exact ⟨.tangent,rfl,rfl⟩
  | triangle => exact ⟨.secant,rfl,rfl⟩
  | tangent => exact ⟨.cusp,rfl,rfl⟩
  | _ => simp [level] at hv

theorem reach {u v : Vertex} (h : level v < level u) (hk : v.key = none ∨ v.key = u.key) :
    algebra v ≤ algebra u := by
  by_cases he : level v+1 = level u
  · exact Edge.move ⟨he,hk⟩
  obtain ⟨w,hw,hk'⟩ := interpolate (show level v + 1 < level u by omega)
  exact (Edge.move (u := w) (v := v) ⟨hw.symm,.inr hk'.symm⟩).trans
    (reach (v := w) (by omega) (by rwa [hk']))
termination_by level u - level v
decreasing_by omega

end TerminalGeometry.TernaryCubic

end

end PlaneReach

section PlaneOrder

/-!
# The specialization order of both plane cubic profiles

The smaller class is the more special one. Levels and the projective
invariant suffice for comparisons of distinct vertices.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Vertex
variable {u v w : Vertex}

def Below (v u : Vertex) : Prop :=
  v = u ∨ level v < level u ∧ (v.key = none ∨ v.key = u.key)

theorem compare_iff : algebra v ≤ algebra u ↔ Below v u := by
  constructor
  · intro h
    by_cases he : v = u
    · exact .inl he
    exact .inr (necessary h he)
  rintro (rfl|⟨h,hk⟩)
  · exact le_rfl
  exact reach h hk

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := Or.inl rfl
  le_antisymm _ _ h g := algebra_injective (le_antisymm (compare_iff.mpr h) (compare_iff.mpr g))
  le_trans _ _ _ h g := compare_iff.mp ((compare_iff.mpr h).trans (compare_iff.mpr g))

theorem below_iff :
    v ≤ u ↔ v = u ∨ level v < level u ∧ (v.key = none ∨ v.key = u.key) := Iff.rfl

theorem strict_iff : v < u ↔ level v < level u ∧ (v.key = none ∨ v.key = u.key) := by
  constructor
  · intro h; exact (below_iff.mp h.le).resolve_left h.ne
  intro h
  exact lt_of_le_of_ne (.inr h) (fun e ↦ h.1.ne (congrArg _ e))

theorem edge_iff : Edge u v ↔ v ⋖ u := by
  constructor
  · rintro ⟨he,hk⟩
    refine ⟨strict_iff.mpr ⟨by omega,hk⟩,?_⟩
    intro x hv hx
    have := (strict_iff.mp hv).1
    have := (strict_iff.mp hx).1
    omega
  rintro ⟨hv,hn⟩
  obtain ⟨h,hk⟩ := strict_iff.mp hv
  refine ⟨?_,hk⟩
  by_contra he
  obtain ⟨w,hw,hk'⟩ := interpolate (show level v + 1 < level u by omega)
  exact hn (c := w) (strict_iff.mpr ⟨by omega,.inr hk'.symm⟩)
    (strict_iff.mpr ⟨by omega,by rwa [hk']⟩)

def diagram : Vertex ≃o Classes relH where
  toEquiv := classes
  map_rel_iff' := compare_iff

def dualDiagram : Vertex ≃o Classes outH := diagram.trans polarPair.orderIso

theorem covers : Arrow (diagram u) (diagram v) ↔ Edge u v :=
  (apply_covBy_apply_iff diagram).trans edge_iff.symm

theorem dual_covers : Arrow (dualDiagram u) (dualDiagram v) ↔ Edge u v :=
  (apply_covBy_apply_iff dualDiagram).trans edge_iff.symm

end TerminalGeometry.TernaryCubic

end

end PlaneOrder
