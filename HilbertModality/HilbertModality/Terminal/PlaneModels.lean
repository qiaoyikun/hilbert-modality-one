import HilbertModality.Terminal.Consequences
import HilbertModality.Terminal.PlaneOrder
import HilbertModality.Terminal.SignedFields

section FixedRelations

/-!
# Extracting fixed relations from a word chart

The residual of each word, after subtracting its coordinates in the
quotient basis, is fixed. Select a basis from these residuals.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

open TerminalGeometry.Terminal

variable {p : Space H} {k : Subfield ℂ}

theorem truncAut_cancel (x : Trunc H) : truncAut σ.symm H (truncAut σ H x) = x := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncAut_mk,truncAut_mk]
  exact congrArg _ ((polyAut σ _).symm_apply_apply f)

def FixedRelations (k : Subfield ℂ) (p : Space H) :=
  ∃ B : Basis (Fin (finrank ℂ (plain p.J))) ℂ (plain p.J),
    ∀ τ, Fixes k ∅ τ → ∀ i, truncAut τ H (B i).val = (B i).val

theorem StableOver.basis (hp : StableOver k p) : FixedRelations k p := by
  obtain ⟨_,w,_,_,hq⟩ := word_chart (p := p) rfl
  let a : Entry (wordValue H ∘ w) := ⟨p,_,hq⟩
  let r : Trunc H →ₗ[ℂ] plain p.J := (residual a).codRestrict _ (residual_mem a)
  have hs : Function.Surjective r := fun x ↦ ⟨x.val,Subtype.ext (residual_fix a x.property)⟩
  have ht : Submodule.span ℂ (Set.range (r ∘ wordValue H)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,wordValue_span,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hs
  obtain ⟨j,B,hB⟩ := select_basis _ ht rfl
  refine ⟨B,fun τ hτ i ↦ ?_⟩
  rw [hB]
  change truncAut τ H (residual a (wordValue H (j i))) = residual a (wordValue H (j i))
  rw [residual_apply,map_sub,truncAut_word,section_apply,map_sum]
  apply congrArg (_ - ·)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hq' : a.q (wordValue H (j i)) l ∈ k := hq.stable_iff.mp hp ⟨(j i,l),rfl⟩
  rw [truncAut_smul,hτ.1 _ hq',Function.comp_apply,truncAut_word]

theorem FixedRelations.stable (h : FixedRelations k p) : StableOver k p := by
  obtain ⟨B,hB⟩ := h
  have hm (τ) (hτ : Fixes k ∅ τ) (x : Trunc H) (hx : x ∈ p.J) : truncAut τ H x ∈ p.J := by
    let z : plain p.J := ⟨x,hx⟩
    have he : (∑ i, B.repr z i • (B i).val) = x := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using
        congrArg (plain p.J).subtype (B.sum_repr z)
    rw [← he,map_sum]
    apply (plain p.J).sum_mem
    intro i _
    rw [truncAut_smul,hB τ hτ]
    exact (plain p.J).smul_mem _ (B i).property
  intro τ hτ
  apply (point_fixed_iff τ p).mpr
  intro x
  refine ⟨fun hx ↦ ?_,hm τ hτ x⟩
  simpa only [truncAut_cancel] using hm τ.symm hτ.symm _ hx

theorem stable_iff_fixed_relations : StableOver k p ↔ FixedRelations k p :=
  ⟨StableOver.basis,FixedRelations.stable⟩

theorem form_iff_fixed_relations {a : Classes H} :
    Descent.HasForm k a ↔ ∃ p : Space H, classOf p = a ∧ FixedRelations k p := by
  simp only [form_iff_stable,stable_iff_fixed_relations]

end TerminalGeometry.Presentation

end

end FixedRelations

section TerminalFixedLine

/-!
# A rational ideal line always has a rational generator

Field-of-definition criterion for the single relation in any number
of variables. Here rational means fixed over the given subfield.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} (h : Shape H 1) {a : Classes H} {k : Subfield ℂ}

theorem fixed_generator (ha : Descent.HasForm k a) :
    ∃ (z : W H) (hz : z ≠ 0), h.point hz = a ∧
      ∀ σ, Fixes k ∅ σ → topTwist σ H z = z := by
  obtain ⟨p,he,B,hB⟩ := form_iff_fixed_relations.mp ha
  obtain ⟨hl,hd⟩ := h.subspace p.mem
  let i : Fin (finrank ℂ (plain p.J)) := ⟨0,by omega⟩
  let z : W H := ⟨(B i).val,hl (B i).property⟩
  have hz : z ≠ 0 := fun h ↦ B.ne_zero i (Subtype.ext (congrArg (fun v : W H ↦ v.val) h))
  refine ⟨z,hz,?_,fun σ hσ ↦ Subtype.ext (hB σ hσ i)⟩
  rw [point,h.line_of_mem hz (show z ∈ plane p from (B i).property),he]

theorem form_of_generator {z : W H} (hz : z ≠ 0)
    (hf : ∀ σ, Fixes k ∅ σ → topTwist σ H z = z) : Descent.HasForm k (h.point hz) := by
  apply form_of_stable (p := h.line hz) rfl
  intro σ hσ
  refine (h.line_of_mem hz ?_).symm
  have hu := (twist_plane σ (h.line hz) z).mpr (by
    rw [plane_line]
    exact Submodule.mem_span_singleton_self z)
  rwa [hf σ hσ] at hu

theorem form_iff_generator (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm k a ↔ ∃ (z : W H) (hz : z ≠ 0), h.point hz = a ∧
      ∀ σ, Fixes k ∅ σ → topTwist σ H z = z := by
  refine ⟨h.fixed_generator,?_⟩
  rintro ⟨z,hz,rfl,hf⟩
  exact h.form_of_generator hz hf

end TerminalGeometry.Terminal.Shape

end

end TerminalFixedLine

section TerminalDescent

/-!
# The annihilator correspondence respects every field of definition

Invariance of one ideal, as opposed to invariance of its orbit, makes
the argument work also over nonclosed subfields of the complex numbers.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

variable {k : Subfield ℂ} {p : Space H} {a : Classes H}

theorem opposite_stable (hp : StableOver k p) : StableOver k (h.opposite p) := by
  intro σ hσ
  rw [← h.twist_opposite,hp σ hσ]

theorem dual_form (ha : Descent.HasForm k a) : Descent.HasForm k (h.dual a) := by
  obtain ⟨p,rfl,hp⟩ := stable_of_form ha
  exact form_of_stable (h.dual_class p).symm (h.opposite_stable hp)

theorem dual_form_iff (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm k (h.dual a) ↔ Descent.HasForm k a :=
  ⟨fun ha ↦ by simpa only [h.dual_dual] using h.flip.dual_form ha,h.dual_form⟩

def formsOrderIso (k : Subfield ℂ) :
    {a : Classes H // Descent.HasForm k a} ≃o {b : Classes K // Descent.HasForm k b} where
  toEquiv := Equiv.subtypeEquiv h.dualEquiv (fun a ↦ (h.dual_form_iff k a).symm)
  map_rel_iff' := by
    intro a b
    exact h.dual_le a.val b.val

end TerminalGeometry.Terminal.Paired

end

end TerminalDescent

section PlaneCommon

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Vertex
variable {u v w : Vertex}

open CofiniteDiagram

theorem maximal_iff (v : Vertex) : IsMax v ↔ ∃ t, v = regular t := by
  constructor
  · intro h
    by_cases hm : ∃ t, v = regular t
    · exact hm
    exfalso
    apply h.not_lt (b := node)
    cases v <;> simp_all [strict_iff,level,key,node,nodal]
  rintro ⟨t,rfl⟩
  apply isMax_iff_forall_not_lt.mpr
  intro w
  cases w <;> simp [strict_iff,level]

theorem common_iff_key (v : Vertex) : v ∈ common Vertex ↔ v.key = none := by
  constructor
  · intro h
    by_contra hn
    have ht : Set.Ioi v ⊆ {secant,node} := by
      intro w hw
      rw [Set.mem_Ioi,strict_iff] at hw
      have hh := hw.2.resolve_left hn
      have hl := hw.1
      cases v <;> cases w <;> simp_all [level,key,node,nodal,eq_comm]
    exact h ((Set.finite_singleton _).insert _ |>.subset ht)
  intro h
  refine Set.Infinite.mono (s := Set.range regular) ?_
    ((Set.infinite_range_iff (fun _ _ e ↦ regular.inj e)).mpr inferInstance)
  rintro _ ⟨t,rfl⟩
  rw [Set.mem_Ioi,strict_iff]
  refine ⟨?_,.inl h⟩
  cases v <;> simp_all [level,key]

theorem common_list :
    common Vertex = {Vertex.pure,double,concurrent,tangent,cusp} := by
  ext v
  rw [common_iff_key]
  cases v <;> simp [key]

theorem typical_iff_smooth (v : Vertex) : v ∈ typical Vertex ↔ Smooth v.form := by
  rw [smooth_iff]
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (maximal_iff v).mp h.1
    refine ⟨t,rfl,?_⟩
    rintro rfl
    have he : secant < regular nodal := strict_iff.mpr ⟨by decide,.inr rfl⟩
    have hx := (common_iff_key _).mp ((common_iff h).mp he)
    contradiction
  rintro ⟨t,rfl,ht⟩
  refine ⟨(maximal_iff _).mpr ⟨t,rfl⟩,Set.ext fun b ↦ ?_⟩
  rw [common_iff_key]
  change b < regular t ↔ b.key = none
  rw [strict_iff]
  cases b <;> simp [level,key,Ne.symm ht]

end TerminalGeometry.TernaryCubic

end

end PlaneCommon

section PlanePanel

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Vertex
variable {u v w : Vertex}

open CofiniteDiagram


structure Panel (H : HF) where
  labels : Vertex ≃o Classes H
  ambient : embDim H = 3
  size : ℕ
  terminal : Shape H size
  one : size * lastSize H = embDim H ^ 2
  dim (v : Vertex) : fiberDimension (labels v) = rank v

def relationsPanel : Panel relH := ⟨diagram,rfl,1,relShape,rfl,dimensions⟩
def outputsPanel : Panel outH := ⟨dualDiagram,rfl,9,polarPair.right,rfl,output_dimensions⟩

variable {H : HF} (P : Panel H) {S : Set (Classes H)}

theorem Panel.typical_iff (v : Vertex) :
    P.labels v ∈ typical (Classes H) ↔ Smooth v.form :=
  (typical_map P.labels _).trans (typical_iff_smooth v)

theorem Panel.eight : (Shape.regular H)ᶜ = P.labels '' (singularSet : Set Vertex) := by
  ext a
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  have h : P.labels v ∈ typical (Classes H) → P.labels v ∈ topLevel H := by
    intro hv
    obtain ⟨t,rfl,_⟩ := (smooth_iff v).mp ((P.typical_iff v).mp hv)
    apply (le_maxFiber _).antisymm
    rw [P.dim]
    have hmax := P.terminal.maximum_le.trans (min_le_right _ _)
    rw [P.ambient] at hmax
    exact hmax
  rw [Set.mem_compl_iff,Shape.regular,Set.mem_inter_iff,and_iff_left_of_imp h]
  simp [P.typical_iff,mem_singularSet]

theorem Panel.count (P : Panel H) : (Shape.regular H)ᶜ.ncard = 8 := by
  rw [P.eight,Set.ncard_image_of_injective _ P.labels.injective]
  simpa using singularSet_card

end TerminalGeometry.TernaryCubic

end

end PlanePanel

section PlaneConjugation

/-! Coefficient conjugation preserves each fixed label and acts on the parameter. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Parameters Descent

open scoped Classical
attribute [local instance] RingHomInvPair.of_ringEquiv

variable (σ : ℂ ≃+* ℂ) (v : Vertex)

theorem mon_val (i j k : Fin 3) :
    (mon i j k).val = truncVar relH i * truncVar relH j * truncVar relH k := by
  change proj relH (∏ l : Fin 3, linearForm (![basisVector i,basisVector j,basisVector k] l)) = _
  simp [Fin.prod_univ_three,Flow.unit_letter,mul_assoc]
  rfl

theorem twist_mon (i j k : Fin 3) : topTwist σ relH (mon i j k) = mon i j k := by
  apply Subtype.ext
  rw [topTwist_val,mon_val,map_mul,map_mul,truncAut_var,truncAut_var,truncAut_var]

def conjugate : Vertex → Vertex
  | .regular t => .regular (t.map σ)
  | a => a

def Vertex.value : Vertex → ℂ
  | .regular (some t) => t
  | _ => 0

theorem conjugate_iff : conjugate σ v = v ↔ σ v.value = v.value := by
  cases v with
  | regular t => cases t <;> simp [conjugate,Vertex.value]
  | _ => simp [conjugate,Vertex.value]

theorem twist_add {H : HF} (x y : W H) :
    topTwist σ H (x+y) = topTwist σ H x + topTwist σ H y :=
  Subtype.ext (map_add (truncAut σ H) x.val y.val)

theorem twist_smul {H : HF} (t : ℂ) (x : W H) :
    topTwist σ H (t • x) = σ t • topTwist σ H x := LinearEquiv.map_smulₛₗ _ _ _

theorem relation_conjugate : topTwist σ relH v.relation = (conjugate σ v).relation := by
  have ha (t : Option ℂ) : A (t.map σ) = σ (A t) := by cases t <;> simp [A]
  have hb (t : Option ℂ) : B (t.map σ) = σ (B t) := by
    cases t with
    | none => simp [B]
    | some t => by_cases ht : t = 0 <;> simp [B,ht]
  cases v <;> simp only [Vertex.relation,twist_add,twist_smul,twist_mon,
    conjugate,ha,hb]

theorem twist_class : twistOrder σ relH (diagram v) = diagram (conjugate σ v) := by
  change twistOrder σ relH (classOf (relShape.line v.ne_zero)) =
    classOf (relShape.line (conjugate σ v).ne_zero)
  rw [← classOf_twist]
  apply congrArg classOf
  symm
  refine relShape.line_of_mem _ ?_
  rw [← relation_conjugate,twist_plane,relShape.plane_line]
  exact Submodule.mem_span_singleton_self _

theorem twist_output : twistOrder σ outH (dualDiagram v) = dualDiagram (conjugate σ v) :=
  (polarPair.dual_twist σ (diagram v)).symm.trans (congrArg polarPair.dual (twist_class σ v))

end TerminalGeometry.TernaryCubic

end

end PlaneConjugation

section PlaneFields

/-! Fields of definition and exact parameter counts on both cubic diagrams. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic

open Parameters Descent

variable (k : Subfield ℂ) (v : Vertex)

theorem invariant : ScalarInvariant (diagram v) v.value := by
  intro σ
  rw [twist_class,diagram.injective.eq_iff,conjugate_iff]

theorem output_invariant : ScalarInvariant (dualDiagram v) v.value := by
  intro σ
  rw [twist_output,dualDiagram.injective.eq_iff,conjugate_iff]

theorem hasForm_iff : HasForm k (diagram v) ↔ v.value ∈ k := by
  refine ⟨fun h ↦ moduliField_le_of_form le_rfl h ((invariant v).mem k),fun hv ↦ ?_⟩
  apply relShape.form_of_generator v.ne_zero
  intro σ hσ
  rw [relation_conjugate,(conjugate_iff σ v).mpr (hσ.1 _ hv)]

theorem output_form : HasForm k (dualDiagram v) ↔ v.value ∈ k :=
  (polarPair.dual_form_iff k (diagram v)).trans (hasForm_iff k v)

theorem field_of_moduli :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield ∧
    moduliField k (dualDiagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  ⟨(invariant v).moduli k,(output_invariant v).moduli k⟩

theorem definition_fields :
    HasForm (moduliField k (diagram v)) (diagram v) ∧
    HasForm (moduliField k (dualDiagram v)) (dualDiagram v) :=
  ⟨(hasForm_iff _ v).mpr ((invariant v).mem k),
    (output_form _ v).mpr ((output_invariant v).mem k)⟩

theorem integral :
    (HasForm ℤ (diagram v) ↔ ∃ t : ℚ, v.value = t) ∧
    (HasForm ℤ (dualDiagram v) ↔ ∃ t : ℚ, v.value = t) := by
  rw [integral_iff_rational,integral_iff_rational,rational_iff_primeField,
    rational_iff_primeField,hasForm_iff,output_form,and_self]
  exact exists_congr fun _ ↦ eq_comm

theorem one_parameter :
    (count k (diagram v) = 1 ↔ Transcendental k v.value) ∧
    (count k (dualDiagram v) = 1 ↔ Transcendental k v.value) :=
  ⟨(invariant v).transcendental k,(output_invariant v).transcendental k⟩

theorem zero_parameters :
    (count k (diagram v) = 0 ↔ IsAlgebraic k v.value) ∧
    (count k (dualDiagram v) = 0 ↔ IsAlgebraic k v.value) :=
  ⟨(invariant v).algebraic k,(output_invariant v).algebraic k⟩

theorem singular_integral (hs : ¬ Smooth v.form) :
    HasForm ℤ (diagram v) ∧ HasForm ℤ (dualDiagram v) := by
  rw [(integral v).1,(integral v).2,and_self]
  cases v with
  | regular t =>
    have he : t = nodal := by
      by_contra hn
      exact hs (regular_smooth hn)
    exact ⟨-27/4,by norm_num [he,nodal,Vertex.value]⟩
  | _ => exact ⟨0,(Rat.cast_zero).symm⟩

end TerminalGeometry.TernaryCubic

end

end PlaneFields
