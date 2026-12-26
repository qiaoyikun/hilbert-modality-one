import HilbertModality.Terminal.Duality
import HilbertModality.Terminal.LawSpace
import HilbertModality.Union

section TerminalPullback

/-!
# Pulling back a terminal ideal along a map of the last layer

Extending by the identity suffices for linear quotient charts.
There is no need for the extension to respect multiplication.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {r : ℕ}
namespace Shape

variable (h : Shape H r)
include h

theorem prolong_mem {a b : Space H} {T : W H →ₗ[ℂ] W H}
    (he : ∀ z, z ∈ plane b ↔ T z ∈ plane a) (x : Trunc H) :
    prolong T x ∈ a.J ↔ x ∈ b.J := by
  have hm (hx : x ∈ W H) : prolong T x ∈ a.J ↔ x ∈ b.J := by
    let z : W H := ⟨x,hx⟩
    change prolong T z.val ∈ a.J ↔ z.val ∈ b.J
    rw [prolong_val]
    exact (he z).symm
  constructor
  · intro hx
    have hy := (h.subspace a.mem).1 hx
    rw [prolong_apply] at hy
    exact (hm (((W H).add_mem_iff_left (Submodule.coe_mem _)).mp hy)).mp hx
  intro hx
  exact (hm ((h.subspace b.mem).1 hx)).mpr hx

theorem aug_prolong (T : W H →ₗ[ℂ] W H) (x : Trunc H) :
    aug H (prolong T x) = aug H x := by
  have hz (z : W H) : aug H z.val = 0 :=
    (aug_zero_iff _ _).mpr (Ideal.pow_le_self (by have := h.degree; omega : lastDegree H ≠ 0)
      z.property)
  rw [prolong_apply,map_add,hz,add_zero]

theorem pullback_kernel {a b : Space H} {T : W H →ₗ[ℂ] W H}
    (he : ∀ z, z ∈ plane b ↔ T z ∈ plane a)
    {L : BottomMap H} (hk : ∀ x, wide H L x = 0 ↔ x ∈ a.J) (x : Trunc H) :
    wide H (L.comp (prolong T)) x = 0 ↔ x ∈ b.J := by
  have hw : wide H (L.comp (prolong T)) x = wide H L (prolong T x) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [wide_zero,wide_zero,h.aug_prolong]
    | succ j => rfl
  rw [hw,hk,h.prolong_mem he]

end Shape

end TerminalGeometry.Terminal

end

end TerminalPullback

section TerminalProjections

/-!
# Projections associated to normalized marks

The projection onto the ideal along the span of the marks has a
fixed kernel throughout the chart.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {u : Marks H} {r : ℕ}

def sectionMap (u : Marks H) : Vec (radicalDim H + 1) →ₗ[ℂ] Trunc H :=
  (Pi.basisFun ℂ _).constr ℂ u

theorem section_basis (u : Marks H) (i) : sectionMap u (basisVector i) = u i := by
  rw [show basisVector i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm]
  exact Basis.constr_basis _ _ _ _

theorem section_apply (u : Marks H) (x) : sectionMap u x = ∑ i, x i • u i := by
  conv_lhs => rw [← expand x]
  simp [section_basis]

theorem on_section (a : Entry u) (x) : a.q (sectionMap u x) = x := by
  rw [section_apply]
  simp only [map_sum,map_smul,a.norm.1,expand]

def residual (a : Entry u) : Trunc H →ₗ[ℂ] Trunc H :=
  LinearMap.id - (sectionMap u).comp a.q

theorem residual_apply (a : Entry u) (z) :
    residual a z = z - sectionMap u (a.q z) := rfl

theorem residual_mem (a : Entry u) (z) : residual a z ∈ a.point.J := by
  rw [← a.norm.2,residual_apply,map_sub,on_section,sub_self]

theorem residual_fix (a : Entry u) {z} (hz : z ∈ a.point.J) : residual a z = z := by
  rw [residual_apply,(a.norm.2 _).mpr hz,map_zero,sub_zero]

theorem residual_mul (a b : Entry u) (z) :
    residual a (residual b z) = residual a z := by
  rw [residual_apply b,map_sub,residual_apply a (sectionMap u _),on_section,sub_self,sub_zero]

theorem quotient_identity (a b : Entry u) (z) :
    b.q z = a.q z - a.q (residual b (residual a z)) := by
  rw [residual_mul,residual_apply,map_sub,on_section]
  abel

namespace Shape
variable (h : Shape H r)

def restrict (a : Entry u) : W H →ₗ[ℂ] W H :=
  (residual a).restrict fun z _ ↦ (h.subspace a.point.mem).1 (residual_mem a z)

theorem restrict_val (a : Entry u) (z : W H) :
    (h.restrict a z).val = residual a z.val := rfl

theorem restrict_mem (a : Entry u) (z) : h.restrict a z ∈ plane a.point :=
  residual_mem a _

theorem restrict_fix (a : Entry u) {z} (hz : z ∈ plane a.point) : h.restrict a z = z :=
  Subtype.ext (residual_fix a hz)

theorem restrict_mul (a b : Entry u) (z) : h.restrict a (h.restrict b z) = h.restrict a z :=
  Subtype.ext (residual_mul a b z.val)

end Shape

end TerminalGeometry.Terminal

end

end TerminalProjections

section TerminalGraph

/-!
# Graphs of maps from one terminal plane to its complement
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H} (a : Entry u)

abbrev Complement := ↥(LinearMap.ker (h.restrict a))
abbrev Parameter := ↥(plane a.point) →ₗ[ℂ] h.Complement a

include h in
theorem exists_space : Nonempty (Space H) := by
  have := finiteDimensional_trunc H
  have hl : r ≤ finrank ℂ (W H) := by rw [h.size]; omega
  let e := Fin.castLEEmb hl
  have hi := (finBasis ℂ (W H)).linearIndependent.comp e e.injective
  exact ⟨h.present _ ((finrank_span_eq_card hi).trans (Fintype.card_fin r))⟩

theorem restrict_range : LinearMap.range (h.restrict a) = plane a.point := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact h.restrict_mem a x
  exact fun x hx ↦ ⟨x,h.restrict_fix a hx⟩

theorem complement_dim : finrank ℂ (h.Complement a) = lastSize H := by
  have := finiteDimensional_trunc H
  have he := (h.restrict a).finrank_range_add_finrank_ker
  rw [h.restrict_range,h.plane_dim,h.size,add_comm (lastSize H)] at he
  exact Nat.add_left_cancel he

theorem parameter_dim : finrank ℂ (h.Parameter a) = r * lastSize H := by
  have := finiteDimensional_trunc H
  exact (finrank_linearMap ℂ ℂ (plane a.point) (h.Complement a)).trans
    (by rw [h.plane_dim,h.complement_dim])

/-- The component in the relation space of the base point. -/
def relationPart : Trunc H →ₗ[ℂ] plane a.point :=
  LinearMap.codRestrict _ (LinearMap.codRestrict (W H) (residual a)
    (fun x ↦ (h.subspace a.point.mem).1 (residual_mem a x))) (fun x ↦ residual_mem a x)

theorem relationPart_val (x : Trunc H) : (h.relationPart a x).val.val = residual a x := rfl

theorem relationPart_fix (x : plane a.point) : h.relationPart a x.val.val = x :=
  Subtype.ext (Subtype.ext (residual_fix a x.property))

theorem relationPart_zero (y : h.Complement a) : h.relationPart a y.val.val = 0 :=
  Subtype.ext (show h.restrict a y.val = 0 from y.property)

def graph (f : h.Parameter a) : plane a.point →ₗ[ℂ] W H :=
  (plane a.point).subtype + (LinearMap.ker (h.restrict a)).subtype.comp f

theorem graph_val (f : h.Parameter a) (x) :
    h.graph a f x = x.val + (f x).val := rfl

theorem graph_part (f : h.Parameter a) (x) :
    h.relationPart a (h.graph a f x).val = x := by
  rw [graph_val,Submodule.coe_add,map_add,relationPart_fix,relationPart_zero]
  exact Subtype.ext (Subtype.ext (add_zero x.val.val))

theorem graph_dim (f : h.Parameter a) :
    finrank ℂ (LinearMap.range (h.graph a f)) = r := by
  have hi : Function.LeftInverse (fun w : W H ↦ h.relationPart a w.val) (h.graph a f) :=
    h.graph_part a f
  rw [LinearMap.finrank_range_of_inj hi.injective,h.plane_dim]

def graphPoint (f : h.Parameter a) := h.present _ (h.graph_dim a f)

end TerminalGeometry.Terminal.Shape

end

end TerminalGraph

section TerminalGraphChart

/-!
# The normalized quotient of a graph
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H} (a : Entry u)

theorem graph_mem (f : h.Parameter a) {x : Trunc H} :
    x ∈ (h.graphPoint a f).J ↔ ∃ z, (h.graph a f z).val = x := by
  constructor
  · intro hx
    let w : W H := ⟨x,(h.subspace (h.graphPoint a f).mem).1 hx⟩
    have hw : w ∈ plane (h.graphPoint a f) := hx
    rw [graphPoint,plane_present] at hw
    obtain ⟨z,hz⟩ := hw
    exact ⟨z,congrArg Subtype.val hz⟩
  rintro ⟨z,rfl⟩
  change h.graph a f z ∈ plane (h.graphPoint a f)
  rw [graphPoint,plane_present]
  exact ⟨z,rfl⟩

def variation (f : h.Parameter a) : QuotMap H :=
  a.q.comp ((W H).subtype.comp ((LinearMap.ker (h.restrict a)).subtype.comp
    (f.comp (h.relationPart a))))

theorem variation_apply (f : h.Parameter a) (x) :
    h.variation a f x = a.q (f (h.relationPart a x)).val.val := rfl

theorem relationPart_mark (i) : h.relationPart a (u i) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [relationPart_val,residual_apply,a.norm.1,section_basis,sub_self]
  rfl

theorem graph_normalized (f : h.Parameter a) :
    Normalized (h.graphPoint a f) u (a.q - h.variation a f) := by
  constructor
  · intro i
    rw [LinearMap.sub_apply,variation_apply,relationPart_mark,map_zero]
    change a.q (u i) - a.q 0 = _
    rw [map_zero,sub_zero,a.norm.1]
  intro x
  rw [LinearMap.sub_apply,variation_apply,graph_mem]
  constructor
  · intro he
    let z := h.relationPart a x
    let y := f z
    have hm : x - y.val.val ∈ a.point.J := (a.norm.2 _).mp ((map_sub a.q _ _).trans he)
    have hd : h.relationPart a (x-y.val.val) = z := by
      rw [map_sub,h.relationPart_zero]
      exact Subtype.ext (Subtype.ext (sub_zero z.val.val))
    have hf := residual_fix a hm
    rw [← relationPart_val h,hd] at hf
    refine ⟨z,?_⟩
    exact (eq_sub_iff_add_eq.mp hf)
  rintro ⟨z,rfl⟩
  rw [graph_part,graph_val,Submodule.coe_add,map_add,(a.norm.2 z.val.val).mpr z.property,zero_add,
    sub_self]

def graphEntry (f : h.Parameter a) : Entry u := ⟨_,_,h.graph_normalized a f⟩

def slope (b : Entry u) : h.Parameter a :=
  LinearMap.codRestrict _ (((h.restrict b).comp (plane a.point).subtype) -
    (plane a.point).subtype) fun x ↦ by
      change h.restrict a (h.restrict b x.val - x.val) = 0
      apply Subtype.ext
      change residual a (residual b x.val.val - x.val.val) = 0
      rw [map_sub,residual_mul,sub_self]

theorem slope_val (b : Entry u) (x) :
    (h.slope a b x).val = h.restrict b x.val - x.val := rfl

theorem graph_slope (b : Entry u) (x) :
    h.graph a (h.slope a b) x = h.restrict b x.val := by
  rw [graph_val,slope_val,add_sub_cancel]

theorem graphPoint_slope (b : Entry u) : h.graphPoint a (h.slope a b) = b.point := by
  have := finiteDimensional_trunc H
  apply h.plane_injective
  rw [graphPoint,plane_present]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((h.graph_dim a _).trans (h.plane_dim b.point).symm)
  rintro _ ⟨x,rfl⟩
  rw [graph_slope]
  exact h.restrict_mem _ _


theorem graphEntry_onto : Function.Surjective (h.graphEntry a) := by
  rintro ⟨b,q,hq⟩
  let t : Entry u := ⟨b,q,hq⟩
  refine ⟨h.slope a t,?_⟩
  have he : (h.graphEntry a (h.slope a t)).point = b := h.graphPoint_slope a t
  generalize h.graphEntry a (h.slope a t) = s at he ⊢
  obtain ⟨b',q',hq'⟩ := s
  change b' = b at he
  subst b'
  obtain rfl := hq'.unique hq
  rfl

end TerminalGeometry.Terminal.Shape

end

end TerminalGraphChart

section AffineSubspace

/-!
# Dimension of the translate of the image of a linear injection
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

theorem affineDim_injective {V ι : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Finite ι] (a : ι → ℂ)
    (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) :
    affineDim (Set.range (fun v ↦ a - f v)) = natDim (finrank ℂ V) := by
  letI := Fintype.ofFinite ι
  let E := (finBasis ℂ V).equivFun
  let x := fun v ↦ a - f v
  have he : affineDim (Set.range E) = natDim (finrank ℂ V) := by
    rw [E.surjective.range_eq,Extra.univ_dim,Fintype.card_fin]
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  rw [← he]
  apply le_antisymm
  · refine affineDim_param_le (y := E) fun i ↦ ?_
    let L := (LinearMap.proj i).comp (f.comp E.symm.toLinearMap)
    refine ((PolyOn.const _ (a i)).sub (polynomial_linear
      (fun j ↦ PolyOn.coord E j) L)).congr fun t ↦ ?_
    change a i - f (E.symm (E t)) i = a i - f t i
    rw [LinearEquiv.symm_apply_apply]
  refine affineDim_param_le (y := x) fun i ↦ ?_
  let L := (LinearMap.proj i).comp (E.toLinearMap.comp g)
  refine (polynomial_linear (y := fun t ↦ a - x t)
    (fun j ↦ (PolyOn.const _ (a j)).sub (PolyOn.coord x j)) L).congr fun t ↦ ?_
  change E (g (a - (a - f t))) i = E t i
  rw [sub_sub_cancel,show g (f t) = t from DFunLike.congr_fun hg t]

end TerminalGeometry

end

end AffineSubspace

section TerminalGraphDimension

/-!
# Each nonempty terminal chart has dimension qr

Every image in the fixed word coordinates is the translate of
the range of an explicit linear injection.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H} (a : Entry u)

theorem complement_section (y : h.Complement a) :
    y.val.val = sectionMap u (a.q y.val.val) :=
  sub_eq_zero.mp (show residual a y.val.val = 0 from
    congrArg Subtype.val (show h.restrict a y.val = 0 from y.property))

theorem variation_injective : Function.Injective (h.variation a) := by
  intro f g he
  apply LinearMap.ext
  intro z
  have hz := DFunLike.congr_fun he z.val.val
  rw [variation_apply,variation_apply,relationPart_fix] at hz
  exact Subtype.ext (Subtype.ext ((h.complement_section a (f z)).trans
    ((congrArg (sectionMap u) hz).trans (h.complement_section a (g z)).symm)))

def chartLinear : h.Parameter a →ₗ[ℂ] ChartIndex H → ℂ where
  toFun f := coords (h.variation a f)
  map_add' f g := by
    ext j
    let z := h.relationPart a (wordValue H j.1)
    exact congrFun (map_add a.q (f z).val.val (g z).val.val) j.2
  map_smul' c f := by
    ext j
    let z := h.relationPart a (wordValue H j.1)
    exact congrFun (a.q.map_smul c (f z).val.val) j.2

theorem chartLinear_injective : Function.Injective (h.chartLinear a) := by
  intro f g he
  apply h.variation_injective a
  apply LinearMap.ext_on (wordValue_span H)
  rintro _ ⟨w,rfl⟩
  exact funext fun i ↦ congrFun he (w,i)

theorem chart_affine : Set.range (chartCoords (u := u)) =
    Set.range (fun f ↦ chartCoords a - h.chartLinear a f) := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨f,rfl⟩ := h.graphEntry_onto a b
    exact ⟨f,rfl⟩
  rintro ⟨f,rfl⟩
  exact ⟨h.graphEntry a f,rfl⟩

include h a in
theorem chart_dimension :
    affineDim (Set.range (chartCoords (u := u))) = natDim (r * lastSize H) := by
  have := finiteDimensional_trunc H
  letI : AddCommGroup (h.Complement a) := (LinearMap.ker (h.restrict a)).addCommGroup
  rw [h.chart_affine a,affineDim_injective _ _ (h.chartLinear_injective a),h.parameter_dim]

end TerminalGeometry.Terminal.Shape

end

end TerminalGraphDimension

section FamilyMax

/-! Attainment of the dimension of a finite union by one of its orbits. -/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF} {S : Set (Classes H)} {x : Classes H}

theorem familyDimension_univ (H : HF) :
    familyDimension (Set.univ : Set (Classes H)) = idealDim H (Y H) := by
  have h : Set.range (Space.J (H := H)) = Y H := by
    ext J
    exact ⟨by rintro ⟨K,rfl⟩; exact K.mem,fun hj ↦ ⟨⟨J,hj⟩,rfl⟩⟩
  rw [familyDimension,Set.preimage_univ,Set.image_univ,h]

theorem family_at_max (hs : S.Finite) (hx : x ∈ S)
    (hm : ∀ y ∈ S, fiberDimension y ≤ fiberDimension x) :
    lawDim (laws S) = natDim (orbitDimension x) ∧
      familyDimension S = natDim (fiberDimension x) := by
  have hl : lawDim (laws S) = natDim (orbitDimension x) := by
    apply le_antisymm
    · have h : ∀ U ∈ orbit '' S, lawDim U ≤ natDim (orbitDimension x) := by
        rintro _ ⟨y,hy,rfl⟩
        rw [orbitDimension_spec,orbit_shift,orbit_shift,natDim_le_natDim]
        exact Nat.add_le_add_right (hm y hy) _
      have hb := lawDim_biUnion_le (hs.image orbit) (f := id) h
      rw [Set.biUnion_image] at hb
      exact hb
    rw [← orbitDimension_spec]
    exact lawDim_mono (Set.subset_biUnion_of_mem (u := orbit) hx)
  refine ⟨hl,add_natDim_injective (offset H) ?_⟩
  rw [family_shift,orbit_shift,natDim_add] at hl
  exact hl

theorem family_max (hs : S.Finite) (hn : S.Nonempty) :
    ∃ x ∈ S, lawDim (laws S) = natDim (orbitDimension x) ∧
      familyDimension S = natDim (fiberDimension x) := by
  obtain ⟨x,hx,hm⟩ := S.exists_max_image fiberDimension hs hn
  exact ⟨x,hx,family_at_max hs hx hm⟩

theorem family_full_iff :
    lawDim (laws S) = lawDim (X H) ↔ familyDimension S = idealDim H (Y H) := by
  rw [← laws_univ,← familyDimension_univ,family_shift,family_shift]
  exact (add_natDim_injective (offset H)).eq_iff

theorem family_full_of_unique [Finite (Classes H)]
    (hu : ∀ y, y ≠ x → fiberDimension y < fiberDimension x) :
    lawDim (laws S) = lawDim (X H) ↔ x ∈ S := by
  have hm (T : Set (Classes H)) (hx : x ∈ T) :
      lawDim (laws T) = natDim (orbitDimension x) := by
    refine (family_at_max T.toFinite hx (fun y _ ↦ ?_)).1
    by_cases h : y = x
    · rw [h]
    exact (hu y h).le
  rw [← laws_univ,hm _ (Set.mem_univ x)]
  refine ⟨fun h ↦ ?_,hm S⟩
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [laws,lawDim,natDim] at h
  obtain ⟨y,hy,hl,_⟩ := family_max S.toFinite hne
  have he := natDim_injective (hl.symm.trans h)
  rw [orbit_shift,orbit_shift] at he
  by_contra hn
  exact (hu y (fun e ↦ hn (e ▸ hy))).ne (Nat.add_right_cancel he)

end TerminalGeometry.Presentation

end

end FamilyMax

section TerminalSize

/-!
# Dimension of a full terminal Hilbert locus
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H}

theorem full_chart (u : Marks H) :
    chart H (Y H) u = Set.range (chartCoords (u := u)) := by
  ext z
  constructor
  · rintro ⟨I,hI,q,hq,hk,he⟩
    exact ⟨⟨⟨I,hI⟩,q,hq,hk⟩,funext fun i ↦ (he i.1 i.2).symm⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,b.point.mem,b.q,b.norm.1,b.norm.2,fun _ _ ↦ rfl⟩

include h

theorem ideal_dimension : idealDim H (Y H) = natDim (r * lastSize H) := by
  apply le_antisymm
  · refine iSup_le fun u ↦ ?_
    rw [full_chart]
    cases isEmpty_or_nonempty (Entry u) with
    | inl h₀ =>
      rw [Set.range_eq_empty,affineDim_empty]
      exact bot_le
    | inr h₁ =>
      obtain ⟨a⟩ := h₁
      exact (h.chart_dimension a).le
  obtain ⟨a⟩ := h.exists_space
  obtain ⟨u,q,hq⟩ := has_chart a
  apply le_iSup_of_le u
  rw [full_chart,h.chart_dimension (⟨a,q,hq⟩ : Entry u)]

theorem total_dimension :
    familyDimension (Set.univ : Set (Classes H)) = natDim (r * lastSize H) :=
  (familyDimension_univ _).trans h.ideal_dimension

theorem family_bound (S : Set (Classes H)) :
    familyDimension S ≤ natDim (r * lastSize H) := by
  rw [← h.ideal_dimension]
  apply idealDim_mono
  rintro _ ⟨a,_,rfl⟩
  exact a.mem

theorem orbit_bound (x : Classes H) : fiberDimension x ≤ r * lastSize H := by
  apply natDim_le_natDim.mp
  rw [← fiberDimension_spec,← h.ideal_dimension]
  apply idealDim_mono
  rintro _ ⟨a,_,rfl⟩
  exact a.mem

end TerminalGeometry.Terminal.Shape

end

end TerminalSize

section TerminalTranspose

/-!
# Transposing the projections of a whole quotient chart

The transposed projections have a common image. Their extensions to
the truncation still have this property and their kernels are exactly
the opposite ideals.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} {u : Marks H} (h : Paired H K)

def adjoint (f : W H →ₗ[ℂ] W H) : W K →ₗ[ℂ] W K :=
  h.flip.polar.symm.toLinearMap.comp (f.dualMap.comp h.flip.polar.toLinearMap)

theorem adjoint_apply (f : W H →ₗ[ℂ] W H) (z w) :
    h.polar z (h.adjoint f w) = h.polar (f z) w := by
  rw [h.polar_symm,h.polar_symm,adjoint]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearMap.dualMap_apply]

theorem adjoint_ext {v w : W K} (he : ∀ z, h.polar z v = h.polar z w) : v = w := by
  apply h.flip.polar.injective
  exact LinearMap.ext fun z ↦ by rw [← h.polar_symm,← h.polar_symm,he]

def onLast (a : Entry u) := h.adjoint (h.left.restrict a)

theorem onLast_mul (a b : Entry u) :
    (h.onLast a).comp (h.onLast b) = h.onLast b := by
  apply LinearMap.ext
  intro w
  apply h.adjoint_ext
  intro z
  rw [LinearMap.comp_apply,onLast,onLast,adjoint_apply,adjoint_apply,adjoint_apply,
    Shape.restrict_mul]

theorem onLast_zero (a : Entry u) (w : W K) :
    h.onLast a w = 0 ↔ w ∈ plane (h.opposite a.point) := by
  rw [plane_opposite,mem_perp]
  constructor
  · intro he z hz
    rw [← h.left.restrict_fix a hz,← h.adjoint_apply]
    exact (congrArg (h.polar z) he).trans (map_zero _)
  intro hw
  apply h.adjoint_ext
  intro z
  rw [onLast,adjoint_apply,map_zero]
  exact hw _ (h.left.restrict_mem a z)

def projection (a : Entry u) := prolong (h.onLast a)

theorem projection_mul (a b : Entry u) (x) :
    h.projection a (h.projection b x) = h.projection b x := by
  rw [projection,projection,prolong_mul,onLast_mul]

theorem projection_zero (a : Entry u) (x) :
    h.projection a x = 0 ↔ x ∈ (h.opposite a.point).J := by
  rw [projection,prolong_zero]
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact (h.onLast_zero a z).mp hz
  intro hx
  let z : W K := ⟨x,(h.right.subspace (h.opposite a.point).mem).1 hx⟩
  exact ⟨z,rfl,(h.onLast_zero a z).mpr hx⟩

end TerminalGeometry.Terminal.Paired

end

end TerminalTranspose

section TerminalCharts

/-!
# A single chart on the opposite side

The same quotient map on the common image works on the entire chart.
It also recovers each transposed projection from its new coordinates.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} {u : Marks H} {v : Marks K}

/-- The image of every projection is spanned by the fixed marks v. -/
structure Charts (h : Paired H K) (u : Marks H) (v : Marks K) where
  q : QuotMap K
  normal (a : Entry u) : Normalized (h.opposite a.point) v (q.comp (h.projection a))
  fixed (a : Entry u) (i) : h.projection a (v i) = v i

variable {h : Paired H K}

def Charts.send (c : h.Charts u v) (a : Entry u) : Entry v :=
  ⟨h.opposite a.point,c.q.comp (h.projection a),c.normal a⟩

theorem Charts.recover (c : h.Charts u v) (a : Entry u) (x) :
    sectionMap v ((c.send a).q x) = h.projection a x := by
  have hz := (h.projection_zero a _).mpr
    (show residual (c.send a) x ∈ (h.opposite a.point).J from residual_mem (c.send a) x)
  rw [residual_apply,map_sub,section_apply,map_sum] at hz
  simp only [map_smul,c.fixed] at hz
  rw [section_apply]
  exact (sub_eq_zero.mp hz).symm

theorem charts (h : Paired H K) (a : Entry u) : ∃ v, Nonempty (h.Charts u v) := by
  obtain ⟨w,q,hq⟩ := has_chart (h.opposite a.point)
  have hk (x) : q x = 0 ↔ h.projection a x = 0 :=
    (hq.2 x).trans (h.projection_zero a x).symm
  have he (x) : q (h.projection a x) = q x := by
    rw [← sub_eq_zero,← map_sub,hk,map_sub,projection_mul,sub_self]
  refine ⟨fun i ↦ h.projection a (w i),⟨q,?_,fun b i ↦ h.projection_mul b a _⟩⟩
  intro b
  refine ⟨fun i ↦ ?_,fun z ↦ ?_⟩
  · rw [LinearMap.comp_apply,projection_mul,he,hq.1]
  rw [LinearMap.comp_apply,hk,projection_mul,projection_zero]

end TerminalGeometry.Terminal.Paired

end

end TerminalCharts

section TerminalPolynomials

/-!
# Linear expressions in normalized quotient coordinates
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {u : Marks H} {Ω ι : Type} {x : Ω → ι → ℂ}

theorem polynomial_at (z : Trunc H) (i : QuotIndex H) :
    PolyOn (chartCoords (u := u)) (fun a ↦ a.q z i) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (wordValue H)) := by
    rw [wordValue_span]
    trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact PolyOn.coord chartCoords (w,i)
  | zero => simpa using PolyOn.const (chartCoords (u := u)) 0
  | add x y _ _ hx hy =>
    refine (hx.add hy).congr fun a ↦ ?_
    rw [map_add,Pi.add_apply]
  | smul c x _ hx =>
    refine ((PolyOn.const _ c).mul hx).congr fun a ↦ ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul]

theorem polynomial_section (u : Marks H) (L : Dual ℂ (Trunc H))
    {f : Ω → Vec (radicalDim H + 1)} (hp : ∀ i, PolyOn x (fun t ↦ f t i)) :
    PolyOn x (fun t ↦ L (sectionMap u (f t))) := by
  have h (i) := (hp i).mul (PolyOn.const _ (L (u i)))
  refine (PolyOn.sum (f := fun t i ↦ f t i * L (u i)) h).congr fun t ↦ ?_
  simp only [section_apply,map_sum,map_smul,smul_eq_mul]

theorem polynomial_residual (L : Dual ℂ (Trunc H)) (z) :
    PolyOn (chartCoords (u := u)) (fun a ↦ L (residual a z)) := by
  have hf := polynomial_section (x := chartCoords (u := u)) u L
    (f := fun a : Entry u ↦ a.q z) (polynomial_at (u := u) z)
  refine ((PolyOn.const _ (L z)).sub hf).congr fun a ↦ ?_
  rw [residual_apply,map_sub]

theorem Shape.polynomial_restrict {r : ℕ} (h : Shape H r) (L : Dual ℂ (W H)) (z) :
    PolyOn (chartCoords (u := u)) (fun a ↦ L (h.restrict a z)) := by
  refine (polynomial_residual (L.comp (retract (W H))) z.val).congr fun a ↦ ?_
  change L (retract _ (h.restrict a z).val) = _
  rw [retract_val]

end TerminalGeometry.Terminal

end

end TerminalPolynomials
