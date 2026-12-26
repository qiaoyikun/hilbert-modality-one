import HilbertModality.Terminal.Closure
import HilbertModality.Terminal.Grassmannian

section TerminalForward

/-!
# The annihilator map is polynomial on the whole source chart
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} {u : Marks H} {v : Marks K} {h : Paired H K}

theorem polynomial_projection (h : Paired H K) (L : Dual ℂ (Trunc K)) (x : Trunc K) :
    PolyOn (chartCoords (u := u)) (fun a ↦ L (h.projection a x)) := by
  let w := retract (W K) x
  obtain ⟨z,hz⟩ := h.polar.surjective (L.comp (W K).subtype)
  have he (y : W K) : L y.val = h.polar z y := by rw [hz]; rfl
  have hp := h.left.polynomial_restrict (u := u) (h.flip.polar w) z
  refine ((PolyOn.const _ (L x)).add (hp.sub (.const _ (L w.val)))).congr fun a ↦ ?_
  rw [projection,prolong_apply,map_add,Submodule.coe_sub,map_sub]
  change _ = L x + (L (h.onLast a w).val - L w.val)
  rw [he (h.onLast a w),onLast,h.adjoint_apply,polar_symm]

theorem Charts.forward (c : h.Charts u v) (i : ChartIndex K) :
    PolyOn chartCoords (fun a ↦ chartCoords (c.send a) i) :=
  h.polynomial_projection ((LinearMap.proj i.2).comp c.q) (wordValue K i.1)

end TerminalGeometry.Terminal.Paired

end

end TerminalForward

section TerminalReverse

/-!
# Recovering the original coordinates from the opposite chart
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} {u : Marks H} {v : Marks K} {h : Paired H K}

theorem Charts.onLast_poly (c : h.Charts u v) (y : W H) (w : W K) :
    PolyOn (fun b ↦ chartCoords (c.send b)) (fun b ↦ h.polar y (h.onLast b w)) := by
  let L := (h.polar y).comp (retract (W K))
  have hp (i) : PolyOn (fun b ↦ chartCoords (c.send b)) (fun b ↦ (c.send b).q w.val i) := by
    obtain ⟨p,hp⟩ := polynomial_at (u := v) w.val i
    exact ⟨p,fun b ↦ hp (c.send b)⟩
  refine (polynomial_section v L (f := fun b ↦ (c.send b).q w.val) hp).congr fun b ↦ ?_
  rw [c.recover,projection,prolong_val]
  exact congrArg (h.polar y) (retract_val (h.onLast b w))

theorem Charts.backward (c : h.Charts u v) (a : Entry u) (i : ChartIndex H) :
    PolyOn (fun b ↦ chartCoords (c.send b)) (fun b ↦ chartCoords b i) := by
  let x := wordValue H i.1
  let y : W H := ⟨residual a x,(h.left.subspace a.point.mem).1 (residual_mem _ _)⟩
  let L : Dual ℂ (Trunc H) := (LinearMap.proj i.2).comp a.q
  obtain ⟨w,hw⟩ := h.flip.polar.surjective (L.comp (W H).subtype)
  refine ((PolyOn.const _ (L x)).sub (c.onLast_poly y w)).congr fun b ↦ ?_
  rw [onLast,h.adjoint_apply,h.polar_symm,hw]
  change _ = b.q x i.2
  rw [quotient_identity a b x]
  rfl

end TerminalGeometry.Terminal.Paired

end

end TerminalReverse

section TerminalTopology

/-!
# Perpendiculars preserve the topology and the specialization order
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem continuous_opposite : Continuous h.opposite := by
  rw [continuous_def]
  intro U hU
  apply (open_iff_chart _).mpr
  intro u a ha
  obtain ⟨v,⟨c⟩⟩ := h.charts a
  obtain ⟨p,hp,hb⟩ := (open_iff_chart U).mp hU v (c.send a) ha
  obtain ⟨r,hr⟩ := PolyOn.eval (y := fun b ↦ chartCoords (c.send b)) c.forward p
  exact ⟨r,(hr a).symm.trans_ne hp,fun b hb' ↦ hb (c.send b) ((hr b).trans_ne hb')⟩

def homeomorph : Space H ≃ₜ Space K where
  toEquiv := h.presentations
  continuous_toFun := h.continuous_opposite
  continuous_invFun := h.flip.continuous_opposite

theorem image_closure (S : Set (Space H)) :
    h.opposite '' closure S = closure (h.opposite '' S) :=
  h.homeomorph.image_closure S

theorem image_fiber (a : Classes H) : h.opposite '' fiber a = fiber (h.dual a) := by
  ext x
  obtain ⟨b,rfl⟩ := h.presentations.surjective x
  exact (h.presentations.injective.mem_set_image).trans (h.fiber_iff a b).symm

theorem dual_le (a b : Classes H) : h.dual a ≤ h.dual b ↔ a ≤ b := by
  obtain ⟨x,rfl⟩ := classOf_surjective H a
  rw [dual_class,← mem_orbit_closure,← mem_orbit_closure,← h.image_fiber,← h.image_closure]
  exact h.presentations.injective.mem_set_image

def orderIso : Classes H ≃o Classes K where
  toEquiv := h.dualEquiv
  map_rel_iff' := h.dual_le _ _

theorem arrow_iff (a b : Classes H) : Arrow (h.dual a) (h.dual b) ↔ Arrow a b :=
  apply_covBy_apply_iff h.orderIso

theorem closed_iff (a : Classes H) : ClosedOrbit (h.dual a) ↔ ClosedOrbit a := by
  rw [closedOrbit_iff,closedOrbit_iff]
  exact h.orderIso.isMin_apply

end TerminalGeometry.Terminal.Paired

end

end TerminalTopology

section TerminalDimension

/-!
# The presentation dimension of every subset is preserved

No constructibility or orbit-invariance restriction is imposed on S.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF}

theorem chart_range (S : Set (Space H)) (u : Marks H) :
    chart H (Space.J '' S) u =
      Set.range (fun a : {b : Entry u // b.point ∈ S} ↦ chartCoords a.val) := by
  ext z
  constructor
  · rintro ⟨_,⟨J,hJ,rfl⟩,q,hq,hk,he⟩
    exact ⟨⟨⟨J,q,hq,hk⟩,hJ⟩,funext fun i ↦ (he i.1 i.2).symm⟩
  rintro ⟨⟨b,hb⟩,rfl⟩
  exact ⟨b.point.J,⟨b.point,hb,rfl⟩,b.q,b.norm.1,b.norm.2,fun _ _ ↦ rfl⟩

variable (h : Paired H K)

theorem dim_le (S : Set (Space H)) :
    idealDim H (Space.J '' S) ≤ idealDim K (Space.J '' (h.opposite '' S)) := by
  refine iSup_le fun u ↦ ?_
  let A := {b : Entry u // b.point ∈ S}
  rw [chart_range]
  cases isEmpty_or_nonempty A with
  | inl hempty =>
    rw [Set.range_eq_empty,affineDim_empty]
    exact bot_le
  | inr hA =>
    obtain ⟨a⟩ := hA
    obtain ⟨v,⟨c⟩⟩ := h.charts a.val
    let f (b : A) := chartCoords b.val
    let g (b : A) := chartCoords (c.send b.val)
    have hp (i) : PolyOn g (fun b ↦ f b i) := by
      obtain ⟨p,hp⟩ := c.backward a.val i
      exact ⟨p,fun b ↦ hp b.val⟩
    refine (affineDim_param_le (x := f) (y := g) hp).trans
      (le_iSup_of_le v (affineDim_mono ?_))
    rw [chart_range]
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨c.send b.val,⟨b.val.point,b.property,rfl⟩⟩,rfl⟩

theorem dim_eq (S : Set (Space H)) :
    idealDim K (Space.J '' (h.opposite '' S)) = idealDim H (Space.J '' S) := by
  apply le_antisymm _ (h.dim_le S)
  have he := h.flip.dim_le (h.opposite '' S)
  have hs : h.flip.opposite '' (h.opposite '' S) = S := by
    rw [Set.image_image,show (fun a ↦ h.flip.opposite (h.opposite a)) = id from
      funext h.opposite_opposite,Set.image_id]
  rwa [hs] at he

end TerminalGeometry.Terminal.Paired

end

end TerminalDimension

section TerminalOrbitBound

/-!
# The projective bound on every terminal presentation orbit

One normalized matrix of size n suffices per presentation. This
bounds every chart independently of the size of the last piece.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} {u : Marks H} (h : Shape H r)

include h

theorem orbit_chart_bound (x : Classes H) (u : Marks H) :
    affineDim (chart H (Space.J '' fiber x) u) ≤ natDim (embDim H ^ 2 - 1) := by
  obtain ⟨a,rfl⟩ := classOf_surjective H x
  obtain ⟨v,q,hv⟩ := has_chart a
  obtain ⟨d,hd⟩ := exists_frame a.mem hv.1 hv.2
  obtain ⟨L,_,hk⟩ := exists_chart_frame a.mem hv.1 hv.2 d hd
  let Ω := {b : Entry u // b.point ∈ fiber (classOf a)}
  choose f g hf hi he using fun b : Ω ↦
    h.projective_move (a := a) (b := b.val.point) b.property
  let M (b : Ω) := L.comp (prolong (action (f b)).toLinearMap)
  have hm (b : Ω) (z) : wide H (M b) z = 0 ↔ z ∈ b.val.point.J :=
    h.pullback_kernel (T := (action (f b)).toLinearMap) (he b) hk z
  have hp (z j) : PolyOn (entries ∘ g) (fun b ↦ M b z j) :=
    polynomial_extension hf ((LinearMap.proj j).comp L) z
  rw [Paired.chart_range]
  refine (chart_parameters (fun b : Ω ↦ b.val) M hm hp).trans ?_
  simpa only [MatrixIndex,Fintype.card_prod,Fintype.card_fin,sq] using
    normalized_parameters (x := entries ∘ g) hi

theorem projective_bound (x : Classes H) :
    fiberDimension x ≤ embDim H ^ 2 - 1 := by
  apply natDim_le_natDim.mp
  rw [← fiberDimension_spec]
  exact iSup_le (h.orbit_chart_bound x)

theorem min_bound (x : Classes H) :
    fiberDimension x ≤ min (r * lastSize H) (embDim H ^ 2 - 1) :=
  le_min (h.orbit_bound x) (h.projective_bound x)

end TerminalGeometry.Terminal.Shape

end

end TerminalOrbitBound

section CommonMarks

/-!
# Common quotient charts

Two ideals with the same Hilbert function admit a common system of
marks. Interpolate the two frames and avoid the two singular loci.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF}

theorem common_value {ι : Type} {f g : (ι → ℂ) → ℂ}
    (hf : PolyOn id f) (hg : PolyOn id g) {u v : ι → ℂ}
    (hu : f u ≠ 0) (hv : g v ≠ 0) : ∃ t, f t ≠ 0 ∧ g t ≠ 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨t,ht,ht'⟩ := common_point ((hp u).symm.trans_ne hu) ((hq v).symm.trans_ne hv)
  exact ⟨t,(hp t).trans_ne ht,(hq t).trans_ne ht'⟩

def mixMarks (u v : Marks H) (t : Bool → ℂ) : Marks H :=
  fun j ↦ t false • u j + t true • v j

theorem mix_poly (u v : Marks H) (L : BottomMap H) :
    PolyOn id (fun t ↦ (frame (mixMarks u v t) (rows (mixMarks u v t) L)).det) := by
  apply PolyOn.det (M := fun t ↦ frame (mixMarks u v t) (rows (mixMarks u v t) L))
  intro i j
  refine (((PolyOn.coord id false).mul (.const _ (wide H L (u j) i))).add
    ((PolyOn.coord id true).mul (.const _ (wide H L (v j) i)))).congr fun t ↦ ?_
  simp only [frame_rows,mixMarks,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq]

theorem compatible_marks (a b : Space H) :
    ∃ u q s, Normalized a u q ∧ Normalized b u s := by
  obtain ⟨u,q,hq⟩ := has_chart a
  obtain ⟨v,s,hs⟩ := has_chart b
  obtain ⟨d,hd⟩ := exists_frame a.mem hq.1 hq.2
  obtain ⟨e,he⟩ := exists_frame b.mem hs.1 hs.2
  obtain ⟨L,hL,hk⟩ := exists_chart_frame a.mem hq.1 hq.2 d hd
  obtain ⟨M,hM,hl⟩ := exists_chart_frame b.mem hs.1 hs.2 e he
  let l : Bool → ℂ := fun i ↦ if i then 0 else 1
  let r : Bool → ℂ := fun i ↦ if i then 1 else 0
  have hu : mixMarks u v l = u := by ext; simp [mixMarks,l]
  have hv : mixMarks u v r = v := by ext; simp [mixMarks,r]
  obtain ⟨t,ht,ht'⟩ := common_value (mix_poly u v L) (mix_poly u v M) (u := l) (v := r)
    (by rw [hu,hL]; exact hd) (by rw [hv,hM]; exact he)
  obtain ⟨q',hq'⟩ := exists_frame_chart (u := mixMarks u v t) ht hk
  obtain ⟨s',hs'⟩ := exists_frame_chart (u := mixMarks u v t) ht' hl
  exact ⟨_,_,_,hq',hs'⟩

end TerminalGeometry.Presentation

end

end CommonMarks

section TerminalPrime

/-!
# Irreducibility of the full-growth terminal locus

Put any two presentations in the same quotient chart. Its affine
graph description supplies a line in that chart through both points.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation MvPolynomial
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H}

include h

theorem chart_line (a b : Entry u) :
    ∀ t : Unit → ℂ, ∃ c : Entry u,
      chartCoords c = chartCoords a + t () • (chartCoords b - chartCoords a) := by
  intro t
  obtain ⟨x,hx⟩ := (h.chart_affine a).le (Set.mem_range_self b)
  have hv : chartCoords a + t () • (chartCoords b - chartCoords a) ∈
      Set.range (chartCoords (u := u)) := by
    rw [h.chart_affine a]
    refine ⟨t () • x,?_⟩
    rw [← hx]
    dsimp only
    rw [map_smul,sub_sub_cancel_left,smul_neg,← sub_eq_add_neg]
  exact hv

theorem overlap (a b : Entry u) (p q : ChartPoly H)
    (hp : eval (chartCoords a) p ≠ 0) (hq : eval (chartCoords b) q ≠ 0) :
    ∃ c : Entry u, eval (chartCoords c) p ≠ 0 ∧ eval (chartCoords c) q ≠ 0 := by
  let y (t : Unit → ℂ) := chartCoords a + t () • (chartCoords b - chartCoords a)
  have hy (i) : PolyOn id (fun t ↦ y t i) :=
    (PolyOn.const _ (chartCoords a i)).add ((PolyOn.coord id ()).mul
      (.const _ ((chartCoords b - chartCoords a) i)))
  obtain ⟨t,ht,hu⟩ := common_value (PolyOn.eval hy p) (PolyOn.eval hy q) (u := 0) (v := 1)
    (by simpa [y] using hp) (by simpa [y] using hq)
  obtain ⟨c,hc⟩ := h.chart_line a b t
  exact ⟨c,by rw [hc]; exact ⟨ht,hu⟩⟩

theorem irreducible : IsIrreducible (Set.univ : Set (Space H)) := by
  refine ⟨⟨h.exists_space.some,Set.mem_univ _⟩,?_⟩
  rintro U V hu hv ⟨a,_,ha⟩ ⟨b,_,hb⟩
  obtain ⟨v,q,s,hq,hs⟩ := compatible_marks a b
  let A : Entry v := ⟨a,q,hq⟩
  let B : Entry v := ⟨b,s,hs⟩
  obtain ⟨p,hp,hU⟩ := (open_iff_chart _).mp hu v A ha
  obtain ⟨t,ht,hV⟩ := (open_iff_chart _).mp hv v B hb
  obtain ⟨c,χ,η⟩ := h.overlap A B p t hp ht
  exact ⟨c.point,Set.mem_univ _,hU c χ,hV c η⟩

theorem prime : (equations (X H)).IsPrime := (space_irreducible H).mp h.irreducible

end TerminalGeometry.Terminal.Shape

end

end TerminalPrime

section TerminalIrreducible

/-!
# Irreducibility and the upper bound on the maximal orbit
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem irreducible_classes : IsIrreducible (Set.univ : Set (Classes H)) := by
  rw [Moduli.irreducible_iff_prime,laws_univ]
  exact h.prime

theorem has_classes : Nonempty (Classes H) := h.exists_space.map classOf

theorem maximum_le : maxFiber H ≤ min (r * lastSize H) (embDim H ^ 2 - 1) := by
  obtain ⟨a,ha⟩ := topLevel_nonempty h.has_classes
  exact (show fiberDimension a = _ from ha).symm.trans_le (h.min_bound a)

end TerminalGeometry.Terminal.Shape

end

end TerminalIrreducible

section DimensionData

/-! Going from a single computed dimension to the three intrinsic numbers. -/

open HilbertModality
namespace TerminalGeometry.Calculator

structure Dimensions where
  presentation : ℕ
  law : ℕ
  derivations : ℕ
deriving Repr, DecidableEq

def dimensionData (H : HF) (p : ℕ) : Dimensions :=
  let d := radicalDim H
  let r := embDim H * d - p
  ⟨p,d^2-r,r⟩

variable {H : HF}

noncomputable def dimensionsOf (a : Classes H) : Dimensions :=
  ⟨Presentation.fiberDimension a,orbitDimension a,derivations a⟩

theorem dimensionData_spec (a : Classes H) {p : ℕ} (hp : Presentation.fiberDimension a = p) :
    dimensionData H p = dimensionsOf a := by
  have hd : p + derivations a = embDim H * radicalDim H := by
    rw [← hp]
    exact (class_dimensions a _ (lawOrbit_refl _)).2
  have hl : orbitDimension a + derivations a = radicalDim H ^ 2 :=
    (class_dimensions a _ (lawOrbit_refl _)).1
  simp only [dimensionData,dimensionsOf,Dimensions.mk.injEq]
  omega

end TerminalGeometry.Calculator

end DimensionData

section DimensionShifts

/-!
# Comparing corresponding orbits in two spaces of presentations

Only equal embedding dimension and equal presentation-orbit dimension
are needed. The orbit shift depends on the two Hilbert functions.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H K : HF}

theorem emb_le_rad (H : HF) : embDim H ≤ radicalDim H := by
  match H with
  | [] | [_] => exact le_rfl
  | _::n::L => exact Nat.le_add_right n L.sum

private theorem difference {n x y : ℕ} (hn : n ≤ x) (h : x ≤ y) :
    (y-n)*y = (x-n)*x + (y-x)*(x+y-n) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show n+u+v-n = u+v by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    show n+u+(n+u+v)-n = n+u+u+v by omega]
  ring

theorem offset_gap (hn : embDim H = embDim K) (hr : radicalDim H ≤ radicalDim K) :
    offset K = offset H + (radicalDim K-radicalDim H) *
      (radicalDim H+radicalDim K-embDim H) := by
  rw [offset,offset,← hn]
  exact difference (emb_le_rad H) hr

theorem shifts (hn : embDim H = embDim K) (hr : radicalDim H ≤ radicalDim K)
    {a : Classes H} {b : Classes K} (he : fiberDimension b = fiberDimension a) :
    derivations b = derivations a + embDim H * (radicalDim K-radicalDim H) ∧
    orbitDimension b = orbitDimension a + (radicalDim K-radicalDim H) *
      (radicalDim H+radicalDim K-embDim H) := by
  constructor
  · have ha : fiberDimension a + derivations a = embDim H * radicalDim H :=
      (class_dimensions a _ (lawOrbit_refl _)).2
    have hb : fiberDimension b + derivations b = embDim K * radicalDim K :=
      (class_dimensions b _ (lawOrbit_refl _)).2
    rw [he,← hn] at hb
    apply Nat.add_left_cancel (n := fiberDimension a)
    rw [hb,← add_assoc,ha,← mul_add,Nat.add_sub_of_le hr]
  rw [orbit_shift,orbit_shift,offset_gap hn hr,he,add_assoc]

theorem family_gap (hn : embDim H = embDim K) (hr : radicalDim H ≤ radicalDim K)
    {S : Set (Classes H)} {T : Set (Classes K)} (he : familyDimension T = familyDimension S) :
    lawDim (laws T) = lawDim (laws S) + natDim ((radicalDim K-radicalDim H) *
      (radicalDim H+radicalDim K-embDim H)) := by
  rw [family_shift,family_shift,offset_gap hn hr,he,natDim_add,add_assoc]

end TerminalGeometry.Presentation

end

end DimensionShifts

section TerminalDeficit

/-!
# Dimension bounds for a full-growth terminal profile

The lower bound for modality comes from the dimension of the full
locus and the pointwise orbit bound. It also covers full truncations.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

include h

theorem deficit :
    ModalityAtLeast H (r * lastSize H + 1 - embDim H ^ 2) := by
  obtain ⟨a⟩ := h.exists_space
  apply modality_of_family (S := Set.univ) ⟨classOf a,Set.mem_univ _⟩
  intro b _
  rw [h.total_dimension,natDim_le_natDim]
  have hn := h.letters_pos
  have hn' : 0 < embDim H ^ 2 := by positivity
  have hb := h.projective_bound b
  have hl := h.orbit_bound b
  omega

theorem lower_modality {m : ℕ} (hm : embDim H ^ 2 + m ≤ r * lastSize H + 1) :
    ModalityAtLeast H m :=
  modalityAtLeast_mono (by omega) h.deficit

theorem finite_necessary (hf : Finite (Classes H)) : r * lastSize H < embDim H ^ 2 := by
  by_contra! he
  exact (finitelyManyClasses_iff_not_one H).mp ((classes_finite_iff H).mp hf)
    (h.lower_modality (m := 1) (by omega))

theorem aut_bound (a : Classes H) :
    embDim H * (radicalDim H - embDim H) + 1 ≤ derivations a := by
  have ht : fiberDimension a + derivations a = embDim H * radicalDim H :=
    (class_dimensions a _ (lawOrbit_refl _)).2
  have hn := h.letters_pos
  have hn' : 0 < embDim H ^ 2 := by positivity
  have hb := h.projective_bound a
  rw [Nat.mul_sub,← sq,← ht]
  have hm := Nat.mul_le_mul_left (embDim H) (emb_le_rad H)
  rw [← sq,← ht] at hm
  omega

end TerminalGeometry.Terminal.Shape

end

end TerminalDeficit
