import HilbertModality.OpenCoordinates
import HilbertModality.Terminal.Charts

section ParameterBase

/-!
# Enlarging the base field decreases the parameter count

The statement is independent of cardinal assumptions on either field.
-/
open HilbertModality
namespace TerminalGeometry.Parameters

variable {k L : Subfield ℂ}

theorem trSize_antitone {B : Set ℂ} (hf : B.Finite) (h : k ≤ L) :
    trSize L B ≤ trSize k B := by
  induction B, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert z B _ hb ih =>
    by_cases hz : z ∈ fieldOf k B
    · have hc : z ∈ fieldOf L B := by
        rw [fieldOf_over h]
        exact fieldOf_mono k Set.subset_union_right hz
      rw [trSize_insert_eq _ hb hz,trSize_insert_eq _ hb hc]
      exact ih
    rw [trSize_insert_new _ hb hz]
    exact (trSize_insert L hb z).trans (Nat.add_le_add_right ih 1)

theorem count_antitone {H : HF} (a : Classes H) (h : k ≤ L) :
    count L a ≤ count k a := by
  rw [← code_rank,← code_rank]
  exact trSize_antitone (Set.finite_range _) h

end TerminalGeometry.Parameters

end ParameterBase

section ConstructibleParameters

/-!
# Constructibility for parametrizations on a principal open
-/
noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Presentation

variable {Ω ι κ : Type} [Fintype ι] [Fintype κ] {x : Ω → ι → ℂ}
  {y : Ω → κ → ℂ} {d : Ω → ℂ}

theorem constructible_range (hx : ConstructibleSet (Set.range x))
    (hy : ∀ i, PolyOn x (fun t ↦ y t i)) : ConstructibleSet (Set.range y) := by
  choose p hp using hy
  let f (v : ι → ℂ) (i : κ) := eval v (p i)
  have he : y = f ∘ x := funext fun t ↦ funext fun i ↦ hp i t
  rw [he, Set.range_comp]
  exact hx.image fun i ↦ ⟨_,fun _ ↦ rfl⟩

theorem constructible_inv (hx : ConstructibleSet (Set.range x)) (hd : PolyOn x d) :
    ConstructibleSet (Set.range fun t : {s // d s ≠ 0} ↦ invertCoord x d t.val) := by
  obtain ⟨p,hp⟩ := hd
  let f (w : ι ⊕ Unit → ℂ) := w ∘ Sum.inl
  have hf (i : ι) : PolyOn id (fun w ↦ f w i) := PolyOn.coord id _
  convert (hx.preimage hf).inter (constructible_eq
    ((PolyOn.eval hf p).mul (PolyOn.coord id (.inr ()))) (PolyOn.const id 1)) using 1
  ext w
  constructor
  · rintro ⟨⟨s,hs⟩,rfl⟩
    exact ⟨⟨s,rfl⟩,show eval (x s) p * (d s)⁻¹ = 1 by rw [← hp,mul_inv_cancel₀ hs]⟩
  rintro ⟨⟨s,hs⟩,he⟩
  change eval (f w) p * w (.inr ()) = 1 at he
  rw [← show x s = f w from hs,← hp] at he
  refine ⟨⟨s,left_ne_zero_of_mul_eq_one he⟩,funext ?_⟩
  rintro (i|⟨⟩)
  · exact congrFun hs i
  exact inv_eq_of_mul_eq_one_right he

end TerminalGeometry.Presentation

end

end ConstructibleParameters

section DenseChart

/-!
# Measuring an irreducible family in one quotient chart

All marks are allowed. A chart meeting an irreducible family measures
its full dimension, even for a nonconstructible family.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters MvPolynomial
namespace TerminalGeometry.Presentation

variable {H : HF} {u v : Marks H} {S : Set (Space H)}

theorem chart_mono_closure {T : Set (Space H)} (h : S ⊆ closure T) (u : Marks H) :
    affineDim (chart H (Space.J '' S) u) ≤ affineDim (chart H (Space.J '' T) u) := by
  rw [← closure_dimension (chart H (Space.J '' T) u), Terminal.Paired.chart_range,
    Terminal.Paired.chart_range]
  apply affineDim_mono
  rintro _ ⟨⟨b,hb⟩,rfl⟩
  refine mem_zeroLocus_iff.mpr fun f hf ↦ (closure_iff_chart T b).mp (h hb) f ?_
  intro a ha
  exact mem_vanishingIdeal_iff.mp hf _ ⟨⟨a,ha⟩,rfl⟩

theorem compare_marks (hu : ∀ p ∈ S, p ∈ basic u 1) (v : Marks H) :
    affineDim (chart H (Space.J '' S) v) ≤ affineDim (chart H (Space.J '' S) u) := by
  rw [Terminal.Paired.chart_range,Terminal.Paired.chart_range]
  let A := {b : Entry v // b.point ∈ S}
  rcases isEmpty_or_nonempty A with he|ha
  · rw [Set.range_eq_empty,affineDim_empty]
    exact bot_le
  obtain ⟨a⟩ := ha
  choose q hq _ using fun b : A ↦ hu b.val.point b.property
  let g (b : A) : Entry u := ⟨b.val.point,q b,hq b⟩
  obtain ⟨f,hf,hp⟩ := chart_section (g a)
  let x (b : A) := chartCoords (g b)
  have hl (i) : PolyOn x (fun b ↦ input (f (g b)) i) := by
    obtain ⟨p,h⟩ := hp i
    exact ⟨p, fun b ↦ h (g b)⟩
  refine (chart_parameters (fun b : A ↦ b.val) (fun b ↦ (f (g b)).L)
    (fun b ↦ (hf (g b)).kernel) (poly_bottom (f ∘ g) hl)).trans (affineDim_mono ?_)
  rintro _ ⟨b,rfl⟩
  exact ⟨⟨g b,b.property⟩,rfl⟩

theorem chart_full (hi : IsPreirreducible S) (hu : (chart H (Space.J '' S) u).Nonempty) :
    affineDim (chart H (Space.J '' S) u) = idealDim H (Space.J '' S) := by
  refine le_antisymm (le_iSup (fun v ↦ affineDim (chart H (Space.J '' S) v)) u) ?_
  rw [Terminal.Paired.chart_range] at hu
  obtain ⟨_,⟨b,hb⟩,rfl⟩ := hu
  have hm := subset_closure_inter_of_isPreirreducible_of_isOpen hi (basic_open u 1)
    ⟨b.point,hb,(b.norm.mem_basic 1).mpr (by simp)⟩
  refine iSup_le fun v ↦ (chart_mono_closure hm v).trans ?_
  exact (compare_marks (S := S ∩ basic u 1) (fun _ hp ↦ hp.2) v).trans
    (chart_mono_closure (Set.inter_subset_left.trans subset_closure) _)

theorem chart_fiber {a : Classes H} (hu : (chart H (Space.J '' fiber a) u).Nonempty) :
    affineDim (chart H (Space.J '' fiber a) u) = natDim (fiberDimension a) :=
  (chart_full (fiber_irreducible a).2 hu).trans (fiberDimension_spec a)

end TerminalGeometry.Presentation

end

end DenseChart

section ChartConstructible

/-!
# Constructibility of the presentations of a constructible family

The inputs are radical laws and freely varying generator data.
On the principal open of invertible frames, normalized coordinates
are polynomial in these entries and the inverse frame determinant.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters MvPolynomial
namespace TerminalGeometry.Presentation

variable {H : HF} {u v : Marks H} {S : Set (Classes H)}

def parametersOf (S : Set (Classes H)) := {t : Param H // ofLaw t.b ∈ S}

theorem constructible_inputs (h : Moduli.Constructible S) :
    ConstructibleSet (Set.range fun t : parametersOf S ↦ input t.val) := by
  let left (w : Input H → ℂ) := w ∘ Sum.inl
  change ConstructibleSet (lawCoordinates '' laws S) at h
  convert h.preimage (f := left) (fun _ ↦ PolyOn.coord id _) using 1
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(mem_laws S t.val.b).mpr t.property,rfl⟩
  rintro ⟨b,hb,he⟩
  let a : Locus H := ⟨b,laws_subset _ hb⟩
  obtain ⟨t,ht,hd⟩ := vary a (w ∘ Sum.inr)
  refine ⟨⟨t,by rw [ht]; exact (mem_laws S a).mp hb⟩,funext ?_⟩
  rintro (i|j)
  · change lawCoordinates t.b.val i = _
    rw [ht]
    exact congrFun he i
  exact congrFun hd j

theorem constructible_chart (h : Moduli.Constructible S) (u : Marks H) :
    ConstructibleSet (chart H (Space.J '' (classOf ⁻¹' S)) u) := by
  let x (t : parametersOf S) := input t.val
  let d (t : parametersOf S) := det u t.val
  let D := {t : parametersOf S // d t ≠ 0}
  let T (t : D) := t.val.val
  let y (t : D) := invertCoord x d t.val
  have hd : PolyOn x d := by
    obtain ⟨p,hp⟩ := poly_det u
    exact ⟨p,fun t ↦ hp t.val⟩
  have hy : ConstructibleSet (Set.range y) := constructible_inv (constructible_inputs h) hd
  choose J q hJ hq using fun t : D ↦ good_maps (u := u) (t := T t) t.property
  have hp (i : Input H) : PolyOn y (fun t ↦ input (T t) i) :=
    PolyOn.coord y (.inl i)
  have hz := polyOn_chart (u := u) (J := fun t ↦ (J t).J) (q := q)
    (L := fun t ↦ (T t).L) (fun t ↦ (hq t).1) (fun t ↦ (hq t).2)
    (fun t ↦ (hJ t).kernel) (fun t ↦ t.property)
    (PolyOn.coord y (.inr ())) (poly_bottom T hp)
  convert constructible_range (y := fun t ↦ coords (q t)) hy (fun i ↦ hz i.1 i.2) using 1
  rw [Terminal.Paired.chart_range]
  ext z
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨t,ht⟩ := has_param a.point
    let s : D := ⟨⟨t,ht.class_eq ▸ (show classOf a.point ∈ S from ha)⟩,ht.good a.norm⟩
    have he : J s = a.point := (hJ s).unique ht
    have hn : Normalized a.point u (q s) := he ▸ hq s
    exact ⟨s,congrArg coords (hn.unique a.norm)⟩
  rintro ⟨s,rfl⟩
  have hs : classOf (J s) ∈ S := (hJ s).class_eq.symm ▸ s.val.property
  exact ⟨⟨⟨J s,q s,hq s⟩,hs⟩,rfl⟩

theorem constructible_fiber (a : Classes H) (u : Marks H) :
    ConstructibleSet (chart H (Space.J '' fiber a) u) := by
  apply constructible_chart (S := {a})
  rw [Moduli.Constructible,laws_singleton]
  exact orbit_constructible _

end TerminalGeometry.Presentation

end

end ChartConstructible

section ConjugatePresentation

/-!
# Coefficient conjugation intertwines presentations and radical laws
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

theorem conjugate_presents {p : Space H} {β : Law (radicalDim H)}
    (h : Presents H β p.J) :
    Presents H (conjugate σ β) (twistPoint σ p).J := by
  obtain ⟨hx,_,f,hi,hr,hm⟩ := h
  let e := quotientTwist σ p.J
  let g : Vec (radicalDim H) →ₗ[ℂ] (Trunc H ⧸ transport σ p.J) :=
    e.toLinearMap.comp (f.comp (twist σ (Fin (radicalDim H))).symm.toLinearMap)
  have hg (x) : g (twist σ _ x) = e (f x) := by
    simp only [g,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  refine ⟨conjugate_locus σ hx,(twistPoint σ p).mem,g,
    e.injective.comp (hi.comp (twist σ _).symm.injective),?_,?_⟩
  · change LinearMap.range g = quotientPower H (transport σ p.J) 1
    rw [← quotientTwist_power,← hr]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨v,rfl⟩ := (twist σ _).surjective x
      exact ⟨_,⟨v,rfl⟩,(hg v).symm⟩
    rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,hg v⟩
  intro x y
  obtain ⟨u,rfl⟩ := (twist σ _).surjective x
  obtain ⟨v,rfl⟩ := (twist σ _).surjective y
  rw [conjugate_mul]
  change g (twist σ _ (β u v)) = g (twist σ _ u) * g (twist σ _ v)
  rw [hg,hg,hg,hm]
  exact quotientTwist_mul σ p.J _ _

theorem classOf_twist (p : Space H) :
    classOf (twistPoint σ p) = twistOrder σ H (classOf p) := by
  change _ = twistClass σ (ofLaw (law p))
  rw [twistClass_law]
  exact classOf_eq (conjugate_presents σ (law_presents p))

end TerminalGeometry.Presentation

end

end ConjugatePresentation

section WordCoordinates

/-!
# Normalized word coordinates of one isomorphism class

Every usable choice of standard monomials is a chart of the same
dimension. Its field contains the field of moduli of the algebra.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}

def wordCoordinates (a : Classes H) (w : QuotIndex H → Word H) :=
  chart H (Space.J '' fiber a) (wordValue H ∘ w)

theorem mem_wordCoordinates :
    z ∈ wordCoordinates a w ↔ ∃ p q, classOf p = a ∧
      Normalized p (wordValue H ∘ w) q ∧ coords q = z := by
  rw [wordCoordinates,Terminal.Paired.chart_range]
  constructor
  · rintro ⟨⟨b,hb⟩,rfl⟩
    exact ⟨_,_,hb,b.norm,rfl⟩
  rintro ⟨p,q,h,hq,rfl⟩
  exact ⟨⟨⟨p,q,hq⟩,h⟩,rfl⟩

theorem exists_words (a : Classes H) : ∃ w, (wordCoordinates a w).Nonempty := by
  obtain ⟨p,hp⟩ := classOf_surjective H a
  obtain ⟨_,w,_,_,h⟩ := word_chart hp
  exact ⟨w,_,mem_wordCoordinates.mpr ⟨_,_,hp,h,rfl⟩⟩

theorem coordinates_form (hz : z ∈ wordCoordinates a w) (hf : Set.range z ⊆ k) :
    Descent.HasForm k a := by
  obtain ⟨p,q,h,hq,rfl⟩ := mem_wordCoordinates.mp hz
  exact form_of_stable h (hq.stable_iff.mpr hf)

theorem coordinates_moduli (k : Subfield ℂ) (hz : z ∈ wordCoordinates a w) :
    Set.range (code a) ⊆ fieldOf k (Set.range z) :=
  (code_mem k a).trans (moduliField_le_of_form (base_le k _)
    (coordinates_form hz (subset_fieldOf k _)))

theorem twist_coordinates (σ : ℂ ≃+* ℂ) (hz : z ∈ wordCoordinates a w) :
    σ ∘ z ∈ wordCoordinates (twistOrder σ H a) w := by
  obtain ⟨p,q,rfl,hq,rfl⟩ := mem_wordCoordinates.mp hz
  apply mem_wordCoordinates.mpr
  have ht := hq.twisted σ
  rw [show truncAut σ H ∘ (wordValue H ∘ w) = wordValue H ∘ w from
    funext fun i ↦ truncAut_word σ (w i)] at ht
  exact ⟨_,_,classOf_twist σ p,ht,funext (twistChart_coords σ q)⟩

theorem stable_coordinates (k : Subfield ℂ) (a : Classes H) (w : QuotIndex H → Word H) :
    Stable k (Set.range (code a)) (wordCoordinates a w) := by
  intro σ hσ z hz
  have he : twistOrder σ H a = a := by
    apply code_injective
    rw [code_twist]
    exact funext fun i ↦ hσ.2 _ (Set.mem_range_self i)
  exact he ▸ twist_coordinates σ hz

theorem add_coordinates (k : Subfield ℂ) (hz : z ∈ wordCoordinates a w) :
    count k a + rankAt k (Set.range (code a)) z = trSize k (Set.range z) := by
  rw [← code_rank,rankAt_add k (Set.finite_range _)]
  exact le_antisymm (trSize_le_of_subset k (Set.finite_range z)
    (Set.union_subset (coordinates_moduli k hz) (subset_fieldOf k _)))
    (trSize_mono k ((Set.finite_range _).union (Set.finite_range z)) Set.subset_union_right)

end TerminalGeometry.Presentation

end

end WordCoordinates

section PresentationSpectrum

/-!
# Parameter spectrum of an ideal in any nonempty word chart

The upper endpoint adds the presentation-orbit dimension to the
intrinsic count. Both bounds and the ambient availability condition
are necessary and sufficient.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}

variable (k : Subfield ℂ)

theorem coordinates_relative (hw : (wordCoordinates a w).Nonempty) (n : ℕ) :
    n ≤ fiberDimension a ∧ Available k (count k a + n) ↔
      ∃ z ∈ wordCoordinates a w, rankAt k (Set.range (code a)) z = n := by
  have hs := (stable_coordinates k a w).truncated (Set.finite_range _)
    (constructible_fiber a _) n
  have he : affineDim (wordCoordinates a w) = natDim (fiberDimension a) := chart_fiber hw
  rwa [he,natDim_le_natDim,code_rank] at hs

theorem coordinates_over (hw : (wordCoordinates a w).Nonempty) (n : ℕ) :
    (∃ z ∈ wordCoordinates a w, trSize k (Set.range z) = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨?_,trSize_available k (Set.finite_range _)⟩
    rw [← add_coordinates k hz]
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
      ((coordinates_relative k hw _).mpr ⟨z,hz,rfl⟩).1 _⟩
  rintro ⟨⟨hl,hu⟩,ha⟩
  obtain ⟨z,hz,he⟩ := (coordinates_relative k hw (n - count k a)).mp
    ⟨by omega,by rwa [Nat.add_sub_of_le hl]⟩
  exact ⟨z,hz,by rw [← add_coordinates k hz,he,Nat.add_sub_of_le hl]⟩

theorem coordinate_spectrum [Countable k] (hw : (wordCoordinates a w).Nonempty) (n : ℕ) :
    (∃ z ∈ wordCoordinates a w, trSize k (Set.range z) = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) := by
  rw [coordinates_over k hw,and_iff_left (available_countable k _)]

end TerminalGeometry.Presentation

end

end PresentationSpectrum

section ConjugateBasic

/-!
# Polynomial nonvanishing up to a field conjugation

The union of the conjugates of a principal open is the complement
of the common zeros of the conjugate polynomials.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry.Parameters

variable {ι : Type} (k : Subfield ℂ) (B : Set ℂ) (p : MvPolynomial ι ℂ)

def someConjugate :=
  {z : ι → ℂ | ∃ σ : ℂ ≃+* ℂ, Fixes k B σ ∧ eval (σ ∘ z) p ≠ 0}

theorem stable_someConjugate : Stable k B (someConjugate k B p) := by
  rintro σ hσ z ⟨τ,hτ,ht⟩
  refine ⟨σ.symm.trans τ,hσ.symm.trans hτ,?_⟩
  rwa [show ⇑(σ.symm.trans τ) ∘ (σ ∘ z) = τ ∘ z from
    funext fun i ↦ congrArg τ (σ.symm_apply_apply (z i))]

theorem eval_conjugate_zero (σ : ℂ ≃+* ℂ) (w : ι → ℂ) :
    eval w (map (σ.symm : ℂ →+* ℂ) p) = 0 ↔ eval (σ ∘ w) p = 0 := by
  have e := eval₂_comp (σ.symm : ℂ →+* ℂ) (σ ∘ w) p
  rw [show ⇑(σ.symm : ℂ →+* ℂ) ∘ (σ ∘ w) = w from
    funext fun i ↦ σ.symm_apply_apply (w i)] at e
  rw [eval_map,← e]
  exact map_eq_zero_iff σ.symm σ.symm.injective

theorem constructible_someConjugate : ConstructibleSet (someConjugate k B p) := by
  let F := {z : ι → ℂ | z ∉ someConjugate k B p}
  have he : someConjugate k B p = (zeroLocus (vanishingIdeal F))ᶜ := by
    ext z
    constructor
    · rintro ⟨σ,hσ,hn⟩ hz
      let q := map (σ.symm : ℂ →+* ℂ) p
      have test (w : ι → ℂ) : eval w q = 0 ↔ eval (σ ∘ w) p = 0 :=
        eval_conjugate_zero p σ w
      apply hn
      apply (test z).mp
      exact mem_zeroLocus_iff.mp hz q (mem_vanishingIdeal_iff.mpr fun w hw ↦
        (test w).mpr (by_contra fun h ↦ hw ⟨σ,hσ,h⟩))
    exact fun h ↦ by_contra fun hz ↦ h (zeroLocus_vanishingIdeal_le F hz)
  rw [he]
  exact (algebraic_zeroLocus _).constructible.compl

variable {k B} {S : Set (ι → ℂ)} [Fintype ι]

theorem Stable.open_rank (hs : Stable k B S) (hc : ConstructibleSet S) (hB : B.Finite)
    (hd : affineDim S ≤ affineDim {x ∈ S | eval x p ≠ 0}) (n : ℕ) :
    natDim n ≤ affineDim S ∧ Available k (trSize k B + n) ↔
      ∃ x ∈ S, eval x p ≠ 0 ∧ rankAt k B x = n := by
  let T := S ∩ someConjugate k B p
  have ht : Stable k B T := fun σ hσ x hx ↦
    ⟨hs σ hσ x hx.1,stable_someConjugate k B p σ hσ x hx.2⟩
  have he : affineDim S ≤ affineDim T := by
    apply hd.trans
    exact affineDim_mono fun x h ↦ ⟨h.1,_,Fixes.refl k B,h.2⟩
  constructor
  · rintro ⟨hn,ha⟩
    obtain ⟨x,⟨hx,σ,hσ,hp⟩,hr⟩ := (ht.truncated hB
      (hc.inter (constructible_someConjugate k B p)) n).mp ⟨hn.trans he,ha⟩
    have hfix : σ '' B = B := Set.image_congr (f := σ) (g := id)
      (fun z hz ↦ hσ.2 z hz) |>.trans (Set.image_id B)
    have hm := (hσ.mono (Set.empty_subset _)).rankAt_image B x
    rw [hfix] at hm
    exact ⟨_,hs σ hσ x hx,hp,hm.trans hr⟩
  rintro ⟨x,hx,_,hr⟩
  exact (hs.truncated hB hc n).mpr ⟨x,hx,hr⟩

end TerminalGeometry.Parameters

end

end ConjugateBasic

section LocalCoordinates

/-!
# Every nonempty open part of a presentation orbit has the full spectrum

We allow the open condition itself to have arbitrary complex coefficients.
The word basis can also be prescribed, provided it works somewhere.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters MvPolynomial
namespace TerminalGeometry.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}
variable {U : Set (Space H)}

theorem open_coordinate_dimension (p : ChartPoly H)
    (hn : ∃ x ∈ wordCoordinates a w, eval x p ≠ 0) :
    affineDim (wordCoordinates a w) ≤ affineDim {x ∈ wordCoordinates a w | eval x p ≠ 0} := by
  let u := wordValue H ∘ w
  obtain ⟨x,hx,hp⟩ := hn
  obtain ⟨q,f,hq,hf,rfl⟩ := mem_wordCoordinates.mp hx
  have hh : (fiber a ∩ basic u p).Nonempty := ⟨q,hq,(hf.mem_basic p).mpr hp⟩
  have hd := subset_closure_inter_of_isPreirreducible_of_isOpen (fiber_irreducible a).2
    (basic_open _ _) hh
  refine (chart_mono_closure hd u).trans (affineDim_mono ?_)
  rw [Terminal.Paired.chart_range]
  rintro _ ⟨⟨b,hb,ht⟩,rfl⟩
  exact ⟨mem_wordCoordinates.mpr ⟨_,_,hb,b.norm,rfl⟩,(b.norm.mem_basic p).mp ht⟩

theorem open_coordinate_test (hw : (wordCoordinates a w).Nonempty)
    (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) :
    ∃ f : ChartPoly H, (∃ x ∈ wordCoordinates a w, eval x f ≠ 0) ∧
      ∀ (p : Space H) (q : QuotMap H), Normalized p (wordValue H ∘ w) q →
        eval (coords q) f ≠ 0 → p ∈ U := by
  let u := wordValue H ∘ w
  obtain ⟨x,hx⟩ := hw
  obtain ⟨p,q,hp,hq,rfl⟩ := mem_wordCoordinates.mp hx
  have hh : (fiber a ∩ basic u 1).Nonempty := ⟨p,hp,(hq.mem_basic 1).mpr (by simp)⟩
  obtain ⟨p',hp',hu',q',hq',_⟩ := (fiber_irreducible a).2 U (basic u 1)
    ho (basic_open _ _) hn hh
  obtain ⟨f,hf,h⟩ := (open_iff_chart U).mp ho u ⟨p',q',hq'⟩ hu'
  exact ⟨f,⟨_,mem_wordCoordinates.mpr ⟨_,_,hp',hq',rfl⟩,hf⟩,
    fun p q hq ↦ h ⟨p,q,hq⟩⟩

theorem local_coordinates (k : Subfield ℂ) (hw : (wordCoordinates a w).Nonempty)
    (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) (n : ℕ) :
    (∃ p ∈ fiber a ∩ U, ∃ q, Normalized p (wordValue H ∘ w) q ∧
      trSize k (Set.range (coords q)) = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  constructor
  · rintro ⟨p,⟨hp,_⟩,q,hq,he⟩
    exact (coordinates_over k hw n).mp ⟨_,mem_wordCoordinates.mpr ⟨_,_,hp,hq,rfl⟩,he⟩
  rintro ⟨⟨hl,hu⟩,ha⟩
  obtain ⟨f,hf,h⟩ := open_coordinate_test hw ho hn
  have hr := (stable_coordinates k a w).open_rank f
    (constructible_fiber a _) (Set.finite_range _) (open_coordinate_dimension f hf)
    (n - count k a)
  have he : affineDim (wordCoordinates a w) = natDim (fiberDimension a) := chart_fiber hw
  rw [he,natDim_le_natDim,code_rank,Nat.add_sub_of_le hl] at hr
  obtain ⟨z,hz,hf',he'⟩ := hr.mp ⟨by omega,ha⟩
  obtain ⟨p,q,hp,hq,rfl⟩ := mem_wordCoordinates.mp hz
  exact ⟨p,⟨hp,h p q hq hf'⟩,q,hq,by rw [← add_coordinates k hz,he',Nat.add_sub_of_le hl]⟩

end TerminalGeometry.Presentation

end

end LocalCoordinates

section IdealSpectrum

/-!
# The intrinsic rank of a presentation

The maximal number of parameters of an ideal is the intrinsic class
count plus its presentation dimension, subject to the ambient bound.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

variable {H : HF} {a : Classes H} {p : Space H}
variable (k : Subfield ℂ)

theorem wordMap_mem (hp : p ∈ fiber a) :
    ∃ w, coords (wordMap p) ∈ wordCoordinates a w := by
  obtain ⟨w,hw⟩ := (has_word_map p).choose_spec
  exact ⟨w,mem_wordCoordinates.mpr ⟨_,_,hp,hw,rfl⟩⟩

theorem rank_bounds (hp : p ∈ fiber a) :
    idealRank k p ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧
      Available k (idealRank k p) := by
  obtain ⟨_,hz⟩ := wordMap_mem hp
  exact (coordinates_over k ⟨_,hz⟩ _).mp ⟨_,hz,rfl⟩

theorem local_ranks {U : Set (Space H)} (ho : IsOpen U)
    (hn : (fiber a ∩ U).Nonempty) (n : ℕ) :
    (∃ p ∈ fiber a ∩ U, idealRank k p = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact rank_bounds k hp.1
  intro h
  obtain ⟨w,hw⟩ := exists_words a
  obtain ⟨p,hp,f,hf,he⟩ := (local_coordinates k hw ho hn n).mpr h
  exact ⟨p,hp,(hf.ideal_rank k).trans he⟩

theorem ideal_spectrum (a : Classes H) (n : ℕ) :
    (∃ p ∈ fiber a, idealRank k p = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  simpa only [Set.inter_univ] using local_ranks k isOpen_univ
    (show (fiber a ∩ Set.univ).Nonempty by rw [Set.inter_univ]; exact fiber_nonempty a) n

theorem maximal_rank [Countable k] (a : Classes H) :
    ∃ p ∈ fiber a, idealRank k p = count k a + fiberDimension a :=
  (ideal_spectrum k a _).mpr ⟨⟨Nat.le_add_right _ _,le_rfl⟩,available_countable k _⟩

theorem minimal_rank (a : Classes H) :
    ∃ p ∈ fiber a, idealRank k p = count k a := by
  refine (ideal_spectrum k a _).mpr ⟨⟨le_rfl,Nat.le_add_right _ _⟩,?_⟩
  rw [← code_rank]
  exact trSize_available k (Set.finite_range _)

end TerminalGeometry.Presentation

end

end IdealSpectrum

section StabilizerRank

/-!
# A lower bound on the linear stabilizer

The dimension of the space of generator images is bounded by that
of the linear stabilizer plus the free higher-order corrections.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H} {A : LocalModel} (Q : QuotientMap a A)

def generatorSpace :
    (stabilizer a × (Fin (embDim H) → powerSpace A 2)) →ₗ[ℂ]
      (Fin (embDim H) → A.carrier) where
  toFun x i := Q.π (lin H (x.1.val i)) + (x.2 i).val
  map_add' u v := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add]
    abel
  map_smul' c u := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      RingHom.id_apply,map_smul,smul_add]

include Q in
theorem derivation_bound (h : Shape H r) (ha : HasHilbert A H) :
    finrank ℂ (Derivation ℂ A.carrier A.carrier) ≤
      finrank ℂ (stabilizer a) + embDim H * (H.drop 2).sum := by
  have hr : LinearMap.range (generatorValues Q.π) ≤ LinearMap.range (generatorSpace Q) := by
    rintro _ ⟨D,rfl⟩
    obtain ⟨T,ht⟩ := Q.linear_parts D
    have hs := stabilizes h Q D T ht
    choose z hz he using ht
    refine ⟨(⟨T,hs⟩,fun i ↦ ⟨_,Q.in_square (hz i)⟩),?_⟩
    funext i
    exact (map_add Q.π _ _).symm.trans (he i).symm
  rw [← LinearMap.finrank_range_of_inj (generatorValues_injective Q.π Q.onto)]
  refine (Submodule.finrank_mono hr).trans ((generatorSpace Q).finrank_range_le.trans ?_)
  simp [Module.finrank_prod,Module.finrank_pi_fintype,ha.power_rank]

theorem stabilizer_rank (h : Shape H r) {b : Classes H} (hp : classOf a = b) :
    embDim H ^ 2 ≤ fiberDimension b + finrank ℂ (stabilizer a) := by
  obtain ⟨π,hs,hm,hk⟩ := projection_of_point hp
  let P : QuotientMap a b.out.val := ⟨π,hs,hk,hm⟩
  have he : fiberDimension (Quotient.mk (algebraIsomorphism H) b.out) +
      finrank ℂ (Derivation ℂ b.out.val.carrier b.out.val.carrier) =
        embDim H * radicalDim H := (intrinsic_dimensions b.out.property).2
  have hr : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa only [radicalDim,embDim,List.drop_one] using drop_sum_eq H 1
  rw [Quotient.out_eq,hr,mul_add,← sq] at he
  have := derivation_bound P h b.out.property
  omega

end TerminalGeometry.Terminal.Flow

end

end StabilizerRank

section ClassLoss

/-!
# From invariant planes to isomorphism classes

A maximum-rank ideal contributes the orbit dimension. A general
stabilizing field contributes at least its complementary dimension.
Hence all field entries disappear from the estimate.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {l : ℕ} {T : Square (embDim H)}

theorem class_loss (h : Shape H r) (k : Subfield ℂ) (hr : r ≤ lastSize H)
    {x : Classes H} (hx : fiberDimension x < embDim H ^ 2 - 1)
    (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1) :
    count k x + l*r ≤ r * lastSize H + l^2/2 := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,ht,hn,hf⟩ := fresh_matrix ⊥ (Set.finite_range (coords (wordMap p)))
    (stabilizer p) (by omega)
  obtain ⟨Z,hz,hc,hu⟩ := relation_loss h ⊥ hr ht hn hl
  have hj := joint_bound ⊥ hz hu
  have hb := (trSize_le ⊥ (entries_finite T)).trans (entries_size T)
  unfold idealRank at he
  have := count_antitone x (show (⊥ : Subfield ℂ) ≤ k from bot_le)
  omega

end TerminalGeometry.Terminal.Flow

end

end ClassLoss

section ClassLayers

/-!
# Keeping both the matrix and the plane in the parameter count

The same operator controls every choice of j, from one up to the
smaller of the relation and output dimensions.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {u : ℕ} {T : Square (embDim H)}

theorem class_leading (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t s : ℂ) (c : ℕ), ¬ Scalar T ∧
      remainder (induced h.degree T) t s ≤ finrank ℂ ((induced h.degree T).eigenspace t) ∧
      Leading (finrank ℂ ((induced h.degree T).eigenspace t))
        (remainder (induced h.degree T) t s) r (lastSize H) c ∧
      count k x + embDim H ^ 2 ≤ trSize ⊥ (entries T) + c := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,ht,hn,hf⟩ := fresh_matrix ⊥ (Set.finite_range (coords (wordMap p)))
    (stabilizer p) (by omega)
  letI := (forms_size (embDim H) (lastDegree H)).1
  obtain ⟨t,s,c,hu,hl,hc⟩ := relation_leading h ⊥ ht
  refine ⟨T,t,s,c,hn,(remainder_le _ _ _).trans (hu s),hl,?_⟩
  unfold idealRank at he
  have := count_antitone x (show (⊥ : Subfield ℂ) ≤ k from bot_le)
  omega

theorem class_layers (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t : ℂ) (c : ℕ), ¬ Scalar T ∧
      Layers (finrank ℂ ((induced h.degree T).eigenspace t)) r (lastSize H) c ∧
      count k x + embDim H ^ 2 ≤ trSize ⊥ (entries T) + c := by
  obtain ⟨T,t,_,c,ht,hv,hl,hc⟩ := class_leading h k hx
  exact ⟨T,t,c,ht,hl.layers hv,hc⟩

theorem simultaneous (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t : ℂ), ¬ Scalar T ∧ ∀ j ≤ min r (lastSize H),
      count k x + embDim H ^ 2 + j * monomialCount (embDim H) (lastDegree H) + j ≤
        trSize ⊥ (entries T) + r * lastSize H +
          j * finrank ℂ ((induced h.degree T).eigenspace t) + j^2 := by
  obtain ⟨T,t,c,ht,hl,hc⟩ := class_layers h k hx
  refine ⟨T,t,ht,fun j hj ↦ ?_⟩
  have := hl.saving (le_min_iff.mp hj).1 (le_min_iff.mp hj).2
  rw [← h.slots,add_comm (lastSize H) r]
  omega

end TerminalGeometry.Terminal.Flow

end

end ClassLayers

section UnifiedQuadrics

/-!
# Uniform quadratic estimate for relation planes of any dimension

For four or more generators the first two drops suffice as soon as
both sides have dimension at least two. The ternary net uses the
same joint estimate together with the cyclic bound.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.Terminal.Flow TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem plane_saving (hd : lastDegree H = 2) (hn : 4 ≤ embDim H)
    (hr : 2 ≤ r) (hq : 2 ≤ lastSize H) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have he := Quadrics.quadratic_drops hd h.degree ⊥ T ht hn t s
  have hp := hl.plane hv hr hq
  rw [← h.slots,add_comm (lastSize H) r] at he
  dsimp only at he
  omega

theorem ternary_saving (hd : lastDegree H = 2) (hn : embDim H = 3)
    (hr : r = 3) (hq : lastSize H = 3) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have he := Quadrics.two_drops hd h.degree ⊥ T t s
  have he' : trSize ⊥ (Flow.entries T) + finrank ℂ ((induced h.degree T).eigenspace t) +
      remainder (induced h.degree T) t s ≤ (embDim H)^2 + 2 := by split_ifs at he <;> omega
  have hu := Quadrics.codim hd h.degree T ht t
  have hs : monomialCount (embDim H) (lastDegree H) = 6 := by rw [hn,hd]; rfl
  have hp := hl.net hr hq (by omega) hv
  have hne : embDim H ^ 2 = 9 := by rw [hn]; decide
  rw [hr,hq]
  by_cases hh : trSize ⊥ (Flow.entries T) ≤ 6
  · omega
  have ha (a : ℂ) : finrank ℂ ((letters T).eigenspace a) ≤ 1 := by
    have := eigenspace_cost ⊥ T a
    by_contra! hg
    have := Nat.pow_le_pow_left (show 2 ≤ finrank ℂ ((letters T).eigenspace a) from hg) 2
    omega
  have := Quadrics.cyclic_pair hd h.degree T ha t s
  omega

end TerminalGeometry.Terminal.Shape

end

end UnifiedQuadrics

section QuadraticRange

/-!
# Where the product exceeds the square of the embedding dimension
-/
open HilbertModality
namespace TerminalGeometry.Terminal.Quadrics

theorem above_square {n r q : ℕ} (hs : q+r = monomialCount n 2)
    (hp : n^2 < r*q) :
    (min r q = 2 ∧ 5 ≤ n) ∨ (3 ≤ min r q ∧ 4 ≤ n) := by
  have he := twice n
  have hm : 2 ≤ min r q := by
    by_contra! hh
    rcases show r = 0 ∨ q = 0 ∨ r = 1 ∨ q = 1 by omega with h|h|h|h
    all_goals simp only [h,mul_one,one_mul,mul_zero,zero_mul] at hp hs
    all_goals nlinarith
  rcases hm.eq_or_lt with h2|h3
  · left
    refine ⟨h2.symm,?_⟩
    rcases show r = 2 ∨ q = 2 by omega with h|h <;> rw [h] at hp hs <;> omega
  right
  refine ⟨h3,?_⟩
  by_contra! hn
  have hle : n^2 ≤ 9 := by nlinarith
  have hr : r = 3 := by omega
  have hq : q = 3 := by omega
  rw [hr,hq] at hp
  omega

end TerminalGeometry.Terminal.Quadrics

end QuadraticRange

section QuadraticCases

/-!
# The three possibilities for quadrics at and above the square
-/
open HilbertModality
namespace TerminalGeometry.Terminal.Quadrics

theorem at_square {n r q : ℕ} (hn : 0 < n) (hs : q+r = monomialCount n 2)
    (hp : n^2 ≤ r*q) :
    (n = 3 ∧ r = 3 ∧ q = 3) ∨
    (min r q = 2 ∧ 4 ≤ n) ∨ (3 ≤ min r q ∧ 4 ≤ n) := by
  rcases hp.eq_or_lt with he|he
  · have ht := twice n
    have hm : 2 ≤ min r q := by
      by_contra! hh
      rcases show r = 0 ∨ q = 0 ∨ r = 1 ∨ q = 1 by omega with h|h|h|h
      all_goals simp only [h,mul_one,one_mul,mul_zero,zero_mul] at he hs
      all_goals nlinarith
    by_cases h4 : 4 ≤ n
    · omega
    have hle : n^2 ≤ 9 := by nlinarith
    rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with hn'|hn'|hn'
    all_goals subst n
    · omega
    · omega
    rcases show r = 2 ∨ q = 2 ∨ r = 3 ∧ q = 3 by omega with hr|hq|hh
    · rw [hr] at he
      omega
    · rw [hq] at he
      omega
    exact .inl ⟨rfl,hh⟩
  rcases above_square hs he with h|h <;> omega

end TerminalGeometry.Terminal.Quadrics

end QuadraticCases
