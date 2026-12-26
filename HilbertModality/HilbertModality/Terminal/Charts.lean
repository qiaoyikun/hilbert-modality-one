import HilbertModality.Terminal.Generic
import HilbertModality.Terminal.Kernels
import HilbertModality.Truncation
import Mathlib.RingTheory.Ideal.Quotient.Operations

section SemilinearQuotient

/-!
# Semilinear equivalences and images of ideals under scalar extension
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (e : A ≃+* B) (hc : ∀ c, e (algebraMap ℂ A c) = algebraMap ℂ B (σ c))

include hc

def asSemilinear : A ≃ₛₗ[(σ : ℂ →+* ℂ)] B where
  __ := e.toEquiv
  map_add' := e.map_add
  map_smul' c x := by
    change e (c • x) = σ c • e x
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,hc]

theorem quotient_scalar {I : Ideal A} {J : Ideal B} (h : J = Ideal.map e.toRingHom I) (c : ℂ) :
    Ideal.quotientEquiv I J e h (algebraMap ℂ (A ⧸ I) c) = algebraMap ℂ (B ⧸ J) (σ c) := by
  rw [← Ideal.Quotient.mk_algebraMap,Ideal.quotientEquiv_mk,hc,Ideal.Quotient.mk_algebraMap]

theorem map_restrict (P : Ideal A) :
    Submodule.map (asSemilinear σ e hc).toLinearMap (P.restrictScalars ℂ) =
      (Ideal.map e.toRingHom P).restrictScalars ℂ := by
  ext y
  exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).symm

omit hc [Algebra ℂ A] [Algebra ℂ B] in
theorem quotient_map (I : Ideal A) (J : Ideal B) (h : J = Ideal.map e.toRingHom I)
    (P : Ideal A) :
    Ideal.map (Ideal.quotientEquiv I J e h).toRingHom (Ideal.map (Ideal.Quotient.mk I) P) =
      Ideal.map (Ideal.Quotient.mk J) (Ideal.map e.toRingHom P) := by
  rw [Ideal.map_map,Ideal.map_map]
  have he : (Ideal.quotientEquiv I J e h).toRingHom.comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk J).comp e.toRingHom := by
    ext x
    exact Ideal.quotientEquiv_mk I J e h x
  rw [he]

omit hc [Algebra ℂ A] [Algebra ℂ B] in
theorem mem_map_equiv {I : Ideal A} {x : A} :
    e x ∈ Ideal.map e.toRingHom I ↔ x ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨y,hy,he⟩ ↦ (e.injective he) ▸ hy, fun hx ↦ ⟨x,hx,rfl⟩⟩

end TerminalGeometry.Presentation

end

end SemilinearQuotient

section ConjugateIdeal

/-!
# Coefficient conjugation preserves the presentation locus
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

def transport (J : Ideal (Trunc H)) := Ideal.map (truncAut σ H).toRingHom J

def truncTwist (H : HF) : Trunc H ≃ₛₗ[(σ : ℂ →+* ℂ)] Trunc H :=
  asSemilinear σ _ (truncAut_scalar σ H)

def quotientAut (J : Ideal (Trunc H)) : (Trunc H ⧸ J) ≃+* (Trunc H ⧸ transport σ J) :=
  Ideal.quotientEquiv _ _ (truncAut σ H) rfl

def quotientTwist (J : Ideal (Trunc H)) :
    (Trunc H ⧸ J) ≃ₛₗ[(σ : ℂ →+* ℂ)] (Trunc H ⧸ transport σ J) :=
  asSemilinear σ (quotientAut σ J) (quotient_scalar σ _ (truncAut_scalar σ H) rfl)

theorem mem_transport (J : Ideal (Trunc H)) (x : Trunc H) :
    truncAut σ H x ∈ transport σ J ↔ x ∈ J :=
  mem_map_equiv (truncAut σ H)

theorem quotientTwist_mul (J : Ideal (Trunc H)) (x y : Trunc H ⧸ J) :
    quotientTwist σ J (x*y) = quotientTwist σ J x * quotientTwist σ J y :=
  map_mul (quotientAut σ J) x y

set_option synthInstance.maxHeartbeats 80000 in
theorem quotientTwist_power (J : Ideal (Trunc H)) (n : ℕ) :
    (quotientPower H J n).map (quotientTwist σ J).toLinearMap =
      quotientPower H (transport σ J) n := by
  rw [quotientPower,quotientPower,quotientTwist,map_restrict,quotientAut,
    quotient_map,truncAut_power]

theorem quotientTwist_rank (J : Ideal (Trunc H)) (n : ℕ) :
    finrank ℂ (quotientPower H (transport σ J) n) = finrank ℂ (quotientPower H J n) :=
  letI := finiteDimensional_trunc H
  (semilinear_finrank σ ((quotientTwist σ J).ofSubmodules _ _
    (quotientTwist_power σ J n))).symm

set_option synthInstance.maxHeartbeats 80000 in
def twistPoint (p : Space H) : Space H where
  J := transport σ p.J
  mem := by
    refine ⟨p.mem.1,?_,fun i hi he ↦ ?_⟩
    · exact (Ideal.map_mono (f := (truncAut σ H).toRingHom) p.mem.2.1).trans
        (truncAut_power σ H 2).le
    rw [quotientTwist_rank]
    exact p.mem.2.2 i hi he

end TerminalGeometry.Presentation

end

end ConjugateIdeal

section FormTransport

/-!
# Transporting terminal planes of equations

A matrix defined over the base commutes with coefficient transport.
A relation plane invariant under transport determines a fixed ideal,
even if its individual basis vectors are moved.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable (hd : 2 ≤ lastDegree H) (T : Square (embDim H))

def formTransport (n d : ℕ) : Coordinates.Transport (Forms n d) ↥(Exponents n d) where
  read := formCoeffs n d
  injective := coeffs_injective n d
  act := conjugate
  coord σ f i := MvPolynomial.coeff_map σ.toRingHom f.val i.val

theorem induced_commutes (σ : ℂ ≃+* ℂ) (ht : ∀ i j, σ (T i j) = T i j) :
    (formTransport _ _).commutes (induced hd T) σ :=
  fun _ ↦ Subtype.ext (field_commutes σ ht _)

variable {a : Space H}

theorem induced_preserves (h : Shape H r) (ht : T ∈ stabilizer a) :
    ∀ f ∈ relations a, induced h.degree T f ∈ relations a := by
  intro f hf
  exact (relation_mem _ _).mpr (ht ⟨f,hf⟩)

theorem stable_relations (h : Shape H r) {σ : ℂ ≃+* ℂ}
    (hs : (formTransport _ _).preserves σ (relations a)) :
    twistPoint σ a = a := by
  have hi : relations (twistPoint σ a) ≤ relations a := by
    intro f hf
    let g := conjugate σ.symm f
    have he : conjugate σ g = f :=
      Subtype.ext ((polyAut σ _).apply_symm_apply f.val)
    rw [← he]
    apply hs
    rw [relation_mem]
    apply (mem_transport σ _ _).mp
    rw [relation_mem] at hf
    have ht : truncAut σ H (proj H g.val) = proj H f.val :=
      (truncAut_mk σ _).trans (congrArg (proj H) (congrArg Subtype.val he))
    rw [ht]
    exact hf
  have he := Submodule.eq_of_le_of_finrank_le hi (by rw [relations_dim h,relations_dim h])
  apply h.plane_injective
  exact (Submodule.map_injective_of_injective
    (f := (homogeneousEquiv H).symm.toLinearMap) (homogeneousEquiv H).symm.injective) he

end TerminalGeometry.Terminal.Flow

end

end FormTransport

section FixedPresentation

/-!
# A presentation fixed over a subfield

The same ideal is required to work for every coefficient automorphism.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

def StableOver (k : Subfield ℂ) (p : Space H) :=
  ∀ τ, Fixes k ∅ τ → twistPoint τ p = p

theorem point_fixed_iff (p : Space H) :
    twistPoint σ p = p ↔ ∀ x, truncAut σ H x ∈ p.J ↔ x ∈ p.J := by
  constructor
  · intro h x
    have e : truncAut σ H x ∈ (twistPoint σ p).J ↔ x ∈ p.J := mem_transport σ p.J x
    rwa [h] at e
  intro h
  apply Space.ext
  apply Ideal.ext
  intro y
  obtain ⟨x,rfl⟩ := (truncAut σ H).surjective y
  exact (mem_transport σ p.J x).trans (h x).symm

theorem commutes_of_variables {A : Type} [CommRing A] [Algebra ℂ A]
    (π : Trunc H →ₐ[ℂ] A) (e : A ≃ₛₗ[(σ : ℂ →+* ℂ)] A)
    (hm : ∀ a b, e (a*b) = e a * e b)
    (hv : ∀ i, e (π (truncVar H i)) = π (truncVar H i)) (x : Trunc H) :
    e (π x) = π (truncAut σ H x) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c =>
    change e (π (algebraMap ℂ (Trunc H) c)) = π (truncAut σ H (algebraMap ℂ (Trunc H) c))
    rw [truncAut_scalar,π.commutes,π.commutes]
    let E : A ≃+* A := ⟨e.toEquiv,hm,e.map_add⟩
    rw [Algebra.algebraMap_eq_smul_one,LinearEquiv.map_smulₛₗ,show e 1 = 1 from E.map_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul]
    change e (π (_ * truncVar H i)) = π (truncAut σ H (_ * truncVar H i))
    rw [map_mul,hm,hp,hv,map_mul,truncAut_var,map_mul]

theorem point_fixed_of_generators {A : Type} [CommRing A] [Algebra ℂ A] {p : Space H}
    (π : Trunc H →ₐ[ℂ] A) (hp : p.J = RingHom.ker π)
    (e : A ≃ₛₗ[(σ : ℂ →+* ℂ)] A) (hm : ∀ a b, e (a*b) = e a * e b)
    (hv : ∀ i, e (π (truncVar H i)) = π (truncVar H i)) :
    twistPoint σ p = p := by
  rw [point_fixed_iff]
  intro x
  rw [hp,RingHom.mem_ker,RingHom.mem_ker,← commutes_of_variables σ π e hm hv]
  exact map_eq_zero_iff _ e.injective

end TerminalGeometry.Presentation

end

end FixedPresentation

section ConjugateChart

/-!
# A test in any word chart for an ideal to be defined over a subfield

Changing the scalar field acts entry by entry on word coordinates.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {p : Space H} {u : Marks H} {q : QuotMap H}

def twistChart (q : QuotMap H) : QuotMap H :=
  (twist σ (QuotIndex H)).toLinearMap.comp (q.comp (truncTwist σ H).symm.toLinearMap)

theorem twistChart_apply (q : QuotMap H) (x : Trunc H) :
    twistChart σ q (truncAut σ H x) = twist σ _ (q x) := by
  change twist σ _ (q ((truncTwist σ H).symm (truncTwist σ H x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem Normalized.twisted (h : Normalized p u q) :
    Normalized (twistPoint σ p) (truncAut σ H ∘ u) (twistChart σ q) := by
  constructor
  · intro i
    rw [Function.comp_apply,twistChart_apply,h.1,twist_basis]
  intro y
  obtain ⟨x,rfl⟩ := (truncAut σ H).surjective y
  rw [twistChart_apply,map_eq_zero_iff _ (twist σ _).injective,h.2]
  exact (mem_transport σ p.J x).symm

theorem twistChart_coords (q : QuotMap H) (i : ChartIndex H) :
    coords (twistChart σ q) i = σ (coords q i) := by
  have he := twistChart_apply σ q (wordValue H i.1)
  rw [truncAut_word] at he
  exact congrFun he i.2

theorem Normalized.twist_eq (h : Normalized p u q) (hp : twistPoint σ p = p)
    (hu : ∀ i, truncAut σ H (u i) = u i) :
    twistChart σ q = q := by
  have ht := h.twisted σ
  rw [hp,show truncAut σ H ∘ u = u from funext hu] at ht
  exact ht.unique h

variable {k : Subfield ℂ} {w : QuotIndex H → Word H}

theorem Normalized.coordinate_mem (h : Normalized p (wordValue H ∘ w) q)
    (hp : StableOver k p) {x : Trunc H} (hx : ∀ τ, Fixes k ∅ τ → truncAut τ H x = x)
    (i : QuotIndex H) : q x i ∈ k := by
  refine fixed_iff_mem.mp fun τ hτ ↦ ?_
  have he := twistChart_apply τ q x
  rw [hx τ hτ,h.twist_eq τ (hp τ hτ) (fun i ↦ truncAut_word τ (w i))] at he
  exact congrFun he.symm i

theorem Normalized.stable_iff (h : Normalized p (wordValue H ∘ w) q) :
    StableOver k p ↔ Set.range (coords q) ⊆ k := by
  constructor
  · rintro hp _ ⟨i,rfl⟩
    exact h.coordinate_mem hp (fun τ _ ↦ truncAut_word τ i.1) i.2
  intro hc τ hτ
  apply Space.ext
  refine chart_ideal_unique (z := coords q) (h.twisted τ).2 ?_ h.2 (fun _ _ ↦ rfl)
  intro v i
  exact (hτ.1 _ (hc ⟨(v,i),rfl⟩)).symm.trans (twistChart_coords τ q (v,i)).symm

end TerminalGeometry.Presentation

end

end ConjugateChart

section FormToIdeal

/-!
# A finite free form gives a single invariant minimal presentation
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {k : Subfield ℂ} {a : Classes H}

theorem stable_of_form (ha : Descent.HasForm k a) :
    ∃ p : Space H, classOf p = a ∧ StableOver k p := by
  obtain ⟨t,B,hB⟩ := ha.record
  obtain ⟨F⟩ := RadicalFrame.nonempty (rep_models a)
  obtain ⟨π,hs,hm,hv⟩ := projection_from_basis a.out.property B F
  obtain ⟨p,hp,he⟩ := point_of_projection (a := a) hs hm
  refine ⟨p,he,fun τ hτ ↦ ?_⟩
  have hmul := twistOn_mul τ B (fun i j l ↦ algebraMap k ℂ (t.2 i j l)) hB
    (fun i j l ↦ hτ.1 _ (t.2 i j l).property)
  apply point_fixed_of_generators τ π hp _ hmul
  intro i
  obtain ⟨j,hj⟩ := hv i
  rw [hj]
  exact radPart_fixed τ F _ hmul (twistOn_basis τ B j)

end TerminalGeometry.Presentation

end

end FormToIdeal

section PointProjection

/-!
# Quotient coordinates on any chosen representative of a class
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF}

theorem projection_of_point {b : Space H} {a : Classes H} (ha : classOf b = a) :
    ∃ π : Trunc H →ₐ[ℂ] a.out.val.carrier, Function.Surjective π ∧
      Ideal.map π (plusIdeal H) = maximal a.out.val ∧ ∀ t, π t = 0 ↔ t ∈ b.J := by
  obtain ⟨f,hf,_,hm⟩ := a.out.property.exists_trunc_projection
  obtain ⟨c,hc,he⟩ := point_of_projection (a := a) hf hm
  obtain ⟨σ,hσ⟩ := (mem_fiber_iff c b).mp (he.trans ha.symm)
  refine ⟨f.comp σ.toAlgHom,hf.comp σ.surjective,?_,fun t ↦ ?_⟩
  · rw [← map_plusIdeal σ] at hm
    change Ideal.map f.toRingHom (Ideal.map σ.toRingEquiv.toRingHom (plusIdeal H)) = _ at hm
    rw [Ideal.map_map] at hm
    exact hm
  change f (σ t) = 0 ↔ _
  rw [← RingHom.mem_ker,← hc,hσ,
    Ideal.mem_map_iff_of_surjective σ.toRingEquiv.toRingHom σ.surjective]
  exact ⟨fun ⟨w,hw,he'⟩ ↦ (σ.injective he') ▸ hw,fun ht ↦ ⟨_,ht,rfl⟩⟩


theorem binary_generators {L : HF} {a : Classes (1::2::L)}
    {π : Trunc (1::2::L) →ₐ[ℂ] a.out.val.carrier}
    (hm : Ideal.map π (plusIdeal (1::2::L)) = maximal a.out.val) :
    Binary.Gen a.out.val (π (truncVar (1::2::L) (0 : Fin 2)))
      (π (truncVar (1::2::L) (1 : Fin 2))) := by
  let p : Fin 2 → a.out.val.carrier := fun i ↦ π (truncVar (1::2::L) i)
  have he : maximal a.out.val = Ideal.span ({p 0,p 1} : Set a.out.val.carrier) := by
    rw [← hm,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
    apply congrArg Ideal.span
    change Set.range p = _
    ext z
    simp [Fin.exists_fin_two,eq_comm]
  change Binary.Gen _ (p 0) (p 1)
  exact ⟨by rw [he]; exact Ideal.subset_span (by simp),
    by rw [he]; exact Ideal.subset_span (by simp),
    fun z hz ↦ Ideal.mem_span_pair.mp (he ▸ hz)⟩

end TerminalGeometry.Presentation

end

end PointProjection

section IdealToForm

/-!
# Finite free descent is equivalent to a rational minimal presentation

The chosen word basis need not contain the empty word. Its coordinates
and those of each product lie in the ground field by invariance.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {p : Space H} {a : Classes H} {k : Subfield ℂ}

theorem word_chart (ha : classOf p = a) :
    ∃ (π : Trunc H →ₐ[ℂ] a.out.val.carrier) (w : QuotIndex H → Word H)
      (B : Basis (QuotIndex H) ℂ a.out.val.carrier),
      (∀ i, B i = π (wordValue H (w i))) ∧
      Normalized p (wordValue H ∘ w) (B.equivFun.toLinearMap.comp π.toLinearMap) := by
  obtain ⟨π,hs,_,hp⟩ := projection_of_point ha
  have hu : Submodule.span ℂ (Set.range (π.toLinearMap ∘ wordValue H)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,wordValue_span,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hs
  obtain ⟨w,B,hB⟩ := select_basis _ hu a.out.property.finrank
  refine ⟨π,w,B,hB,?_,?_⟩
  · intro i
    change B.equivFun ((π.toLinearMap ∘ wordValue H) (w i)) = _
    rw [← hB]
    funext j
    by_cases h : i = j
    · subst j
      simp [Basis.equivFun_self,basisVector]
    simp [Basis.equivFun_self,basisVector,h,Pi.single_eq_of_ne (Ne.symm h)]
  intro x
  change B.equivFun (π x) = 0 ↔ _
  rw [map_eq_zero_iff _ B.equivFun.injective,hp]

theorem form_of_stable (ha : classOf p = a) (hp : StableOver k p) :
    Descent.HasForm k a := by
  obtain ⟨π,w,B,hB,h⟩ := word_chart ha
  have hr (z : Trunc H) (hz : ∀ τ, Fixes k ∅ τ → truncAut τ H z = z) (i : QuotIndex H) :
      B.repr (π z) i ∈ k := h.coordinate_mem hp hz i
  have hc : Descent.coefficients B ⊆ k := by
    rintro _ (⟨i,rfl⟩|⟨⟨i,j,l⟩,rfl⟩)
    · simpa only [map_one] using hr 1 (fun τ _ ↦ map_one _) i
    change B.repr (B i * B j) l ∈ k
    rw [hB,hB,← map_mul]
    exact hr _ (fun τ _ ↦ by rw [map_mul,truncAut_word,truncAut_word]) l
  obtain ⟨R,_,_,hC,e⟩ := Descent.descend_basis B k hc
  exact ⟨R,inferInstance,inferInstance,radicalDim H+1,hC,e⟩

theorem form_iff_stable :
    Descent.HasForm k a ↔ ∃ p : Space H, classOf p = a ∧ StableOver k p :=
  ⟨stable_of_form,fun ⟨_,ha,hp⟩ ↦ form_of_stable ha hp⟩

theorem form_iff_word_chart :
    Descent.HasForm k a ↔ ∃ (p : Space H) (w : QuotIndex H → Word H) (q : QuotMap H),
      classOf p = a ∧ Normalized p (wordValue H ∘ w) q ∧ Set.range (coords q) ⊆ k := by
  constructor
  · intro h
    obtain ⟨p,ha,hp⟩ := stable_of_form h
    obtain ⟨π,w,B,_,hn⟩ := word_chart ha
    exact ⟨p,w,_,ha,hn,hn.stable_iff.mp hp⟩
  rintro ⟨p,w,q,ha,hn,hq⟩
  exact form_of_stable ha (hn.stable_iff.mpr hq)

end TerminalGeometry.Presentation

end

end IdealToForm

section PresentationField

/-!
# The field and rank of an individual presentation ideal

Changing from one word basis to another leaves the generated field
unchanged, even before taking algebraic closure.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

variable {H K : HF} {p : Space H} {q : Space K} {k L : Subfield ℂ}

theorem has_word_map (p : Space H) :
    ∃ f, ∃ w, Normalized p (wordValue H ∘ w) f := by
  obtain ⟨_,w,_,_,hn⟩ := word_chart (p := p) rfl
  exact ⟨_,w,hn⟩

def wordMap (p : Space H) := (has_word_map p).choose

theorem stable_coordinates_iff :
    StableOver k p ↔ Set.range (coords (wordMap p)) ⊆ k := by
  obtain ⟨w,hw⟩ := (has_word_map p).choose_spec
  exact hw.stable_iff

def idealField (k : Subfield ℂ) (p : Space H) : Subfield ℂ :=
  (IntermediateField.adjoin k (Set.range (coords (wordMap p)))).toSubfield

def idealRank (k : Subfield ℂ) (p : Space H) : ℕ :=
  trSize k (Set.range (coords (wordMap p)))

theorem idealField_le :
    idealField k p ≤ L ↔ k ≤ L ∧ StableOver L p := by
  rw [stable_coordinates_iff]
  constructor
  · intro h
    refine ⟨fun z hz ↦ h (IntermediateField.algebraMap_mem _ (⟨z,hz⟩ : k)),
      fun z hz ↦ h (IntermediateField.subset_adjoin _ _ hz)⟩
  rintro ⟨hk,hs⟩
  exact IntermediateField.adjoin_le_subfield k _ (by rintro _ ⟨z,rfl⟩; exact hk z.property) hs

theorem stable_idealField (k : Subfield ℂ) (p : Space H) : StableOver (idealField k p) p :=
  (idealField_le.mp le_rfl).2

theorem field_congr (k : Subfield ℂ) (he : ∀ L, StableOver L p ↔ StableOver L q) :
    idealField k p = idealField k q := by
  apply le_antisymm
  · rw [idealField_le,he]
    exact idealField_le.mp le_rfl
  rw [idealField_le,← he]
  exact idealField_le.mp le_rfl

theorem rank_congr (k : Subfield ℂ) (he : ∀ L, StableOver L p ↔ StableOver L q) :
    idealRank k p = idealRank k q := by
  apply le_antisymm
  · apply trSize_le_of_subset k (Set.finite_range _)
    rw [← stable_coordinates_iff,he,stable_coordinates_iff]
    exact subset_fieldOf k _
  apply trSize_le_of_subset k (Set.finite_range _)
  rw [← stable_coordinates_iff,← he,stable_coordinates_iff]
  exact subset_fieldOf k _

variable {f : QuotMap H} {w : QuotIndex H → Word H}

theorem Normalized.ideal_field (hf : Normalized p (wordValue H ∘ w) f) (k : Subfield ℂ) :
    idealField k p = (IntermediateField.adjoin k (Set.range (coords f))).toSubfield := by
  refine le_antisymm (idealField_le.mpr ⟨?_,hf.stable_iff.mpr
    (IntermediateField.subset_adjoin _ _)⟩) ?_
  · exact fun z hz ↦ IntermediateField.algebraMap_mem _ (⟨z,hz⟩ : k)
  exact IntermediateField.adjoin_le_subfield k _
    (by rintro _ ⟨z,rfl⟩; exact (idealField_le.mp le_rfl).1 z.property)
    (hf.stable_iff.mp (stable_idealField k p))

theorem Normalized.ideal_rank (hf : Normalized p (wordValue H ∘ w) f) (k : Subfield ℂ) :
    idealRank k p = trSize k (Set.range (coords f)) := by
  apply le_antisymm
  · apply trSize_le_of_subset k (Set.finite_range _)
    rw [← stable_coordinates_iff,hf.stable_iff]
    exact subset_fieldOf k _
  apply trSize_le_of_subset k (Set.finite_range _)
  rw [← hf.stable_iff,stable_coordinates_iff]
  exact subset_fieldOf k _

end TerminalGeometry.Presentation

end

end PresentationField

section RelationLoss

/-!
# Parameter loss for a terminal relation plane

A stabilizing nonscalar field gives two bounds on the parameters of a
plane. Here we use its invariant images, keeping the field coefficients
in the parameter count until the final cancellation.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {l : ℕ} {T : Square (embDim H)}

theorem relation_loss (h : Shape H r) (k : Subfield ℂ) (hr : r ≤ lastSize H)
    (ht : T ∈ stabilizer a) (hn : ¬ Scalar T)
    (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard + l*r ≤ r * lastSize H + l^2/2 ∧
      ∀ σ, Fixes (fieldOf k (entries T)) Z σ → twistPoint σ a = a := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let C := formTransport (embDim H) (lastDegree H)
  have hm : ∀ σ, Fixes k (entries T) σ → C.commutes (induced h.degree T) σ :=
    fun σ hσ ↦ induced_commutes h.degree T σ (fun i j ↦ hσ.2 _ ⟨(i,j),rfl⟩)
  have hv : finrank ℂ (Forms (embDim H) (lastDegree H)) = r + lastSize H :=
    (forms_size _ _).2.trans (h.slots.symm.trans (add_comm _ _))
  obtain ⟨Z,hz,hb,hf⟩ := C.plane_parameters (induced_preserves T h ht)
    (eigenspace_bound h.degree T hn) hm hl hv (relations_dim h a) hr
  exact ⟨Z,hz,hb,fun σ hσ ↦ stable_relations h (hf σ hσ)⟩

theorem joint_bound (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite)
    (h : ∀ σ, Fixes (fieldOf k (entries T)) Z σ → twistPoint σ a = a) :
    trSize k (Set.range (coords (wordMap a)) ∪ entries T) ≤ trSize k (entries T) + Z.ncard := by
  let K := fieldOf k (entries T ∪ Z)
  have hu : StableOver K a := by
    intro σ hσ
    apply h
    exact ⟨fun z hm ↦ hσ.1 z (fieldOf_mono k Set.subset_union_left hm),
      fun z hm ↦ hσ.1 z (subset_fieldOf k _ (.inr hm))⟩
  have hsub : Set.range (coords (wordMap a)) ∪ entries T ⊆ K :=
    Set.union_subset (stable_coordinates_iff.mp hu) (fun _ hm ↦ subset_fieldOf k _ (.inl hm))
  have hf := (entries_finite T).union hz
  have he := trSize_le_of_subset k hf hsub
  rw [← trSize_tower k (entries_finite T) hz] at he
  exact he.trans (Nat.add_le_add_left (trSize_le (fieldOf k _) hz) _)

end TerminalGeometry.Terminal.Flow

end

end RelationLoss

section RelationLayers

/-!
# The invariant-image costs for a relation space
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {u : ℕ} {T : Square (embDim H)}

theorem relation_leading (h : Shape H r) (k : Subfield ℂ) (ht : T ∈ stabilizer a) :
    let D := induced h.degree T
    ∃ t s c, (∀ i, finrank ℂ (D.eigenspace i) ≤ finrank ℂ (D.eigenspace t)) ∧
      Leading (finrank ℂ (D.eigenspace t)) (remainder D t s) r (lastSize H) c ∧
      trSize k (Set.range (coords (wordMap a)) ∪ entries T) ≤ trSize k (entries T) + c := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let C := formTransport (embDim H) (lastDegree H)
  have hm : ∀ σ, Fixes k (entries T) σ → C.commutes (induced h.degree T) σ :=
    fun σ hσ ↦ induced_commutes h.degree T σ (fun i j ↦ hσ.2 _ ⟨(i,j),rfl⟩)
  have hv : finrank ℂ (Forms (embDim H) (lastDegree H)) = r + lastSize H :=
    (forms_size _ _).2.trans (h.slots.symm.trans (add_comm _ _))
  letI : Nontrivial (Forms (embDim H) (lastDegree H)) :=
    finrank_pos_iff.mp (by rw [hv]; have := h.positive_last; omega)
  obtain ⟨t,s,he,hu,hu'⟩ := widest_pair (induced h.degree T)
  obtain ⟨c,Z,hz,hs,hl,hf⟩ := C.first_layers (induced_preserves T h ht)
    he hu' hm hv (relations_dim h a)
  refine ⟨t,s,c,hu,hl,?_⟩
  exact (joint_bound (a := a) (T := T) k hz
    (fun σ hσ ↦ stable_relations h (hf σ hσ))).trans (Nat.add_le_add_left hs _)

theorem relation_layers (h : Shape H r) (k : Subfield ℂ) (ht : T ∈ stabilizer a)
    (hu : ∀ s, finrank ℂ ((induced h.degree T).eigenspace s) ≤ u) :
    ∃ c, Layers u r (lastSize H) c ∧
      trSize k (Set.range (coords (wordMap a)) ∪ entries T) ≤ trSize k (entries T) + c := by
  obtain ⟨t,s,c,hm,hl,hc⟩ := relation_leading h k ht
  exact ⟨c,(hl.layers ((remainder_le _ _ _).trans (hm s))).widen (hu t),hc⟩

end TerminalGeometry.Terminal.Flow

end

end RelationLayers
