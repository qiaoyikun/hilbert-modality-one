import HilbertModality.IsomorphismClasses
import HilbertModality.InfinitesimalFamilies
import HilbertModality.FamilyComparison
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Cardinality of the intrinsic quotient

This supplement proves the continuum clause of the finite companion.
No hypothesis on the continuum is needed. The small set used to represent
a quotient is arbitrary and is never assumed constructible.
-/

namespace ModalityPaper
open HilbertModality Cardinal

private theorem finite_coordinates {ι : Type} [Fintype ι] (S : Set (ι → ℂ)) :
    #S ≤ #ℂ := by
  refine (mk_set_le S).trans ?_
  rw [mk_arrow,lift_id,lift_id]
  exact pow_le (aleph0_le_mk ℂ) (lt_aleph0_of_finite ι)

/-- Every infinite complex constructible set in finite affine space has
the cardinality of the field. A single cofinite projection suffices. -/
theorem constructible_card {ι : Type} [Fintype ι] {P : Set (ι → ℂ)}
    (hc : ConstructibleSet P) (hi : P.Infinite) : #P = #ℂ := by
  have h : ∃ i : ι, ((fun x : ι → ℂ ↦ x i) '' P).Infinite := by
    by_contra! hn
    have he : ∀ i : ι, ((fun x : ι → ℂ ↦ x i) '' P).Finite :=
      fun i ↦ Classical.byContradiction (hn i)
    exact hi ((Set.Finite.pi' he).subset fun x hx i ↦ ⟨x,hx,rfl⟩)
  obtain ⟨i,hi'⟩ := h
  let f := fun x : ι → ℂ ↦ fun _ : Empty ⊕ Unit ↦ x i
  obtain ⟨F,hF,hf⟩ := Infinitesimal.generic (hc.image (f := f) (fun _ ↦ PolyOn.coord id i))
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ P, x i ∉ F := by
    by_contra! hh
    apply hi' (hF.subset _)
    rintro _ ⟨x,hx,rfl⟩
    exact hh x hx
  have hsub : Fᶜ ⊆ (fun x : ι → ℂ ↦ x i) '' P := by
    intro y hy
    obtain ⟨z,hz,he⟩ := (hf _ hne y hy).mp ⟨x,hx,rfl⟩
    exact ⟨z,hz,congrFun he (.inr ())⟩
  have he := mk_compl_of_infinite F (hF.lt_aleph0.trans_le (aleph0_le_mk ℂ))
  exact le_antisymm (finite_coordinates P)
    (he.ge.trans ((mk_le_mk_of_subset hsub).trans mk_image_le))

/-- Choose one table for each intrinsic class. This handles the change
of universe between the quotient and finite arrays of complex numbers. -/
theorem small_representatives (H : HF) :
    ∃ S : Set (LawIndex (radicalDim H) → ℂ), Nonempty (IsomorphismClasses H ≃ S) := by
  choose f _ hf using fun q : IsomorphismClasses H ↦ q.out.property.exists_law
  let g := fun q : IsomorphismClasses H ↦ lawCoordinates (f q)
  have hg : Function.Injective g := by
    intro p q he
    have ht := lawCoordinates_injective he
    have ho : f q ∈ lawOrbit (f p) := ht ▸ lawOrbit_refl (f p)
    have hh := Quotient.sound (s := algebraIsomorphism H) (a := p.out) (b := q.out)
      ((isomorphic_iff_lawOrbit (hf p) (hf q)).mpr ho)
    simpa only [Quotient.out_eq] using hh
  exact ⟨Set.range g,⟨Equiv.ofInjective g hg⟩⟩

/-- A positive threshold gives continuum many distinct algebra classes.
This statement also deals correctly with invalid and empty input lists. -/
theorem continuum_iff_positive (H : HF) :
    Nonempty (IsomorphismClasses H ≃ ℂ) ↔ ModalityAtLeast H 1 := by
  have he : Infinite (IsomorphismClasses H) ↔ ModalityAtLeast H 1 := by
    rw [← not_finite_iff_infinite, classes_finite_iff, finitelyManyClasses_iff_not_one, not_not]
  constructor
  · rintro ⟨g⟩
    exact he.mp (Infinite.of_injective _ g.symm.injective)
  intro h
  obtain ⟨S,⟨g⟩⟩ := small_representatives H
  haveI := he.mpr h
  have hs : Infinite S := Infinite.of_injective _ g.injective
  obtain ⟨m,P,f,hf,hd⟩ := (familyThresholds H 1).mp h
  have hi : P.Infinite := by
    intro hp
    exact (by decide : ¬ 1 ≤ (0 : ℕ))
      (natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite hp)))
  choose A ha using fun x : P ↦ model_of_mem_X (hf.2.1 _ x.property)
  let a : P → {A : LocalModel // HasHilbert A H} :=
    fun x ↦ ⟨A x,(ha x).hasHilbert (hf.2.1 _ x.property)⟩
  let G : P → S := fun x ↦ g (Quotient.mk _ (a x))
  have hfin (q : S) : (G ⁻¹' {q}).Finite := by
    obtain ⟨β,hβ,hb⟩ := (g.symm q).out.property.exists_law
    apply Set.Finite.of_finite_image (f := fun x : P ↦ x.val) _ Subtype.val_injective.injOn
    refine (hf.2.2.2 β hβ).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    have hh : Quotient.mk (algebraIsomorphism H) (g.symm q).out =
        Quotient.mk (algebraIsomorphism H) (a x) := by
      rw [Quotient.out_eq]
      exact g.injective ((g.apply_symm_apply q).trans (show G x = q from hx).symm)
    exact ⟨x.property,(isomorphic_iff_lawOrbit hb (ha x)).mp (Quotient.exact hh)⟩
  have hle : #P ≤ #S := by
    by_contra! hlt
    obtain ⟨q,hq⟩ := exists_infinite_fiber G hlt hs
    exact (not_finite_iff_infinite.mpr hq) (hfin q).to_subtype
  have hcard := constructible_card hf.1.2.1.constructible hi
  obtain ⟨u⟩ := Cardinal.eq.mp (le_antisymm (finite_coordinates S) (hcard.ge.trans hle))
  exact ⟨g.trans u⟩

/-- The continuum assertion with the finite list as the numerical test. -/
theorem continuum_iff_off_list {H : HF} (ha : Admissible H) :
    Nonempty (IsomorphismClasses H ≃ ℂ) ↔ ¬ FiniteTemplate H := by
  rw [continuum_iff_positive, ← infinite_isomorphism_classes ha, ← not_finite_iff_infinite,
    classes_finite_iff, finitelyManyClasses_iff_not_one, not_not]

#print axioms constructible_card
#print axioms small_representatives
#print axioms continuum_iff_positive
#print axioms continuum_iff_off_list

end ModalityPaper
