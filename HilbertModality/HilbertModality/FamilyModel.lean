import HilbertModality.Constructible
import HilbertModality.CoordinateAlgebra
import HilbertModality.LawCoordinates
import HilbertModality.OrbitPolynomial

/-!
# Turning a constructible set of laws into a family

Keep a locally closed piece of sufficient dimension and impose one
nonvanishing condition by adjoining an inverse coordinate. A component
of the resulting closed graph supplies the irreducible affine parameter
variety. Its projection to the space of laws is injective.
-/

noncomputable section
namespace HilbertModality
open MvPolynomial

variable {ι α : Type} {r : ℕ}

private theorem high_piece [Finite α] {f : α → Set (ι → ℂ)}
    (hd : natDim r ≤ affineDim (⋃ i, f i)) : ∃ i, natDim r ≤ affineDim (f i) := by
  suffices h : ∀ s : Set α, s.Finite → natDim r ≤ affineDim (⋃ i ∈ s, f i) →
      ∃ i, natDim r ≤ affineDim (f i) from h Set.univ Set.finite_univ (by simpa using hd)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [natDim]
  | @insert i s _ _ ih =>
    rw [Set.biUnion_insert, affineDim_union, le_max_iff]
    exact fun h ↦ h.elim (fun hi ↦ ⟨i, hi⟩) ih

theorem AlgebraicSet.irreducible_piece [Fintype ι] {A : Set (ι → ℂ)}
    (ha : AlgebraicSet A) (hd : natDim r ≤ affineDim A) :
    ∃ P ⊆ A, IrreducibleAffine P ∧ natDim r ≤ affineDim P := by
  let I := vanishingIdeal A
  have : Finite I.minimalPrimes := I.finite_minimalPrimes_of_isNoetherianRing.to_subtype
  have hsub : A ⊆ ⋃ p : I.minimalPrimes, zeroLocus p.val := by
    intro x hx
    have hle : I ≤ vanishingIdeal {x} :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le hle
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, fun q hq ↦
      (mem_vanishingIdeal_singleton_iff x q).mp (hpx hq)⟩
  obtain ⟨p, hp⟩ := high_piece (hd.trans (affineDim_mono hsub))
  have hprime : p.val.IsPrime := p.property.1.1
  have he := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus p.val
  refine ⟨zeroLocus p.val, ?_, ⟨?_, algebraic_zeroLocus _, by rw [he]; exact hprime⟩, hp⟩
  · rw [show A = _ from ha]
    exact zeroLocus_anti_mono p.property.1.2
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, vanishingIdeal_empty] at he
    exact hprime.ne_top he.symm

private theorem principal_piece [Fintype ι] {T : Set (ι → ℂ)}
    (ht : ConstructibleSet T) (hd : natDim r ≤ affineDim T) :
    ∃ (A : Set (ι → ℂ)) (p : MvPolynomial ι ℂ), AlgebraicSet A ∧
      {x ∈ A | eval x p ≠ 0} ⊆ T ∧ natDim r ≤ affineDim {x ∈ A | eval x p ≠ 0} := by
  obtain ⟨m, C, D, hc, h⟩ := ht
  have he : T = ⋃ i, (C i \ D i) := by ext x; simp [h]
  rw [he] at hd
  obtain ⟨i, hi⟩ := high_piece hd
  obtain ⟨s, hs⟩ := (hc i).2.finite_equations
  have he' : C i \ D i = ⋃ p : s, {x ∈ C i | eval x p.val ≠ 0} := by
    ext x
    rw [Set.mem_diff, hs, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, hnx⟩
      push_neg at hnx
      obtain ⟨p, hp, he⟩ := hnx
      exact ⟨⟨p, hp⟩, hx, he⟩
    · rintro ⟨p, hx, he⟩
      exact ⟨hx, fun h ↦ he (h _ p.property)⟩
  rw [he'] at hi
  obtain ⟨p, hp⟩ := high_piece hi
  refine ⟨C i, p.val, (hc i).1, ?_, hp⟩
  exact fun x hx ↦ (h x).mpr ⟨i, hx.1, fun hD ↦ hx.2 ((hs x).mp hD _ p.property)⟩

private theorem algebraic_of_eqns {P : Set (ι → ℂ)}
    (h : ∀ x ∉ P, ∃ p : MvPolynomial ι ℂ, (∀ y ∈ P, eval y p = 0) ∧ eval x p ≠ 0) :
    AlgebraicSet P := by
  refine le_antisymm (zeroLocus_vanishingIdeal_le _) fun x hx ↦ ?_
  by_contra hn
  obtain ⟨p, hp, he⟩ := h x hn
  exact he (hx p (mem_vanishingIdeal_iff.mpr hp))

theorem ConstructibleSet.affine_model [Fintype ι] {T : Set (ι → ℂ)}
    (ht : ConstructibleSet T) (hd : natDim r ≤ affineDim T) :
    ∃ (m : ℕ) (P : Set (Vec m)) (j : ι → Fin m),
      IrreducibleAffine P ∧ natDim r ≤ affineDim P ∧
      Set.MapsTo (fun z ↦ z ∘ j) P T ∧ Set.InjOn (fun z ↦ z ∘ j) P := by
  obtain ⟨A, p, ha, hsub, hdim⟩ := principal_piece ht hd
  let m := Fintype.card (ι ⊕ Unit)
  let e := Fintype.equivFin (ι ⊕ Unit)
  let j : ι → Fin m := fun i ↦ e (Sum.inl i)
  let k : Fin m := e (Sum.inr ())
  let π : Vec m → ι → ℂ := fun z ↦ z ∘ j
  let G := {z : Vec m | π z ∈ A ∧ z k * eval (π z) p = 1}
  have hπ (i : ι) : PolyOn id (fun z ↦ π z i) := PolyOn.coord _ (j i)
  have hg : AlgebraicSet G := by
    apply algebraic_of_eqns
    intro z hz
    by_cases h : π z ∈ A
    · obtain ⟨q, hq⟩ := ((PolyOn.coord id k).mul
        (PolyOn.eval (y := π) hπ p)).sub (PolyOn.const id 1)
      refine ⟨q, fun w hw ↦ ?_, ?_⟩
      · exact (hq w).symm.trans (sub_eq_zero.mpr hw.2)
      · intro he
        exact hz ⟨h, sub_eq_zero.mp ((hq z).trans he)⟩
    · have hn : π z ∉ zeroLocus (vanishingIdeal A) := (show A = _ from ha) ▸ h
      rw [mem_zeroLocus_iff] at hn
      push_neg at hn
      obtain ⟨q, hq, hne⟩ := hn
      obtain ⟨u, hu⟩ := PolyOn.eval (y := π) hπ q
      exact ⟨u, fun w hw ↦ (hu w).symm.trans (mem_vanishingIdeal_iff.mp hq _ hw.1),
        fun he ↦ hne ((hu z).trans he)⟩
  have hge : {x ∈ A | eval x p ≠ 0} ⊆ Set.range (fun z : G ↦ π z.val) := by
    rintro x ⟨hx, hp⟩
    let z : Vec m := (Sum.elim x (fun _ : Unit ↦ (eval x p)⁻¹)) ∘ e.symm
    have hz : π z = x := by funext i; simp [π, z, j]
    have hk : z k = (eval x p)⁻¹ := by simp [z, k]
    exact ⟨⟨z, by simpa only [G, Set.mem_setOf_eq, hz, hk, inv_mul_cancel₀ hp, and_true]
      using hx⟩, hz⟩
  have hgd : natDim r ≤ affineDim G := by
    have hd' := dim_mono_funcs (x := fun z : G ↦ π z.val) (y := fun z : G ↦ z.val)
      (funcs_le (fun i ↦ mem_funcs_coord _ (j i)))
    rw [Subtype.range_coe] at hd'
    exact hdim.trans ((affineDim_mono hge).trans hd')
  have hne (z : Vec m) (hz : z ∈ G) : eval (π z) p ≠ 0 := by
    intro he
    have hm := hz.2
    rw [he, mul_zero] at hm
    exact zero_ne_one hm
  obtain ⟨P, hp, hir, hr⟩ := hg.irreducible_piece hgd
  refine ⟨m, P, j, hir, hr, fun z hz ↦ hsub ⟨(hp hz).1, hne _ (hp hz)⟩, ?_⟩
  intro z hz w hw he
  change π z = π w at he
  have hk : z k = w k := by
    apply mul_right_cancel₀ (hne w (hp hw))
    rw [← he, (hp hz).2, he, (hp hw).2]
  funext i
  obtain ⟨i | u, rfl⟩ := e.surjective i
  · exact congrFun he i
  · cases u
    exact hk

theorem familyAtLeast_of_constructible {H : HF}
    {T : Set (LawIndex (radicalDim H) → ℂ)}
    (ht : ConstructibleSet T) (hx : T ⊆ lawCoordinates '' X H) (hd : natDim r ≤ affineDim T)
    (hf : ∀ β ∈ X H, (T ∩ lawCoordinates '' lawOrbit β).Finite) : FamilyAtLeast H r := by
  obtain ⟨m, P, j, hir, hdim, hsub, hinj⟩ := ht.affine_model hd
  let f : Vec m → Law (radicalDim H) := fun z ↦ lawOfCoordinates (z ∘ j)
  have hcoords (z : Vec m) : lawCoordinates (f z) = z ∘ j := lawCoordinates_lawOfCoordinates _
  refine ⟨m, P, f, ⟨hir, ?_, ?_, ?_⟩, hdim⟩
  · intro z hz
    obtain ⟨β, hβ, he⟩ := hx (hsub hz)
    exact lawCoordinates_injective (he.trans (hcoords z).symm) ▸ hβ
  · intro c
    exact ⟨MvPolynomial.X (j c), fun z _ ↦ by simp only [hcoords, Function.comp_apply, eval_X]⟩
  · intro β hβ
    refine Set.Finite.of_finite_image (f := fun z ↦ z ∘ j) ?_ (hinj.mono (fun _ h ↦ h.1))
    exact (hf β hβ).subset (by
      rintro _ ⟨z, ⟨hz, hm⟩, rfl⟩
      exact ⟨hsub hz, f z, hm, hcoords z⟩)

end HilbertModality
