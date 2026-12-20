import HilbertModality.LineIntegral
import HilbertModality.LineGeneric
import HilbertModality.Chevalley

/-! The finite nonempty fibers of projection along a line preserve dimension.
The proof uses a finite cover by polynomial roots of fixed degree. -/

noncomputable section
namespace HilbertModality

variable {ι : Type} [Fintype ι] {S : Set (ι ⊕ Unit → ℂ)} {T : Set (ι → ℂ)}

theorem ConstructibleSet.lineFinite (hs : ConstructibleSet S) :
    ConstructibleSet {x | (lineFiber S x).Nonempty ∧ (lineFiber S x).Finite} := by
  have he : {x | (lineFiber S x).Nonempty ∧ (lineFiber S x).Finite} =
      {x | ∃ y : Unit → ℂ, Sum.elim x y ∈ S} \ {x | (lineFiber S x).Infinite} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.not_infinite]
    apply and_congr_left
    intro _
    refine ⟨fun ⟨y,hy⟩ ↦ ⟨fun _ ↦ y,hy⟩, ?_⟩
    rintro ⟨y,hy⟩
    have he : (fun _ : Unit ↦ y ()) = y := funext fun ⟨⟩ ↦ rfl
    exact ⟨y (), by change Sum.elim x (fun _ ↦ y ()) ∈ S; rwa [he]⟩
  rw [he]
  exact hs.project.diff hs.lineInfinite

namespace Line

private theorem dim_union_le {α κ : Type} {D : Set α} (hd : D.Finite)
    {f : α → Set (κ → ℂ)} {d : Dim} (h : ∀ i ∈ D, affineDim (f i) ≤ d) :
    affineDim (⋃ i ∈ D, f i) ≤ d := by
  induction D, hd using Set.Finite.induction_on with
  | empty => simp
  | @insert i D _ _ ih =>
    rw [Set.biUnion_insert, affineDim_union]
    exact max_le (h i (Set.mem_insert i D)) (ih fun j hj ↦ h j (Set.mem_insert_of_mem _ hj))

private def piece (T : Set (ι → ℂ)) (p : Eqn ι) (n : ℕ) : Set (ι ⊕ Unit → ℂ) :=
  {z | z ∘ Sum.inl ∈ T ∧ specialize p (z ∘ Sum.inl) ≠ 0 ∧
    (specialize p (z ∘ Sum.inl)).natDegree = n ∧
      Polynomial.eval (z (.inr ())) (specialize p (z ∘ Sum.inl)) = 0}

private theorem dim_piece (T : Set (ι → ℂ)) (p : Eqn ι) (n : ℕ) :
    affineDim (piece T p n) ≤ affineDim T := by
  let x := fun z : piece T p n ↦ z.val ∘ Sum.inl
  let y := fun z : piece T p n ↦ z.val (.inr ())
  have hr : Set.range (fun t ↦ Sum.elim (x t) (fun _ : Unit ↦ y t)) = piece T p n := by
    have he : (fun t ↦ Sum.elim (x t) (fun _ : Unit ↦ y t)) =
        (fun t : piece T p n ↦ t.val) := funext fun t ↦ join_proj t.val
    rw [he]
    exact Subtype.range_coe
  rw [← hr]
  refine (dim_root (x := x) (y := y) p n (fun z ↦ z.property.2.1)
    (fun z ↦ z.property.2.2.1) (fun z ↦ z.property.2.2.2)).trans ?_
  apply affineDim_mono
  rintro _ ⟨z, rfl⟩
  exact z.property.1

theorem finite_upper (hs : ConstructibleSet S) (ht : ∀ x ∈ T, (lineFiber S x).Finite) :
    affineDim {z | z ∈ S ∧ z ∘ Sum.inl ∈ T} ≤ affineDim T := by
  obtain ⟨F, hf, he⟩ := (description hs).2
  have hsub : {z | z ∈ S ∧ z ∘ Sum.inl ∈ T} ⊆
      ⋃ p ∈ F, ⋃ n ∈ Set.Iic p.natDegree, piece T p n := by
    rintro z ⟨hz,hx⟩
    have hy : z (.inr ()) ∈ lineFiber S (z ∘ Sum.inl) := by
      change join (z ∘ Sum.inl) _ ∈ S
      rwa [join_proj]
    obtain ⟨p,hp,h0,hr⟩ := he _ (ht _ hx) _ hy
    exact Set.mem_biUnion hp (Set.mem_biUnion
      (show (specialize p (z ∘ Sum.inl)).natDegree ∈ Set.Iic p.natDegree from
        Polynomial.natDegree_map_le) ⟨hx,h0,rfl,hr⟩)
  exact (affineDim_mono hsub).trans (dim_union_le hf fun p _ ↦
    dim_union_le (Set.finite_Iic _) fun n _ ↦ dim_piece T p n)

theorem nonempty_lower (ht : ∀ x ∈ T, (lineFiber S x).Nonempty) :
    affineDim T ≤ affineDim {z | z ∈ S ∧ z ∘ Sum.inl ∈ T} := by
  let U := {z | z ∈ S ∧ z ∘ Sum.inl ∈ T}
  let x := fun z : U ↦ z.val ∘ Sum.inl
  have hx : Set.range x = T := by
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property.2
    · intro ha
      obtain ⟨b,hb⟩ := ht a ha
      exact ⟨⟨join a b, hb, ha⟩, rfl⟩
  have h : affineDim (Set.range x) ≤ affineDim (Set.range (fun z : U ↦ z.val)) :=
    dim_mono_funcs (funcs_le fun i ↦ mem_funcs_coord (fun z : U ↦ z.val) (.inl i))
  rw [hx, Subtype.range_coe] at h
  exact h

end Line

theorem affineDim_lineFinite (hs : ConstructibleSet S)
    (ht : ∀ x ∈ T, (lineFiber S x).Nonempty ∧ (lineFiber S x).Finite) :
    affineDim {z | z ∈ S ∧ z ∘ Sum.inl ∈ T} = affineDim T :=
  le_antisymm (Line.finite_upper hs (fun x hx ↦ (ht x hx).2))
    (Line.nonempty_lower (fun x hx ↦ (ht x hx).1))

end HilbertModality
