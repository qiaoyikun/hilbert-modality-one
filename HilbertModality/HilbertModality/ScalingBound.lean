import HilbertModality.FiberCells
import HilbertModality.TransportProof

/-! A polynomial map invariant under weights one and minus e loses one
dimension on the locus where at least one weight-one coordinate is nonzero. -/

namespace HilbertModality

private theorem affineDim_bound_of_card {α : Type} [Fintype α] (S : Set (α → ℂ)) :
    affineDim S ≤ natDim (Fintype.card α) := by
  have h : ringKrullDim (MvPolynomial α ℂ) = natDim (Fintype.card α) := by
    rw [ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.renameEquiv ℂ (Fintype.equivFin α)).toRingEquiv, krull_polynomial]
  exact (ringKrullDim_le_of_surjective
    (Ideal.Quotient.mk <| MvPolynomial.vanishingIdeal S) Ideal.Quotient.mk_surjective).trans_eq h

theorem affineDim_weighted_scaling (e : ℕ) {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (f : (ι ⊕ κ → ℂ) → τ → ℂ) (hf : ∀ i, PolyOn id (fun z ↦ f z i))
    (hs : ∀ (z : ι ⊕ κ → ℂ) (t : ℂ), t ≠ 0 → f (Sum.elim (fun i ↦ t * z (.inl i))
      (fun i ↦ (t^e)⁻¹ * z (.inr i))) = f z) :
    affineDim (f '' {z | ∃ i, z (.inl i) ≠ 0}) ≤
      natDim (Fintype.card ι + Fintype.card κ - 1) := by
  classical
  let I := fun i : ι ↦ {j : ι ⊕ κ // j ≠ Sum.inl i}
  let g := fun (i : ι) (a : I i → ℂ) (j : ι ⊕ κ) ↦
    if h : j ≠ .inl i then a ⟨j,h⟩ else (1 : ℂ)
  have hg (i : ι) (j : ι ⊕ κ) : PolyOn id (fun a ↦ g i a j) := by
    by_cases h : j ≠ .inl i
    · exact (PolyOn.coord id (⟨j,h⟩ : I i)).congr (fun a ↦ by simp [g,h])
    · exact (PolyOn.const id 1).congr (fun a ↦ by simp [g,h])
  have hsub : f '' {z | ∃ i, z (.inl i) ≠ 0} ⊆
      ⋃ i : ι, (f ∘ g i) '' Set.univ := by
    rintro _ ⟨z, ⟨i, hi⟩, rfl⟩
    let t := (z (.inl i))⁻¹
    let w := Sum.elim (fun j ↦ t * z (.inl j)) (fun j ↦ (t^e)⁻¹ * z (.inr j))
    have hw : w (.inl i) = 1 := inv_mul_cancel₀ hi
    have he : g i (fun j ↦ w j.val) = w := by
      funext j
      unfold g
      split
      · rfl
      · rename_i h
        rw [not_ne_iff.mp h, hw]
    refine Set.mem_iUnion.mpr ⟨i, fun j ↦ w j.val, Set.mem_univ _, ?_⟩
    rw [Function.comp_apply, he]
    exact hs z t (inv_ne_zero hi)
  refine (affineDim_mono hsub).trans (affineDim_iUnion_le ?_)
  intro i
  have hpoly (j : τ) : PolyOn id (fun a ↦ (f ∘ g i) a j) := by
    obtain ⟨p,hp⟩ := hf j
    exact (PolyOn.eval (y := g i) (hg i) p).congr fun a ↦ (hp (g i a)).symm
  refine (affineDim_polynomial_image _ (f := f ∘ g i) hpoly).trans
    ((affineDim_bound_of_card _).trans (natDim_le_natDim.mpr ?_))
  have hl : Fintype.card (I i) < Fintype.card (ι ⊕ κ) :=
    Fintype.card_subtype_lt (x := Sum.inl i) (fun h ↦ h rfl)
  rw [Fintype.card_sum] at hl
  omega

theorem affineDim_scaling {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (f : (ι ⊕ κ → ℂ) → τ → ℂ) (hf : ∀ i, PolyOn id (fun z ↦ f z i))
    (hs : ∀ (z : ι ⊕ κ → ℂ) (t : ℂ), t ≠ 0 → f (Sum.elim (fun i ↦ t * z (.inl i))
      (fun i ↦ (t^2)⁻¹ * z (.inr i))) = f z) :
    affineDim (f '' {z | ∃ i, z (.inl i) ≠ 0}) ≤
      natDim (Fintype.card ι + Fintype.card κ - 1) :=
  affineDim_weighted_scaling 2 f hf hs

end HilbertModality
