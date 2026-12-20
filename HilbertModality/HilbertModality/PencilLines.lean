import HilbertModality.PencilDefs

/-!
# Output directions of the pencil

The multiplication map of each of the four coordinate vectors has rank one.
Under an isomorphism its image remains one of the four distinguished lines,
including when two of the directions coincide.
-/

namespace HilbertModality.Pencil

theorem images {t u : ℂ} (h : law t ∈ lawOrbit (law u)) :
    ∃ (g : Vec 6 ≃ₗ[ℂ] Vec 6) (f : Fin 4 → Fin 4),
      ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g (p u i) = c • p t (f i) := by
  obtain ⟨g, hg⟩ := h
  have him (i : Fin 4) : ∃ j, ∃ c : ℂ, c ≠ 0 ∧ g (p u i) = c • p t j := by
    let x := basisVector (idx i)
    have hx : law u x x = p u i := by
      rw [law_basis]
      simp [x, basisVector]
    have hn : law t (g x) (g x) ≠ 0 := by
      rw [← hg, hx]
      exact g.map_ne_zero_iff.mpr (p_ne_zero _ _)
    have hex : ∃ j, g x (idx j) ≠ 0 := by
      by_contra! hz
      apply hn
      simp [law_apply, hz]
    obtain ⟨j, hj⟩ := hex
    let y := g.symm (basisVector (idx j))
    have hy : g y = basisVector (idx j) := g.apply_symm_apply _
    have he := hg x y
    rw [hy, law_basis, map_smul, law_comm, law_basis] at he
    have hne : y (idx i) ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at he
      exact smul_ne_zero hj (p_ne_zero _ _) he.symm
    refine ⟨j, (y (idx i))⁻¹ * g x (idx j), mul_ne_zero (inv_ne_zero hne) hj, ?_⟩
    rw [mul_smul, ← he, inv_smul_smul₀ hne]
  choose f hf using him
  exact ⟨g, f, hf⟩

end HilbertModality.Pencil
