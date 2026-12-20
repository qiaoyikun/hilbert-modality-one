import HilbertModality.PencilLines
import HilbertModality.PencilRigidity
import HilbertModality.Representatives

/-! Each orbit meets the four-point pencil at finitely many parameters. -/

namespace HilbertModality.Pencil

theorem finite_orbit_fiber (β : Law 6) : {u : ℂ | law u ∈ lawOrbit β}.Finite := by
  by_cases h : ∃ t, law t ∈ lawOrbit β
  · obtain ⟨t, ht⟩ := h
    let F (f : Fin 4 → Fin 4) := {u : ℂ | ∃ g : Vec 6 ≃ₗ[ℂ] Vec 6,
      ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g (p u i) = c • p t (f i)}
    have hf (f : Fin 4 → Fin 4) : (F f).Subsingleton := by
      rintro u ⟨g, hg⟩ v ⟨k, hk⟩
      apply rigid (g.trans k.symm)
      intro i
      obtain ⟨a, ha, hu⟩ := hg i
      obtain ⟨b, hb, hv⟩ := hk i
      refine ⟨a / b, div_ne_zero ha hb, ?_⟩
      rw [LinearEquiv.trans_apply, k.symm_apply_eq, map_smul, hv, smul_smul,
        div_mul_cancel₀ _ hb, hu]
    apply (Set.finite_iUnion (fun f ↦ (hf f).finite)).subset
    intro u hu
    obtain ⟨g, f, hg⟩ := images (lawOrbit_trans (lawOrbit_symm hu) ht)
    exact Set.mem_iUnion.mpr ⟨f, g, hg⟩
  · have he : {u : ℂ | law u ∈ lawOrbit β} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    rw [he]
    exact Set.finite_empty

end HilbertModality.Pencil
