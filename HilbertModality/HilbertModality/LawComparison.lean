import HilbertModality.Realization
import HilbertModality.Unitization
import HilbertModality.Isomorphism
import HilbertModality.Representatives

/-! Pointwise comparison of algebras, laws, and isomorphisms. -/

namespace HilbertModality

theorem lawRealization (H : HF) : LawRealization H := by
  refine ⟨fun _ h ↦ h.exists_law, ?_, ?_⟩
  · intro β hx
    obtain ⟨A, hm⟩ := model_of_mem_X hx
    exact ⟨A, hm.hasHilbert hx, hm⟩
  · exact fun _ _ _ _ _ _ _ _ ha hb ↦ isomorphic_iff_lawOrbit ha hb

theorem realizable_iff_nonempty_X (H : HF) : Realizable H ↔ (X H).Nonempty := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨β, hx, _⟩ := hA.exists_law
    exact ⟨β, hx⟩
  · rintro ⟨β, hx⟩
    obtain ⟨A, hA, _⟩ := (lawRealization H).2.1 β hx
    exact ⟨A, hA⟩

theorem finitelyManyClasses_iff_finiteLawOrbits (H : HF) :
    FinitelyManyClasses H ↔ FiniteLawOrbits H :=
  (lawRealization H).finite_iff

theorem lawOrbit_subset_X {H : HF} {β : Law (radicalDim H)} (hβ : β ∈ X H) :
    lawOrbit β ⊆ X H := by
  rintro γ ⟨g, hg⟩
  obtain ⟨A, ha, f, hi, hr, hp⟩ := (lawRealization H).2.1 β hβ
  refine ModelsLaw.mem_X ?_ ha
  refine ⟨f.comp g.symm.toLinearMap, hi.comp g.symm.injective, ?_, ?_⟩
  · have hs : LinearMap.range g.symm.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr g.symm.surjective
    rw [LinearMap.range_comp, hs, Submodule.map_top, hr]
  · intro x y
    obtain ⟨u, rfl⟩ := g.surjective x
    obtain ⟨v, rfl⟩ := g.surjective y
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hg, g.symm_apply_apply] using
      hp u v

theorem lawOrbit_subset_stratum {H : HF} {j : ℕ} {β : Law (radicalDim H)}
    (h : β ∈ Xstratum H j) : lawOrbit β ⊆ Xstratum H j :=
  fun _ hg ↦ ⟨lawOrbit_subset_X h.1 hg, (congrArg lawDim (lawOrbit_eq hg)).trans h.2⟩

end HilbertModality
