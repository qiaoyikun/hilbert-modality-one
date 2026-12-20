import HilbertModality.TernaryPencil

/-! Finiteness for two independent quadratic outputs on three generators. -/
noncomputable section
namespace HilbertModality
namespace Conics
open Module

private def Normal (β : Law 5) (w : Code) : Prop :=
  ∃ g : (W × V) ≃ₗ[ℂ] Vec 5, ∀ v, β (g v) (g v) = g (model w v.2, 0)

private theorem normal {β : Law 5} (hs : ∀ u v, β u v = β v u)
    (h1 : Module.finrank ℂ (powerFromOne β 1) = 2) (h2 : powerFromOne β 2 = ⊥) :
    ∃ w : Code, Normal β w := by
  refine square_table_of_cube_zero model hs h2 (by simpa [W,finrank_prod] using h1)
    (by simp [V,W,finrank_prod]) fun Q ↦ ?_
  exact quadrics ((LinearMap.fst ℂ ℂ ℂ).compQuadraticMap Q)
    ((LinearMap.snd ℂ ℂ ℂ).compQuadraticMap Q)

private theorem normal_orbit {β γ : Law 5} {w : Code}
    (hb : ∀ u v, β u v = β v u) (hc : ∀ u v, γ u v = γ v u)
    (hβ : Normal β w) (hγ : Normal γ w) : γ ∈ lawOrbit β := by
  exact orbit_of_square_table (fun v : W × V ↦ (model w v.2, 0)) hb hc hβ hγ

end Conics

open Conics in
theorem finite_132 : FinitelyManyClasses [1,3,2] := by
  let T := X [1,3,2]
  have hn (β : T) : ∃ w : Code, Normal β.val w := by
    have h := β.property
    apply normal h.2.1 _ h.2.2.2.1
    exact h.2.2.2.2 1 (show 1 ≤ 2 by decide)
  apply (finitelyManyClasses_iff_finiteLawOrbits _).mpr
  exact law_representatives Normal hn fun hb hc ↦ normal_orbit hb.2.1 hc.2.1

end HilbertModality
