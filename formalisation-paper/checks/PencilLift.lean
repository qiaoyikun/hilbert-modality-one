import HilbertModality.Pencil
import HilbertModality.Line
import HilbertModality.InfinitesimalBounds

/-!
The report's second proof for the diagonal pencil, independent of the
finite assignment argument. This file is outside the library replay.
-/

namespace ModalityPaper
open HilbertModality HilbertModality.Pencil HilbertModality.Infinitesimal

/-- A lifted derivation is stationary on the fourth direction, even at collisions. -/
theorem pencil_stationary {t : ℂ} {δ : ℂ →+ ℂ} (L : Velocity (law t) δ) :
    δ t = 0 := by
  have line (i : Fin 4) : ∃ u : ℂ, L.op (p t i) = u • p t i := by
    let x := basisVector (idx i)
    have hx : law t x x = p t i := by
      rw [law_basis]
      simp [x, basisVector]
    have h := L.product x x
    rw [hx, law_comm t (L.op x) x] at h
    change L.op (p t i) = law t (basisVector (idx i)) (L.op x) +
      law t (basisVector (idx i)) (L.op x) at h
    rw [law_basis, ← add_smul] at h
    exact ⟨_, h⟩
  obtain ⟨u, hu⟩ := line 0
  obtain ⟨v, hv⟩ := line 1
  obtain ⟨w, hw⟩ := line 2
  obtain ⟨z, hz⟩ := line 3
  change L.op a = u • a at hu
  change L.op b = v • b at hv
  change L.op (a + b) = w • (a + b) at hw
  change L.op (a + t • b) = z • (a + t • b) at hz
  rw [map_add, hu, hv] at hw
  rw [map_add, hu, L.scalar, hv] at hz
  have hu' := congrFun hw 4
  have hv' := congrFun hw 5
  have hz' := congrFun hz 4
  have ht := congrFun hz 5
  simp [a, b, basisVector] at hu' hv' hz' ht
  rw [hv', ← hu', hz', mul_comm z t] at ht
  exact add_eq_right.mp ht

/-- Reuse the general lower-bound theorem with the full affine line. -/
theorem pencil_lower_by_lifting : ModalityAtLeast [1,4,2] 1 := by
  refine fromLaw (P := (Set.univ : Set (Vec 1))) (f := fun x ↦ law (x 0))
    affineLine.1.2.1.constructible (fun x _ ↦ law_mem (x 0)) ?_ affineLine.2 ?_
  · intro i
    obtain ⟨p', hp⟩ := law_poly i
    exact ⟨p', hp⟩
  · intro x _ δ _ L i
    rw [Subsingleton.elim i 0]
    exact pencil_stationary L

#print axioms pencil_stationary
#print axioms pencil_lower_by_lifting

end ModalityPaper
