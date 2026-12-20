import HilbertModality.BinaryUnits

/-! Roots of arbitrary positive order in the unit group. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel}

theorem root {e n : ℕ} (hz : maximal A ^ (e+1) = ⊥) (hn : 0 < n) {u : A.carrier}
    (hu : IsUnit u) : ∃ r : A.carrier, IsUnit r ∧ r^n = u := by
  haveI := adicComplete hz
  exact root_of_complete (A := A) hn hu

end HilbertModality.Binary
