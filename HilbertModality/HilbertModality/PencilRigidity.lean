import HilbertModality.PencilDefs

/-! Four ordered points on the pencil determine the parameter. -/

namespace HilbertModality.Pencil

theorem rigid {u v : ℂ} (e : Vec 6 ≃ₗ[ℂ] Vec 6)
    (h : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ e (p u i) = c • p v i) : u = v := by
  obtain ⟨r, hr, ha⟩ := h 0
  obtain ⟨s, _, hb⟩ := h 1
  obtain ⟨t, _, ht⟩ := h 2
  obtain ⟨c, _, hc⟩ := h 3
  change e a = r • a at ha
  change e b = s • b at hb
  change e (a + b) = t • (a + b) at ht
  change e (a + u • b) = c • (a + v • b) at hc
  rw [map_add, ha, hb] at ht
  rw [map_add, map_smul, ha, hb] at hc
  have hrt : r = t := by simpa [a, b, basisVector, Pi.single_apply] using congrFun ht 4
  have hst : s = t := by simpa [a, b, basisVector, Pi.single_apply] using congrFun ht 5
  have hrc : r = c := by simpa [a, b, basisVector, Pi.single_apply] using congrFun hc 4
  have huv : u * s = c * v := by
    simpa [a, b, basisVector, Pi.single_apply] using congrFun hc 5
  rw [hst, ← hrt, ← hrc, mul_comm u] at huv
  exact mul_left_cancel₀ hr huv

end HilbertModality.Pencil
