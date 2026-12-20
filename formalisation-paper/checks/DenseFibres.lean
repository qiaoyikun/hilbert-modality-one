import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext

/-!
A stand-alone extraction of the dense-fibre argument from HilbertModality.DenseFiber.
The conclusion is an equality of vanishing ideals over any infinite field. No uniformity,
constructibility, or finiteness assumption on the index types is required.
-/

namespace ModalityPaper
open MvPolynomial

variable {k : Type*} [Field k] {ι κ : Type*}

private theorem specialize (x : ι → k) (q : MvPolynomial (ι ⊕ κ) k) :
    ∃ r : MvPolynomial κ k, ∀ y : κ → k, eval (Sum.elim x y) q = eval y r := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp [ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    cases i with
    | inl j => exact ⟨a * C (x j), by simp [ha]⟩
    | inr j => exact ⟨a * X j, by simp [ha]⟩

/-- If T lies over S and contains a principal open defined by a nonzero polynomial
in every fibre, it has the same vanishing ideal as the cylinder over S. -/
theorem vanishingIdeal_of_fibrewise_principal_open [Infinite k]
    {S : Set (ι → k)} {T : Set (ι ⊕ κ → k)}
    (h : ∀ z ∈ T, z ∘ Sum.inl ∈ S)
    (hf : ∀ x ∈ S, ∃ p : MvPolynomial κ k, p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → Sum.elim x y ∈ T) :
    vanishingIdeal T = vanishingIdeal {z : ι ⊕ κ → k | z ∘ Sum.inl ∈ S} := by
  refine le_antisymm ?_ (vanishingIdeal_anti_mono (fun z hz ↦ h z hz))
  intro q hq
  rw [mem_vanishingIdeal_iff] at hq ⊢
  intro z hz
  obtain ⟨p, hp, hu⟩ := hf _ hz
  obtain ⟨r, hr⟩ := specialize (z ∘ Sum.inl) q
  have hprod : r * p = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul, map_zero]
    by_cases hy : eval y p = 0
    · rw [hy, mul_zero]
    · rw [← hr, hq _ (hu y hy), zero_mul]
  have hsplit : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i
    cases i <;> rfl
  have he := hr (z ∘ Sum.inr)
  rwa [hsplit, (mul_eq_zero.mp hprod).resolve_right hp, map_zero] at he

#print axioms vanishingIdeal_of_fibrewise_principal_open

end ModalityPaper
