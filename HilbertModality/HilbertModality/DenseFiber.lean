import HilbertModality.PolyCoords
import Mathlib.Algebra.MvPolynomial.Funext

/-! Restriction to a nonempty principal open in every affine fiber preserves dimension. -/
noncomputable section
namespace HilbertModality

theorem PolyOn.eval {Ω ι κ : Type} {x : Ω → ι → ℂ} {y : Ω → κ → ℂ}
    (hy : ∀ i, PolyOn x (fun t ↦ y t i)) (p : MvPolynomial κ ℂ) :
    PolyOn x (fun t ↦ MvPolynomial.eval (y t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using PolyOn.const x c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hy i)

open MvPolynomial in
theorem affineDim_dense_fibers {ι κ : Type} [Fintype ι] [Fintype κ]
    {S : Set (ι → ℂ)} {T : Set (ι ⊕ κ → ℂ)}
    (h : ∀ z ∈ T, z ∘ Sum.inl ∈ S)
    (hf : ∀ x ∈ S, ∃ p : MvPolynomial κ ℂ, (∃ y, eval y p ≠ 0) ∧
      ∀ y, eval y p ≠ 0 → Sum.elim x y ∈ T) :
    affineDim T = affineDim {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S} := by
  have he : vanishingIdeal T = vanishingIdeal {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S} := by
    ext q
    rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    refine ⟨?_, fun hq z hz ↦ hq z (h z hz)⟩
    intro hq z hz
    let x := z ∘ Sum.inl
    obtain ⟨p, ⟨y,hy⟩, hp⟩ := hf x hz
    have hs (i : ι ⊕ κ) :
        PolyOn (fun y : κ → ℂ ↦ y) (fun y ↦ Sum.elim x y i) := by
      cases i with
      | inl i => exact PolyOn.const _ (x i)
      | inr i => exact PolyOn.coord _ i
    obtain ⟨r,hr⟩ := PolyOn.eval (y := fun y ↦ Sum.elim x y) hs q
    change ∀ u : κ → ℂ, eval (Sum.elim x u) q = eval u r at hr
    letI : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
    have hrp : r * p = 0 := by
      apply MvPolynomial.funext
      intro u
      rw [map_mul, map_zero]
      by_cases hu : eval u p = 0
      · rw [hu, mul_zero]
      · rw [← hr, hq _ (hp u hu), zero_mul]
    have hp0 : p ≠ 0 := fun h0 ↦ hy (by rw [h0, map_zero])
    have hr0 := (mul_eq_zero.mp hrp).resolve_right hp0
    have hsplit : Sum.elim x (z ∘ Sum.inr) = z := by
      funext i
      cases i <;> rfl
    have heval := hr (z ∘ Sum.inr)
    rw [hsplit, hr0, map_zero] at heval
    exact heval
  unfold affineDim
  rw [he]

end HilbertModality
