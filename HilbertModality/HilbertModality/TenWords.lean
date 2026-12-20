import HilbertModality.CommonWords
import HilbertModality.TenTop

/-! One extra generator and two chains from degree one to the cutoff. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

theorem bound {P : ∀ A : LocalModel, (Fin 3 → A.carrier) → Prop}
    (r : ℕ → Middle.Model P) (hx : coord P 0 ^ (e+1) = 0)
    (hr : ∀ i, e ≤ i → r i = 0)
    (hm : ∀ S : Submodule ℂ (Middle.Model P), (∀ i : ℕ, coord P 0 ^ i ∈ S) →
      (∀ i, r i ∈ S) → coord P 2 ∈ S →
      (∀ i : ℕ, coord P 0 ^ i * coord P 1 ∈ S) ∧
      (∀ i : ℕ, coord P 0 ^ i * coord P 2 ∈ S) ∧
      (∀ i, r i * coord P 0 ∈ S) ∧ (∀ i, r i * coord P 1 ∈ S) ∧
      (∀ i, r i * coord P 2 ∈ S) ∧ coord P 2*coord P 0 ∈ S ∧
      coord P 2*coord P 1 ∈ S ∧ coord P 2*coord P 2 ∈ S) :
    FiniteDimensional ℂ (Middle.Model P) ∧ finrank ℂ (Middle.Model P) ≤ e+1+(e+1) := by
  let x := coord P 0
  let y := coord P 1
  let z := coord P 2
  let v : Fin (e+1) ⊕ Fin (e+1) → Middle.Model P :=
    Sum.elim (fun i ↦ x^i.val) (Fin.cons z (fun i : Fin e ↦ r i.val))
  let S := Submodule.span ℂ (Set.range v)
  have p (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hx]
    exact S.zero_mem
  have t (i : ℕ) : r i ∈ S := by
    by_cases hi : i < e
    · exact Submodule.subset_span ⟨.inr (Fin.succ ⟨i,hi⟩),
        by simp only [v,Sum.elim_inr,Fin.cons_succ]⟩
    rw [hr _ (le_of_not_gt hi)]
    exact S.zero_mem
  have hz : z ∈ S := Submodule.subset_span ⟨.inr 0,by simp [v]⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hm S p t hz
  apply word_bound v (by simpa using p 0)
  intro k i
  rcases k with k|k
  · fin_cases i
    · change x^k.val*x ∈ S
      rw [← pow_succ];exact p _
    · exact h1 _
    · exact h2 _
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · fin_cases i
    · exact h6
    · exact h7
    · exact h8
  · simp only [v,Sum.elim_inr,Fin.cons_succ]
    fin_cases i
    · exact h3 _
    · exact h4 _
    · exact h5 _

end HilbertModality.Ternary.Ten
