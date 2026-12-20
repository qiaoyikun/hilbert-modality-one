import HilbertModality.CommonWords
import HilbertModality.TwoWeights

/-! Spanning by three lists of lengths e+1, e and e-1. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

theorem bound {P : ∀ A : LocalModel, (Fin 2 → A.carrier) → Prop}
    (r : ℕ → Middle.Model P)
    (hx : coord P 0 ^ (e+1) = 0) (hy : coord P 0 ^ e * coord P 1 = 0)
    (hr : ∀ i, e-1 ≤ i → r i = 0)
    (hm : ∀ S : Submodule ℂ (Middle.Model P), (∀ i : ℕ, coord P 0 ^ i ∈ S) →
      (∀ i : ℕ, coord P 0 ^ i * coord P 1 ∈ S) → (∀ i, r i ∈ S) →
      (∀ i : ℕ, coord P 0 ^ i * coord P 1 ^ 2 ∈ S) ∧
      (∀ i, r i * coord P 0 ∈ S) ∧ (∀ i, r i * coord P 1 ∈ S)) :
    FiniteDimensional ℂ (Middle.Model P) ∧ finrank ℂ (Middle.Model P) ≤ e+1+(e+(e-1)) := by
  let x := coord P 0
  let y := coord P 1
  let v : Fin (e+1) ⊕ Fin (e+(e-1)) → Middle.Model P :=
    Sum.elim (fun i ↦ x^i.val) (Fin.append (fun i : Fin e ↦ x^i.val*y)
      (fun i : Fin (e-1) ↦ r i.val))
  let S := Submodule.span ℂ (Set.range v)
  have p (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hx]
    exact S.zero_mem
  have q (i : ℕ) : x^i*y ∈ S := by
    by_cases hi : i < e
    · exact Submodule.subset_span ⟨.inr (Fin.castAdd (e-1) ⟨i,hi⟩),
        by simp only [v,Sum.elim_inr,Fin.append_left]⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hi)
    rw [pow_add,mul_assoc,hy,mul_zero]
    exact S.zero_mem
  have t (i : ℕ) : r i ∈ S := by
    by_cases hi : i < e-1
    · exact Submodule.subset_span ⟨.inr (Fin.natAdd e ⟨i,hi⟩),
        by simp only [v,Sum.elim_inr,Fin.append_right]⟩
    rw [hr _ (le_of_not_gt hi)]
    exact S.zero_mem
  obtain ⟨h1,h2,h3⟩ := hm S p q t
  apply word_bound v (by simpa using p 0)
  intro k i
  rcases k with k|k
  · fin_cases i
    · change x^k.val*x ∈ S
      rw [← pow_succ];exact p _
    · exact q _
  refine Fin.addCases ?_ ?_ k
  · intro j
    simp only [v,Sum.elim_inr,Fin.append_left]
    fin_cases i
    · change x^j.val*y*x ∈ S
      rw [mul_right_comm,← pow_succ];exact q _
    · change x^j.val*y*y ∈ S
      rw [mul_assoc,← pow_two];exact h1 _
  · intro j
    simp only [v,Sum.elim_inr,Fin.append_right]
    fin_cases i
    · exact h2 _
    · exact h3 _

end HilbertModality.Binary.Eight
