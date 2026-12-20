import HilbertModality.WordBound

/-! Common dimension and isomorphism tests for the two-generator presentations. -/
noncomputable section
namespace HilbertModality.Binary
open Module

/-- It suffices to check closure under the two variables on the proposed spanning words. -/
theorem dimension_of_words {I : Ideal (Poly 2)} {d m : ℕ}
    (v : Fin d ⊕ Fin m → Poly 2 ⧸ I)
    (h1 : 1 ∈ Submodule.span ℂ (Set.range v))
    (hm : ∀ j i, v j * Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i) ∈
      Submodule.span ℂ (Set.range v)) :
    FiniteDimensional ℂ (Poly 2 ⧸ I) ∧ finrank ℂ (Poly 2 ⧸ I) ≤ d + m :=
  word_bound v h1 hm

/-- Evaluation at a generating pair identifies a quotient of at most the target dimension. -/
theorem Gen.quotient_equiv {A : LocalModel} {x y : A.carrier} {n : ℕ} {I : Ideal (Poly 2)}
    (h : Gen A x y) (hn : IsNilpotent (maximal A))
    (hd : FiniteDimensional ℂ (Poly 2 ⧸ I) ∧ finrank ℂ (Poly 2 ⧸ I) ≤ n)
    (hr : finrank ℂ A.carrier = n)
    (hc : I ≤ RingHom.ker (MvPolynomial.aeval ![x,y] : Poly 2 →ₐ[ℂ] A.carrier)) :
    Nonempty ((Poly 2 ⧸ I) ≃ₐ[ℂ] A.carrier) := by
  let f := Ideal.Quotient.liftₐ I (MvPolynomial.aeval ![x,y]) hc
  obtain ⟨e,he⟩ := hn
  have hs : Function.Surjective f.toLinearMap := h.onto he f
    ⟨Ideal.Quotient.mk I (MvPolynomial.X 0), by simp [f]⟩
    ⟨Ideal.Quotient.mk I (MvPolynomial.X 1), by simp [f]⟩
  exact equiv_of_bound f hs hd hr

end HilbertModality.Binary
