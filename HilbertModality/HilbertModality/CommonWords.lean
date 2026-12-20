import HilbertModality.WordBound
import HilbertModality.Triple

/-! The common quotient of a class of marked algebras. Only the first two
or three coordinates need to generate the maximal ideal. -/
noncomputable section
namespace HilbertModality.Middle
open Module MvPolynomial
variable {n : ℕ} (P : ∀ A : LocalModel, (Fin n → A.carrier) → Prop)

def common : Ideal (Poly n) :=
  ⨅ (A : LocalModel) (v : Fin n → A.carrier) (_ : P A v),
    RingHom.ker (aeval v : Poly n →ₐ[ℂ] A.carrier)

abbrev Model := Poly n ⧸ common P

def coord (i : Fin n) : Model P := Ideal.Quotient.mkₐ ℂ (common P) (MvPolynomial.X i)

theorem transfer (p q : Poly n)
    (h : ∀ A v, P A v → aeval v p = aeval v q) :
    Ideal.Quotient.mkₐ ℂ (common P) p = Ideal.Quotient.mkₐ ℂ (common P) q := by
  apply Ideal.Quotient.eq.mpr
  simp only [common,Submodule.mem_iInf,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact h

variable {P} {A : LocalModel} {v : Fin n → A.carrier} {d : ℕ}
/-- The quotient map attached to a marked model satisfying the prescribed relations. -/
def evaluate (hv : P A v) : Model P →ₐ[ℂ] A.carrier :=
  Ideal.Quotient.liftₐ (common P) (aeval v)
    (show common P ≤ RingHom.ker (aeval v : Poly n →ₐ[ℂ] A.carrier) from
      iInf_le_of_le A (iInf_le_of_le v (iInf_le _ hv)))

@[simp] theorem evaluate_coord (hv : P A v) (i : Fin n) : evaluate hv (coord P i) = v i := by
  simp [evaluate, coord]

/-- Equality in the common quotient is detected on all marked models.
Together with `← forall_and` this transfers a whole multiplication table at once. -/
theorem eq_iff_evaluate {u w : Model P} :
    u = w ↔ ∀ (B : LocalModel) (b : Fin n → B.carrier) (h : P B b), evaluate h u = evaluate h w := by
  refine ⟨fun e _ _ h ↦ congrArg (evaluate h) e, ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (common P) u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (common P) w
  intro h
  exact transfer P p q fun B b hb ↦ h B b hb

theorem realize (hv : P A v)
    (hd : FiniteDimensional ℂ (Model P) ∧ finrank ℂ (Model P) ≤ d)
    (hr : finrank ℂ A.carrier = d)
    (hg : ∀ f : Model P →ₐ[ℂ] A.carrier, (∀ i, v i ∈ f.range) → Function.Surjective f) :
    Nonempty (Model P ≃ₐ[ℂ] A.carrier) := by
  exact equiv_of_bound (evaluate hv)
    (hg _ fun i ↦ ⟨coord P i, evaluate_coord hv i⟩) hd hr

end HilbertModality.Middle
