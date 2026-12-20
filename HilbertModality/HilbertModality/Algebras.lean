import HilbertModality.Numerics
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The intrinsic algebra problem. No law, orbit or geometric dimension occurs here. -/
noncomputable section
namespace HilbertModality

/-- Carriers live in Type, which includes every ℂ^d. There is no basis or marking.
The residue condition is a property of the canonical map, not extra data. -/
structure LocalModel where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra ℂ carrier]
  [finiteDim : FiniteDimensional ℂ carrier]
  [localRing : IsLocalRing carrier]
  [artinian : IsArtinianRing carrier]
  residue : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField carrier))

attribute [instance] LocalModel.ring LocalModel.alg LocalModel.finiteDim
  LocalModel.localRing LocalModel.artinian

def maximal (A : LocalModel) : Ideal A.carrier := IsLocalRing.maximalIdeal A.carrier

/-- The i-th ordinary ideal power, viewed over ℂ. Power zero is the whole ring. -/
def powerSpace (A : LocalModel) (i : ℕ) : Submodule ℂ A.carrier :=
  Submodule.restrictScalars ℂ (maximal A ^ i)

/-- Pull the next power back along the inclusion of the current power.
The comap represents m^(i+1) inside m^i. -/
def layerRank (A : LocalModel) (i : ℕ) : ℕ :=
  let U := powerSpace A i
  let W := powerSpace A (i+1)
  Module.finrank ℂ (U ⧸ (W.comap U.subtype))

def HasHilbert (A : LocalModel) (H : HF) : Prop :=
  wellFormed H = true ∧
  maximal A ^ lastDegree H ≠ ⊥ ∧ maximal A ^ (lastDegree H + 1) = ⊥ ∧
  ∀ i : ℕ, layerRank A i = coeff H i

def Realizable (H : HF) : Prop := ∃ A : LocalModel, HasHilbert A H

/-- Unmarked, unital ℂ-algebra isomorphism. -/
def Isomorphic (A B : LocalModel) : Prop := Nonempty (A.carrier ≃ₐ[ℂ] B.carrier)

/-- A finite family of representatives, with no uniqueness requirement. -/
def FinitelyManyClasses (H : HF) : Prop :=
  ∃ (r : ℕ) (R : Fin r → LocalModel),
    (∀ k, HasHilbert (R k) H) ∧
    ∀ A : LocalModel, HasHilbert A H → ∃ k, Isomorphic A (R k)

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Standard graded realization is an independent part of Proposition 2.11. -/
def GradedRealization (H : HF) (I : Ideal (Poly (embDim H))) : Prop :=
  (∀ p ∈ I, ∀ i, MvPolynomial.homogeneousComponent i p ∈ I) ∧
  ∀ i : ℕ, Module.finrank ℂ
    ((MvPolynomial.homogeneousSubmodule (Fin (embDim H)) ℂ i).map
      (Ideal.Quotient.mkₐ ℂ I).toLinearMap) = coeff H i

def HasGradedQuotient (H : HF) : Prop :=
  ∃ I : Ideal (Poly (embDim H)), GradedRealization H I

/-- For equal total degree, larger exponent at the largest differing variable
means a later word in the order of Section 2. The ideal contains final segments. -/
def IsLexIdeal {n : ℕ} (I : Ideal (Poly n)) : Prop :=
  let mon := fun a : Fin n →₀ ℕ => MvPolynomial.monomial a (1 : ℂ)
  I = Ideal.span {p | p ∈ I ∧ ∃ a, p = mon a} ∧
  ∀ a b : Fin n →₀ ℕ, (∑ i, a i) = (∑ i, b i) →
    (∃ j, a j < b j ∧ ∀ i, j < i → a i = b i) → mon a ∈ I → mon b ∈ I

def HasLexQuotient (H : HF) : Prop :=
  ∃ I : Ideal (Poly (embDim H)), GradedRealization H I ∧ IsLexIdeal I

end HilbertModality
