import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! Algebraic dimensions. All coordinate index types used below are finite.
The usual topology on complex numbers is never used. -/
noncomputable section
namespace HilbertModality

open scoped ENat

abbrev Dim := WithBot ℕ∞

def natDim (d : ℕ) : Dim := ((d : ℕ∞) : WithBot ℕ∞)

/-- Dimension of the Zariski closure in the indicated affine space. -/
def affineDim {ι : Type} (S : Set (ι → ℂ)) : Dim :=
  ringKrullDim (MvPolynomial ι ℂ ⧸ MvPolynomial.vanishingIdeal S)

def AlgebraicSet {ι : Type} (S : Set (ι → ℂ)) : Prop :=
  S = MvPolynomial.zeroLocus (MvPolynomial.vanishingIdeal S)

/-- A finite union of differences of closed affine sets. -/
def ConstructibleSet {ι : Type} (S : Set (ι → ℂ)) : Prop :=
  ∃ (k : ℕ) (C D : Fin k → Set (ι → ℂ)),
    (∀ i, AlgebraicSet (C i) ∧ AlgebraicSet (D i)) ∧
    ∀ x, x ∈ S ↔ ∃ i, x ∈ C i ∧ x ∉ D i

/-- A nonempty irreducible closed affine variety. -/
def IrreducibleAffine {ι : Type} (P : Set (ι → ℂ)) : Prop :=
  P.Nonempty ∧ AlgebraicSet P ∧ (MvPolynomial.vanishingIdeal P).IsPrime

end HilbertModality
