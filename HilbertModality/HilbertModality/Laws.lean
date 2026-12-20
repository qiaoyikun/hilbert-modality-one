import HilbertModality.Algebras
import HilbertModality.Geometry
import Mathlib.LinearAlgebra.BilinearMap

/-! The law space of the radical. Its coordinates have no unit slot. -/
noncomputable section
namespace HilbertModality

abbrev Vec (d : ℕ) := Fin d → ℂ
abbrev Law (d : ℕ) := Vec d →ₗ[ℂ] Vec d →ₗ[ℂ] Vec d
abbrev LawIndex (d : ℕ) := Fin d × Fin d × Fin d

def basisVector {d : ℕ} (i : Fin d) : Vec d := Pi.single i 1

def lawCoordinates {d : ℕ} (β : Law d) : LawIndex d → ℂ :=
  fun (i,j,k) => β (basisVector i) (basisVector j) k

/-- Offset indexing: powerFromOne β t is V^(t+1), starting at V itself. -/
def powerFromOne {d : ℕ} (β : Law d) : ℕ → Submodule ℂ (Vec d)
  | 0 => ⊤
  | t+1 => Submodule.span ℂ {z | ∃ x y, y ∈ powerFromOne β t ∧ z = β x y}

/-- Symmetry and associativity are enforced on the locus.
The rank at t=e is zero. The field uses d=0 and gives the singleton zero law. -/
def X (H : HF) : Set (Law (radicalDim H)) :=
  {β | wellFormed H = true ∧
    (∀ u v, β u v = β v u) ∧
    (∀ u v w, β (β u v) w = β u (β v w)) ∧
    powerFromOne β (lastDegree H) = ⊥ ∧
    ∀ t ≤ lastDegree H,
      Module.finrank ℂ (powerFromOne β t) = (H.drop (t+1)).sum}

/-- All changes of basis of the radical. The equation is transport of multiplication. -/
def lawOrbit {d : ℕ} (β : Law d) : Set (Law d) :=
  {γ | ∃ g : Vec d ≃ₗ[ℂ] Vec d, ∀ u v, g (β u v) = γ (g u) (g v)}

def lawDim {d : ℕ} (S : Set (Law d)) : Dim := affineDim (lawCoordinates '' S)

def Xstratum (H : HF) (j : ℕ) : Set (Law (radicalDim H)) :=
  {β | β ∈ X H ∧ lawDim (lawOrbit β) = natDim j}

/-- Definition 2.1 in threshold form. Every nonempty orbit dimension stratum
participates. In particular an empty locus never has modality at least zero. -/
def ModalityAtLeast (H : HF) (r : ℕ) : Prop :=
  ∃ j : ℕ, (Xstratum H j).Nonempty ∧ natDim (j+r) ≤ lawDim (Xstratum H j)

def ModalityExactly (H : HF) (r : ℕ) : Prop :=
  ModalityAtLeast H r ∧ ¬ ModalityAtLeast H (r+1)

def ModalityAtMost (H : HF) (r : ℕ) : Prop := ¬ ModalityAtLeast H (r+1)

/-- Restriction of multiplication to the maximal ideal in some linear coordinates.
The embedding is existential, so the algebra has no chosen marking. -/
def ModelsLaw {d : ℕ} (A : LocalModel) (β : Law d) : Prop :=
  ∃ f : Vec d →ₗ[ℂ] A.carrier, Function.Injective f ∧
    LinearMap.range f = powerSpace A 1 ∧ ∀ u v, f (β u v) = f u * f v

/-- A family in Definition 2.2 with affine irreducible parameter variety.
Finiteness is required for the full inverse image of each orbit. -/
def LawFamily (H : HF) {m : ℕ} (P : Set (Vec m))
    (f : Vec m → Law (radicalDim H)) : Prop :=
  IrreducibleAffine P ∧ (∀ x ∈ P, f x ∈ X H) ∧
  (∀ c : LawIndex (radicalDim H), ∃ p : Poly m,
    ∀ x ∈ P, lawCoordinates (f x) c = MvPolynomial.eval x p) ∧
  ∀ β ∈ X H, {x | x ∈ P ∧ f x ∈ lawOrbit β}.Finite

def FamilyAtLeast (H : HF) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (P : Set (Vec m)) (f : Vec m → Law (radicalDim H)),
    LawFamily H P f ∧ natDim r ≤ affineDim P

end HilbertModality
