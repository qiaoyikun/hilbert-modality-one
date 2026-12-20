import HilbertModality.Presentations
import HilbertModality.Tables

/-!
Five targets, defined as propositions. No proof of a target or proof placeholder
is introduced. The numbered targets are collected in 'FiveStatements' below.
-/
namespace HilbertModality

/-- 1. Proposition 2.11, including the standard graded and lex realizations. -/
def AdmissibilityStatement : Prop :=
  ∀ H : HF, wellFormed H = true →
    (Admissible H ↔ Realizable H) ∧
    (Admissible H ↔ HasGradedQuotient H) ∧
    (Admissible H ↔ (X H).Nonempty) ∧
    (Admissible H ↔ (Y H).Nonempty) ∧
    (Admissible H → HasLexQuotient H)

/-- 2. The finiteness criterion of Proposition 2.7. -/
def FinitenessCriterion : Prop :=
  ∀ H : HF, Admissible H → (ModalityExactly H 0 ↔ FinitelyManyClasses H)

/-- Every intrinsic algebra is represented and conversely. The associated
relation on the two sides identifies exactly the same isomorphism classes. -/
def LawRealization (H : HF) : Prop :=
  (∀ A, HasHilbert A H → ∃ β ∈ X H, ModelsLaw A β) ∧
  (∀ β ∈ X H, ∃ A, HasHilbert A H ∧ ModelsLaw A β) ∧
  (∀ A B, HasHilbert A H → HasHilbert B H →
    ∀ β ∈ X H, ∀ γ ∈ X H, ModelsLaw A β → ModelsLaw B γ →
      (Isomorphic A B ↔ γ ∈ lawOrbit β))

/-- Totality on both sides and equivalence of orbit relations give a
bijection of orbit sets without choosing representatives. -/
def OrbitCorrespondence (H : HF) : Prop :=
  (∀ β ∈ X H, ∃ J, Presents H β J) ∧
  (∀ J ∈ Y H, ∃ β, Presents H β J) ∧
  (∀ β γ J K, Presents H β J → Presents H γ K →
    (γ ∈ lawOrbit β ↔ K ∈ idealOrbit H J))

/-- Corresponding orbits, equation (2.1) in the incidence argument. -/
def OrbitShift (H : HF) : Prop :=
  ∀ β J, Presents H β J →
    lawDim (lawOrbit β) + natDim (embDim H * radicalDim H) =
      idealDim H (idealOrbit H J) + natDim (radicalDim H ^ 2)

/-- A constructible union of orbits of fixed dimension and its full counterpart. -/
def UnionShift (H : HF) : Prop :=
  ∀ (j : ℕ) (S : Set (Law (radicalDim H))), S ⊆ Xstratum H j →
    ConstructibleSet (lawCoordinates '' S) → (∀ β ∈ S, lawOrbit β ⊆ S) →
    let R := {J | ∃ β ∈ S, Presents H β J}
    lawDim S + natDim (embDim H * radicalDim H) =
      idealDim H R + natDim (radicalDim H ^ 2)

/-- 3. Theorem 2.3, together with its pointwise interpretation.
There is no admissibility hypothesis on the positive-degree comparison.
Equality at every natural threshold includes the empty-locus convention. -/
def PresentationStatement : Prop :=
  ∀ H : HF, wellFormed H = true →
    LawRealization H ∧
    (1 ≤ lastDegree H →
      OrbitCorrespondence H ∧ OrbitShift H ∧ UnionShift H ∧
      (∀ r, ModalityAtLeast H r ↔ PresentationAtLeast H r) ∧
      (∀ r, ModalityAtLeast H r ↔ FamilyAtLeast H r))

def FiniteClassification : Prop :=
  ∀ H : HF, Admissible H → (ModalityExactly H 0 ↔ FiniteTemplate H)

def OneClassification : Prop :=
  ∀ H : HF, Admissible H → (ModalityExactly H 1 ↔ OneTemplate H)

def ThresholdClassification : Prop :=
  ∀ H : HF, Admissible H →
    (ModalityAtMost H 1 ↔ FiniteTemplate H ∨ OneTemplate H)

/-- Independent wording of the original question, with no reference to modality. -/
def IntrinsicFiniteClassification : Prop :=
  ∀ H : HF, Admissible H → (FinitelyManyClasses H ↔ FiniteTemplate H)

def RemainingCases : Prop :=
  ∀ H : HF, Admissible H → ¬ FiniteTemplate H → ¬ OneTemplate H →
    ModalityAtLeast H 2

/-- The additional exact-two clause at the end of Theorem 14.1. -/
def NarrowComplement : Prop :=
  ∀ k s : ℕ, 3 ≤ k →
    let H := narrow k s
    rowE H = false → f9 H = false → f10 H = false → ModalityExactly H 2

/-- 4. Theorem 14.1, its threshold formulation and its intrinsic finite part. -/
def ClassificationStatement : Prop :=
  FiniteClassification ∧ OneClassification ∧ RemainingCases ∧
  ThresholdClassification ∧ NarrowComplement ∧ IntrinsicFiniteClassification

/-- 5. Theorem 11.4. The right hand side is written independently of row E.
For positive s, s + 7 ≤ 2*k is the upper inequality s ≤ 2*k - 7. -/
def ExactTwoStatement : Prop :=
  ∀ k s : ℕ, 3 ≤ k →
    (ModalityExactly ([1,3] ++ List.replicate (k-1) 2 ++ List.replicate s 1) 2 ↔
      (k = 3 ∧ s = 1) ∨ (k = 4 ∧ s = 2) ∨ (3 ≤ s ∧ s + 7 ≤ 2*k))

def FiveStatements : Prop :=
  AdmissibilityStatement ∧ FinitenessCriterion ∧ PresentationStatement ∧
  ClassificationStatement ∧ ExactTwoStatement

end HilbertModality
