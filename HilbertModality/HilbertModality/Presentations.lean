import HilbertModality.Laws

/-! The ideal model. The ambient algebra is truncated, but J is not required
to be homogeneous. Grassmannian subsets are measured in normalized quotient charts. -/
noncomputable section
namespace HilbertModality

def variableIdeal (n : ℕ) : Ideal (Poly n) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin n → Poly n))

def cutoff (H : HF) : Ideal (Poly (embDim H)) :=
  variableIdeal (embDim H) ^ (lastDegree H + 1)

abbrev Trunc (H : HF) := Poly (embDim H) ⧸ cutoff H

def plusIdeal (H : HF) : Ideal (Trunc H) :=
  Ideal.map (Ideal.Quotient.mk (cutoff H)) (variableIdeal (embDim H))

/-- Image of the i-th power of the augmentation ideal in T/J. -/
def quotientPower (H : HF) (J : Ideal (Trunc H)) (i : ℕ) :
    Submodule ℂ (Trunc H ⧸ J) :=
  Submodule.restrictScalars ℂ (Ideal.map (Ideal.Quotient.mk J) (plusIdeal H ^ i))

def Y (H : HF) : Set (Ideal (Trunc H)) :=
  {J | wellFormed H = true ∧ J ≤ plusIdeal H ^ 2 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ lastDegree H + 1 →
      Module.finrank ℂ (quotientPower H J i) = (H.drop i).sum}

/-- The full substitution group, including nonlinear changes of generators. -/
def idealOrbit (H : HF) (J : Ideal (Trunc H)) : Set (Ideal (Trunc H)) :=
  {K | ∃ σ : Trunc H ≃ₐ[ℂ] Trunc H, K = Ideal.map σ.toRingEquiv.toRingHom J}

/-- J presents β if multiplication on the radical of T/J pulls back to β. -/
def Presents (H : HF) (β : Law (radicalDim H)) (J : Ideal (Trunc H)) : Prop :=
  β ∈ X H ∧ J ∈ Y H ∧
  ∃ f : Vec (radicalDim H) →ₗ[ℂ] (Trunc H ⧸ J),
    Function.Injective f ∧ LinearMap.range f = quotientPower H J 1 ∧
    ∀ u v, f (β u v) = f u * f v

/-- Padded words. The empty product represents 1, even for e=0.
Every monomial of degree at most e is represented, possibly more than once. -/
abbrev Word (H : HF) := Fin (lastDegree H) → Option (Fin (embDim H))

def wordValue (H : HF) (w : Word H) : Trunc H :=
  Ideal.Quotient.mk (cutoff H)
    (∏ i, (w i).elim (1 : Poly (embDim H)) MvPolynomial.X)

/-- Use T rather than T₊ as ambient vector space, so the quotient has D+1
coordinates. The marked vectors are required to map to the standard basis.
Consequently there is at most one such linear map at each J in this chart. -/
abbrev QuotIndex (H : HF) := Fin (radicalDim H + 1)
abbrev Marks (H : HF) := QuotIndex H → Trunc H
abbrev ChartIndex (H : HF) := Word H × QuotIndex H

def chart (H : HF) (S : Set (Ideal (Trunc H))) (u : Marks H) :
    Set (ChartIndex H → ℂ) :=
  {z | ∃ J ∈ S, ∃ q : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1),
    (∀ i, q (u i) = basisVector i) ∧
    (∀ a, q a = 0 ↔ a ∈ J) ∧
    ∀ w i, z (w,i) = q (wordValue H w) i}

/-- Dimension in Grassmannian charts. Each chart uses fixed marks.
There is no dimension contribution from varying a basis of the quotient. -/
def idealDim (H : HF) (S : Set (Ideal (Trunc H))) : Dim :=
  ⨆ u : Marks H, affineDim (chart H S u)

def Ystratum (H : HF) (j : ℕ) : Set (Ideal (Trunc H)) :=
  {J | J ∈ Y H ∧ idealDim H (idealOrbit H J) = natDim j}

def PresentationAtLeast (H : HF) (r : ℕ) : Prop :=
  ∃ j : ℕ, (Ystratum H j).Nonempty ∧ natDim (j+r) ≤ idealDim H (Ystratum H j)

end HilbertModality
