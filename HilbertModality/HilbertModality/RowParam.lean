import HilbertModality.RowSparse
import HilbertModality.RowCount

/-! A polynomial parametrisation of substitutions, linear in the matrix
parameters. The common scaling of the matrix and row coefficients saves one. -/
noncomputable section
namespace HilbertModality.Rows.Orbit
open TopLayer
variable {m n d : ℕ} {α ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype σ]

abbrev Params (m : ℕ) (α κ : Type) := Fin m ⊕ (α × κ) → ℂ

def evaluate (M : σ → Vec m → Subst n) (w : ι → W) (f : κ → Row) (v : ι → α)
    (s : σ) (z : Params m α κ) (i : ι) :=
  ∑ j, z (.inr (v i,j)) * pull (M s (z ∘ Sum.inl)) (w i) (f j)

def cover (M : σ → Vec m → Subst n) (w : ι → W) (f : κ → Row) (v : ι → α) :=
  ⋃ s, evaluate M w f v s '' {z | ∃ i, z (.inl i) ≠ 0}

theorem dimension (M : σ → Vec m → Subst n)
    (hM : ∀ s i j, PolyOn id (fun z : Params m α κ ↦ M s (z ∘ Sum.inl) i j))
    (hscale : ∀ s x c, M s (fun i ↦ c * x i) = fun i ↦ c • M s x i)
    (w : ι → W) (hw : ∀ i, (w i).card = d) (f : κ → Row) (v : ι → α) :
    affineDim (cover M w f v) ≤ natDim (m + Fintype.card α * Fintype.card κ - 1) := by
  apply affineDim_iUnion_le
  intro s
  have hp (i : ι) : PolyOn id (fun z : Params m α κ ↦ evaluate M w f v s z i) := by
    refine PolyOn.sum (f := fun z j ↦ z (.inr (v i,j)) *
      pull (M s (z ∘ Sum.inl)) (w i) (f j)) ?_
    intro j
    exact (PolyOn.coord id _).mul (pull_poly (hM s) _ _)
  have he (z : Params m α κ) (t : ℂ) (ht : t ≠ 0) :
      evaluate M w f v s (Sum.elim (fun i ↦ t * z (.inl i))
        (fun i ↦ (t^d)⁻¹ * z (.inr i))) = evaluate M w f v s z := by
    funext i
    unfold evaluate
    apply Finset.sum_congr rfl
    intro j _
    change ((t^d)⁻¹ * z (.inr (v i,j))) *
      pull (M s (fun a ↦ t * (z ∘ Sum.inl) a)) (w i) (f j) = _
    rw [hscale,pull_smul,hw,smul_eq_mul,mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero _ ht),
      one_mul]
  simpa only [Fintype.card_fin,Fintype.card_prod] using affineDim_weighted_scaling d _ hp he

end HilbertModality.Rows.Orbit
