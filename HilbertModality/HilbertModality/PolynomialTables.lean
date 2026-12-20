import HilbertModality.HigherModalityBounds

/-! Upper bounds by finite collections of polynomial multiplication tables. -/
noncomputable section
namespace HilbertModality
open Module

namespace ParametricTables
variable {d : ℕ} {A : LocalModel}

theorem product {β : Law d} (f : Vec d →ₗ[ℂ] A.carrier)
    (h : ∀ i j, f (β (basisVector i) (basisVector j)) = f (basisVector i)*f (basisVector j))
    (u v : Vec d) : f (β u v) = f u * f v := by
  have he (w : Vec d) : ∑ i, w i • basisVector i = w := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr w
  rw [← he u,← he v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,h]

theorem faithful (f : Vec d →ₗ[ℂ] A.carrier)
    (hr : LinearMap.range f = powerSpace A 1) (hd : finrank ℂ (powerSpace A 1) = d) :
    Function.Injective f := by
  have he := f.finrank_range_add_finrank_ker
  rw [hr,hd,show finrank ℂ (Vec d) = d by simp [Vec]] at he
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end ParametricTables

/-- Pointwise realization of polynomial tables is sufficient for an upper bound.
Only parameters that represent models need to give associative laws. -/
theorem modalityAtMost_of_polynomial_tables {H : HF} {ι : Type} [Finite ι] {m : ℕ}
    (p : ι → Vec m → Fin (radicalDim H) → Fin (radicalDim H) → Vec (radicalDim H))
    (hp : ∀ k i j l, ∃ q : MvPolynomial (Fin m) ℂ, ∀ u,
      MvPolynomial.eval u q = p k u i j l)
    (h : ∀ A : LocalModel, HasHilbert A H →
      ∃ (k : ι) (u : Vec m) (f : Vec (radicalDim H) →ₗ[ℂ] A.carrier),
        LinearMap.range f = powerSpace A 1 ∧
        ∀ i j, f (p k u i j) = f (basisVector i)*f (basisVector j)) :
    ModalityAtMost H m := by
  let g := fun (k : ι) (x : Vec m) ↦ lawOfCoordinates (fun l ↦ p k x l.1 l.2.1 l.2.2)
  apply modalityAtMost_of_polynomial_cover (fun k ↦ {x | g k x ∈ X H}) g
  · exact fun _ _ hx ↦ hx
  · rintro k ⟨i,j,l⟩
    obtain ⟨q,hq⟩ := hp k i j l
    refine ⟨q,?_⟩
    intro x _
    simp [g,hq]
  · intro β hβ
    obtain ⟨A,ha,hm⟩ := (lawRealization H).2.1 β hβ
    obtain ⟨k,x,f,hr,hf⟩ := h A ha
    have hg : ModelsLaw A (g k x) := by
      refine ⟨f,ParametricTables.faithful f hr (by simp [ha.power_rank,radicalDim]),hr,
        ParametricTables.product f ?_⟩
      intro i j
      have he : g k x (basisVector i) (basisVector j) = p k x i j := by
        funext l
        change lawCoordinates (g k x) (i,j,l) = _
        simp [g]
      rw [he,hf]
    exact ⟨k,x,hg.mem_X ha,(isomorphic_iff_lawOrbit hm hg).mp ⟨AlgEquiv.refl⟩⟩

end HilbertModality
