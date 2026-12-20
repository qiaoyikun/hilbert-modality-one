import HilbertModality.NormalForms

/-! A finite collection of affine lines of multiplication tables suffices
for an upper bound of one. A table need only represent an algebra at the
parameters arising from the normal forms. -/
noncomputable section
namespace HilbertModality
open Module

namespace Tables
variable {d : ℕ} {A : LocalModel}

private theorem product {β : Law d} (f : Vec d →ₗ[ℂ] A.carrier)
    (h : ∀ i j, f (β (basisVector i) (basisVector j)) = f (basisVector i)*f (basisVector j))
    (u v : Vec d) : f (β u v) = f u * f v := by
  have he (w : Vec d) : ∑ i, w i • basisVector i = w := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr w
  rw [← he u,← he v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,h]

private theorem faithful (f : Vec d →ₗ[ℂ] A.carrier)
    (hr : LinearMap.range f = powerSpace A 1) (hd : finrank ℂ (powerSpace A 1) = d) :
    Function.Injective f := by
  have he := f.finrank_range_add_finrank_ker
  rw [hr,hd,show finrank ℂ (Vec d) = d by simp [Vec]] at he
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end Tables

theorem modalityAtMost_of_affine_tables {H : HF} {ι : Type} [Finite ι]
    (p q : ι → Fin (radicalDim H) → Fin (radicalDim H) → Vec (radicalDim H))
    (h : ∀ A : LocalModel, HasHilbert A H →
      ∃ (k : ι) (c : ℂ) (f : Vec (radicalDim H) →ₗ[ℂ] A.carrier),
        LinearMap.range f = powerSpace A 1 ∧
        ∀ i j, f (p k i j + c • q k i j) = f (basisVector i)*f (basisVector j)) :
    ModalityAtMost H 1 := by
  let g := fun (k : ι) (x : Vec 1) ↦ lawOfCoordinates
    (fun l ↦ (p k l.1 l.2.1 + x 0 • q k l.1 l.2.1) l.2.2)
  apply modalityAtMost_of_polynomial_cover (fun k ↦ {x | g k x ∈ X H}) g
  · exact fun _ _ hx ↦ hx
  · rintro k ⟨i,j,l⟩
    refine ⟨MvPolynomial.C (p k i j l) + MvPolynomial.X 0 * MvPolynomial.C (q k i j l),?_⟩
    intro x _
    simp [g]
  · intro β hβ
    obtain ⟨A,ha,hm⟩ := (lawRealization H).2.1 β hβ
    obtain ⟨k,c,f,hr,hf⟩ := h A ha
    let x : Vec 1 := fun _ ↦ c
    have hg : ModelsLaw A (g k x) := by
      refine ⟨f,Tables.faithful f hr (by simp [ha.power_rank,radicalDim]),hr,
        Tables.product f ?_⟩
      intro i j
      have he : g k x (basisVector i) (basisVector j) = p k i j + c • q k i j := by
        funext l
        change lawCoordinates (g k x) (i,j,l) = _
        simp [g,x]
      rw [he,hf]
    exact ⟨k,x,hg.mem_X ha,(isomorphic_iff_lawOrbit hm hg).mp ⟨AlgEquiv.refl⟩⟩

end HilbertModality
