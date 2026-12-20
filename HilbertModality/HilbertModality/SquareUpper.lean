import HilbertModality.HigherModalityBounds

/-! An affine family of squares determines an affine family of products. -/
noncomputable section
namespace HilbertModality.SquareUpper
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}

/-- Recover multiplication from its diagonal. -/
def polar (q : V → V) (x y : V) := (2:ℂ)⁻¹ • (q (x+y)-q x-q y)

theorem read {β : Law d} (hb : ∀ x y, β x y = β y x) {q : V → V}
    (g : V ≃ₗ[ℂ] Vec d) (he : ∀ v, β (g v) (g v) = g (q v)) (x y : V) :
    g (polar q x y) = β (g x) (g y) := by
  rw [polar,map_smul,map_sub,map_sub,← he,← he,← he]
  simp only [map_add,LinearMap.add_apply,hb (g y) (g x)]
  rw [show β (g x) (g x)+β (g x) (g y)+(β (g x) (g y)+β (g y) (g y))
      -β (g x) (g x)-β (g y) (g y) = (2:ℂ) • β (g x) (g y) by rw [two_smul];abel]
  exact inv_smul_smul₀ (by norm_num) _

theorem line {q : ℂ → V → V} (h : ∀ u v, q u v = q 0 v + u • (q 1 v - q 0 v))
    (u : ℂ) (x y : V) : polar (q u) x y = polar (q 0) x y +
      u • (polar (q 1) x y-polar (q 0) x y) := by
  unfold polar
  rw [h u (x+y),h u x,h u y]
  simp only [smul_sub,smul_add,smul_comm (2:ℂ)⁻¹ u]
  abel

theorem bound {H : HF} {ι : Type} [Finite ι] (e : Vec (radicalDim H) ≃ₗ[ℂ] V)
    (q : ι → ℂ → V → V) (hq : ∀ k u v, q k u v = q k 0 v+u • (q k 1 v-q k 0 v))
    (hn : ∀ β ∈ X H, ∃ (k : ι) (u : ℂ) (g : V ≃ₗ[ℂ] Vec (radicalDim H)),
      ∀ v, β (g v) (g v) = g (q k u v)) : ModalityAtMost H 1 := by
  let p := fun k u i j ↦ e.symm (polar (q k u) (e (basisVector i)) (e (basisVector j)))
  apply modalityAtMost_of_affine_tables (fun k ↦ p k 0)
    (fun k i j ↦ p k 1 i j-p k 0 i j)
  intro A ha
  obtain ⟨β,hβ,f,_,hr,hf⟩ := ha.exists_law
  obtain ⟨k,u,g,hg⟩ := hn β hβ
  refine ⟨k,u,f.comp (e.trans g).toLinearMap,?_,?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top f
      (LinearMap.range_eq_top.mpr (e.trans g).surjective),hr]
  intro i j
  have hp : p k 0 i j+u • (p k 1 i j-p k 0 i j) = p k u i j := by
    unfold p
    rw [line (hq k) u,map_add,map_smul,map_sub]
  rw [hp]
  simp only [p,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,read hβ.2.1 g hg,hf]

end HilbertModality.SquareUpper
