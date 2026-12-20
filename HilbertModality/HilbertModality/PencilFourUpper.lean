import HilbertModality.QuartetUpper
import HilbertModality.PencilFour
import HilbertModality.SquareUpper

/-! Pencils of outputs and the four-generator plateau bound. -/
noncomputable section
namespace HilbertModality.Pencil4
open Module Conics

def Normal (β : Law 6) (w : Label) (u : ℂ) : Prop :=
  ∃ g : (W × U) ≃ₗ[ℂ] Vec 6, ∀ v, β (g v) (g v) = g (rep w u v.2, 0)

theorem normal {β : Law 6} (hs : ∀ u v, β u v = β v u)
    (h1 : Module.finrank ℂ (powerFromOne β 1) = 2) (h2 : powerFromOne β 2 = ⊥) :
    ∃ w u, Normal β w u := by
  let P := powerFromOne β 1
  obtain ⟨S, hu⟩ := P.exists_isCompl
  have hd : Module.finrank ℂ S = 4 := by
    have h := Submodule.finrank_add_eq_of_isCompl hu
    rw [show Module.finrank ℂ P = 2 from h1] at h
    rw [show Module.finrank ℂ (Vec 6) = 6 by simp [Vec]] at h
    omega
  let e : W ≃ₗ[ℂ] P := LinearEquiv.ofFinrankEq _ _ (by
    rw [show finrank ℂ P = 2 from h1];simp [W,finrank_prod])
  let k : U ≃ₗ[ℂ] S := LinearEquiv.ofFinrankEq _ _ (by rw [hd];simp [U,V,W,finrank_prod])
  let p := e.symm.toLinearMap.comp (P.linearProjOfIsCompl S hu)
  let i := S.subtype.comp k.toLinearMap
  let Q := p.compQuadraticMap ((LinearMap.BilinMap.toQuadraticMap β).comp i)
  obtain ⟨w,u,g₀,h,hg⟩ := classify ((LinearMap.fst ℂ ℂ ℂ).compQuadraticMap Q)
    ((LinearMap.snd ℂ ℂ ℂ).compQuadraticMap Q)
  let g := g₀.trans k
  let f := ((h.trans e).prodCongr g).trans (P.prodEquivOfIsCompl S hu)
  have hz (u : Vec 6) (z : P) : β u z.val = 0 := by
    have hm : β u z.val ∈ powerFromOne β 2 := by
      rw [powerFromOne]
      exact Submodule.subset_span ⟨u, z.val, z.property, rfl⟩
    rw [h2] at hm
    exact hm
  have hz' (z : P) (u : Vec 6) : β z.val u = 0 := (hs _ _).trans (hz u z)
  refine ⟨w,u,f, ?_⟩
  intro v
  have hf (z : W × U) : f z = (e (h z.1)).val + (g z.2).val := rfl
  rw [hf, hf]
  simp only [map_add, LinearMap.add_apply, hz', hz, zero_add, add_zero, map_zero,
    Submodule.coe_zero]
  have hm : β (g v.2).val (g v.2).val ∈ P := by
    unfold P
    rw [powerFromOne]
    exact Submodule.subset_span ⟨_, _, Submodule.mem_top, rfl⟩
  let a : P := ⟨_, hm⟩
  have hp : e.symm a = h (rep w u v.2) := by
    rw [← hg]
    change e.symm a = e.symm (P.linearProjOfIsCompl S hu a.val)
    rw [Submodule.linearProjOfIsCompl_apply_left]
  exact congrArg Subtype.val (e.symm_apply_eq.mp hp)

theorem upper : ModalityAtMost [1,4,2] 1 := by
  let e : Vec 6 ≃ₗ[ℂ] W × U := LinearEquiv.ofFinrankEq _ _
    (by simp [Vec,W,U,V,finrank_prod])
  apply SquareUpper.bound e (fun k u v ↦ (rep k u v.2,0))
  · intro k u v
    apply Prod.ext
    · exact rep_line k u v.2
    simp
  intro β h
  apply normal h.2.1 _ h.2.2.2.1
  exact h.2.2.2.2 1 (show 1 ≤ 2 by decide)

/-- Row F with no trailing ones, including the pencil in degree two. -/
theorem plateau (t : ℕ) (ht : 1 ≤ t) :
    ModalityAtMost ([1,4] ++ block 2 t) 1 := by
  rcases ht.eq_or_lt with h|h
  · subst t;exact upper
  exact Quartet.longPlateau _ h
end HilbertModality.Pencil4
