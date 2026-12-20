import HilbertModality.DoubleConic
import HilbertModality.SplitConic

/-! A nonzero radical vector reduces the first form to a binary one. -/
noncomputable section
namespace HilbertModality.Conics
open Module

theorem binary (A : Form) (hs : ∀ u v, A u v = A v u) {r : V}
    (hr : r ≠ 0) (hz : A r = 0) :
    ∃ (i j : Bool) (g : V ≃ₗ[ℂ] V), ∀ x y z : ℂ,
      A (g (x,y,z)) (g (x,y,z)) = bit i*x^2 + bit j*y^2 := by
  let R := Submodule.span ℂ ({r} : Set V)
  obtain ⟨U,hU⟩ := R.exists_isCompl
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ V r hr
  have hd : finrank ℂ U = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hU
    rw [← e.finrank_eq,finrank_self,show finrank ℂ V = 3 by simp [V,W,finrank_prod]] at h
    omega
  obtain ⟨i,j,p,hp⟩ := diagonal_two (A.compl₁₂ U.subtype U.subtype) hd
  let f : V ≃ₗ[ℂ] W × ℂ :=
    { toFun := fun v ↦ ((v.1,v.2.1),v.2.2)
      invFun := fun v ↦ (v.1.1,v.1.2,v.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g := (f.trans (p.prodCongr e)).trans (U.prodEquivOfIsCompl R hU.symm)
  refine ⟨i,j,g,?_⟩
  intro x y z
  have h (v : V) : A v r = 0 := by rw [hs,hz,LinearMap.zero_apply]
  have hg : g (x,y,z) = (p (x,y)).val + z • r := rfl
  rw [hg]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hz,h,smul_zero,
    LinearMap.zero_apply,add_zero]
  exact hp x y

private theorem swapXY : InvertibleMap (fun v : V ↦ (v.2.1,v.1,v.2.2)) := by
  apply gl
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h ⊢
    tauto

private theorem factor : InvertibleMap
    (fun v : V ↦ (v.1+v.2.1,Complex.I*(v.1-v.2.1),v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff,Complex.I_ne_zero,sub_eq_zero] at h
    obtain ⟨hs,he,hz⟩ := h
    subst y
    have hx : x = 0 := by linear_combination hs / 2
    simp [hx,hz,Prod.ext_iff]

theorem singular (A B : Form) (hs : ∀ u v, A u v = A v u) {r : V}
    (hr : r ≠ 0) (hz : A r = 0) : Done (fun v ↦ (A v v,B v v)) := by
  obtain ⟨i,j,g,hg⟩ := binary A hs hr hz
  let C := B.compl₁₂ g.toLinearMap g.toLinearMap
  suffices hd : Done (fun v : V ↦ (bit i*v.1^2+bit j*v.2.1^2,C v v)) by
    refine move (f := g) ⟨g,fun _ ↦ rfl⟩ gl_id hd ?_
    intro x y z
    rw [hg]
    rfl
  cases i <;> cases j
  · simpa [bit] using zero_done C
  · obtain ⟨p,hp⟩ := swapXY
    let D := C.compl₁₂ p.toLinearMap p.toLinearMap
    refine move (f := p) ⟨p,fun _ ↦ rfl⟩ gl_id (double_done D) ?_
    intro x y z
    apply Prod.ext
    · simp [bit,hp]
    · rfl
  · simpa [bit] using double_done C
  · obtain ⟨p,hp⟩ := factor
    let D := C.compl₁₂ p.toLinearMap p.toLinearMap
    obtain ⟨a,b,c,d,e,f,h⟩ := expand D
    refine move (f := p) ⟨p,fun _ ↦ rfl⟩
      (lower (by norm_num : (4 : ℂ) ≠ 0) one_ne_zero 0) (split_done a b c d e f) ?_
    intro x y z
    apply Prod.ext
    · simp [splitPair,bit,hp,mul_pow,Complex.I_sq]
      ring
    · change D (x,y,z) (x,y,z) = _
      simp [splitPair,h]

end HilbertModality.Conics
