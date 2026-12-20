import HilbertModality.ConicMoves

/-! Coordinates and diagonalization on the plane and the three-space. -/
noncomputable section
namespace HilbertModality.Conics
open Module

def coords : Vec 3 ≃ₗ[ℂ] V :=
  let p : Vec 3 →ₗ[ℂ] V :=
    (LinearMap.proj 0).prod ((LinearMap.proj 1).prod (LinearMap.proj 2))
  have hi : Function.Injective p := by
    intro x y h
    change (x 0,x 1,x 2) = (y 0,y 1,y 2) at h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  LinearEquiv.ofBijective p ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [V,W,Vec,finrank_prod])).mp hi⟩

theorem diagonal_two {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (B : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (hd : finrank ℂ U = 2) :
    ∃ (i j : Bool) (g : W ≃ₗ[ℂ] U), ∀ x y, B (g (x,y)) (g (x,y)) =
      bit i*x^2 + bit j*y^2 := by
  obtain ⟨w,e,he⟩ := OneOutput.diagonalize (LinearMap.BilinMap.toQuadraticMap B) hd
  let a := LinearEquiv.finTwoArrow ℂ ℂ
  refine ⟨w 0,w 1,a.symm.trans e,fun x y ↦ ?_⟩
  have h : (a.symm (x,y) 0,a.symm (x,y) 1) = (x,y) := a.apply_symm_apply _
  simp only [Prod.mk.injEq] at h
  have ht := he (a.symm (x,y))
  simp only [OneOutput.form,QuadraticMap.weightedSumSquares_apply,Fin.sum_univ_two,
    smul_eq_mul,h.1,h.2] at ht
  exact ht.trans (by simp [bit,pow_two,mul_assoc])

theorem zero_done (B : Form) : Done (fun v ↦ (0,B v v)) := by
  obtain ⟨w,e,he⟩ := OneOutput.diagonalize (LinearMap.BilinMap.toQuadraticMap B)
    (show finrank ℂ V = 3 by simp [V,W,finrank_prod])
  refine ⟨(false,false,w 0,w 1,w 2,false,false,false),coords.symm.trans e,
    LinearEquiv.refl _ _,?_⟩
  rintro ⟨x,y,z⟩
  let v := coords.symm (x,y,z)
  have h : (v 0,v 1,v 2) = (x,y,z) := coords.apply_symm_apply _
  simp only [Prod.mk.injEq] at h
  have ht := he v
  simp only [OneOutput.form,QuadraticMap.weightedSumSquares_apply,Fin.sum_univ_three,
    smul_eq_mul,h.1,h.2.1,h.2.2] at ht
  change (0,B (e v) (e v)) = model (false,false,w 0,w 1,w 2,false,false,false) (x,y,z)
  rw [show B (e v) (e v) = _ from ht]
  simp [model,bit,pow_two,mul_assoc]

theorem expand (B : Form) : ∃ a b c d e f : ℂ, ∀ x y z : ℂ,
    B (x,y,z) (x,y,z) = a*x^2 + b*y^2 + c*z^2 + d*x*y + e*x*z + f*y*z := by
  let X : V := (1,0,0)
  let Y : V := (0,1,0)
  let Z : V := (0,0,1)
  refine ⟨B X X,B Y Y,B Z Z,B X Y+B Y X,B X Z+B Z X,B Y Z+B Z Y,?_⟩
  intro x y z
  rw [show (x,y,z) = x • X + y • Y + z • Z by simp [X,Y,Z,Prod.ext_iff]]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end HilbertModality.Conics
