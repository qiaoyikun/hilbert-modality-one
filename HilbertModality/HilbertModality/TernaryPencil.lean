import HilbertModality.SingularConic

/-! Every pencil of ternary quadrics over the complex numbers has one of
finitely many models under simultaneous input and output equivalence. -/
noncomputable section
namespace HilbertModality.Conics
open Module

private theorem exchange (c : ℂ) : InvertibleMap (fun w : W ↦ (w.2,w.1+c*w.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; ring
  · intros; simp [Prod.ext_iff,smul_eq_mul]; ring
  · rintro ⟨x,y⟩ h
    simp [Prod.ext_iff] at h
    obtain ⟨rfl,h⟩ := h
    simp at h
    simp [h,Prod.ext_iff]

theorem pencil (A B : Form) (ha : ∀ u v, A u v = A v u) (hb : ∀ u v, B u v = B v u) :
    Done (fun v ↦ (A v v,B v v)) := by
  by_cases hi : Function.Injective A
  · have hd : finrank ℂ V = finrank ℂ (V →ₗ[ℂ] ℂ) := by
      change finrank ℂ V = finrank ℂ (Dual ℂ V)
      simp
    let e := LinearEquiv.ofBijective A
      ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
    let T := e.symm.toLinearMap.comp B
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨r,hr⟩ := hc.exists_hasEigenvector
    have h : B r = c • A r := by
      have h' : e.symm (B r) = c • r := hr.apply_eq_smul
      rw [e.symm_apply_eq,map_smul] at h'
      exact h'
    have hz : (B - c • A) r = 0 := by rw [LinearMap.sub_apply,LinearMap.smul_apply,h,sub_self]
    have hs (x y) : (B - c • A) x y = (B - c • A) y x := by
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,ha x y,hb x y]
    refine move gl_id (exchange c) (singular _ A hs hr.2 hz) ?_
    intro x y z
    simp [smul_eq_mul]
  · have h : ¬ ∀ x, A x = 0 → x = 0 :=
      fun h ↦ hi (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
    push_neg at h
    obtain ⟨r,hz,hr⟩ := h
    exact singular A B ha hr hz

theorem quadrics (A B : QuadraticForm ℂ V) : Done (fun v ↦ (A v,B v)) := by
  simpa only [QuadraticMap.associated_eq_self_apply] using
    pencil (QuadraticMap.associatedHom ℂ A) (QuadraticMap.associatedHom ℂ B)
      (QuadraticMap.associated_isSymm ℂ A) (QuadraticMap.associated_isSymm ℂ B)

end HilbertModality.Conics
