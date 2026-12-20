import HilbertModality.ConicCoords

/-! A pencil containing a double line. -/
noncomputable section
namespace HilbertModality.Conics
open Module

private theorem shear {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (u v : ℂ) :
    InvertibleMap (fun p : V ↦ (p.1,a*p.2.1 + u*p.1,b*p.2.2 + v*p.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h
    obtain ⟨rfl,h⟩ := h
    simpa [Prod.ext_iff,ha,hb] using h

private theorem oneTerm (b : Bool) (d : ℂ) :
    ∃ (a u : ℂ) (j : Bool), a ≠ 0 ∧ bit b*a^2 = bit b ∧ 2*bit b*a*u+d*a = bit j := by
  cases b with
  | false =>
    by_cases h : d = 0
    · exact ⟨1,0,false,by simp [h,bit]⟩
    exact ⟨d⁻¹,0,true,by simp [bit,h]⟩
  | true =>
    refine ⟨1,-d/2,false,one_ne_zero,by simp,?_⟩
    simp [bit]
    ring

theorem double_done (B : Form) : Done (fun v : V ↦ (v.1^2,B v v)) := by
  let J := LinearMap.inr ℂ ℂ W
  obtain ⟨i,j,g,hg⟩ := diagonal_two (B.compl₁₂ J J) (by simp [W,finrank_prod])
  let G := (LinearEquiv.refl ℂ ℂ).prodCongr g
  let C := B.compl₁₂ G.toLinearMap G.toLinearMap
  obtain ⟨a,b,c,d,e,f,h⟩ := expand C
  have h₀ (y z : ℂ) : b*y^2 + c*z^2 + f*y*z = bit i*y^2 + bit j*z^2 := by
    have h' : C (0,y,z) (0,y,z) = bit i*y^2 + bit j*z^2 := hg y z
    rw [h] at h'
    simpa using h'
  obtain ⟨r,u,k,hr,hk,hk'⟩ := oneTerm i d
  obtain ⟨s,v,l,hs,hl,hl'⟩ := oneTerm j e
  have hd : Done (fun p : V ↦ (p.1^2,C p p)) := by
    refine move (shear hr hs u v)
      (lower one_ne_zero one_ne_zero (a+bit i*u^2+bit j*v^2+d*u+e*v))
      (finish (true,false,false,i,j,k,l,false)) ?_
    intro x y z
    simp only [model,h,Prod.mk.injEq,← hk',← hl']
    constructor
    · simp [bit]
    · have hf : bit false = 0 := rfl
      rw [hf,show bit true = 1 from rfl]
      linear_combination h₀ (r*y+u*x) (s*z+v*x) + y^2 * hk + z^2 * hl
  exact move (f := G) ⟨G,fun _ ↦ rfl⟩ gl_id hd (fun _ _ _ ↦ rfl)

end HilbertModality.Conics
