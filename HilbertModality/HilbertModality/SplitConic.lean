import HilbertModality.ConicMoves

/-! A pencil containing the reduced union of two lines. -/
noncomputable section
namespace HilbertModality.Conics

def splitPair (a b c d e f : ℂ) : Pair
  | (x,y,z) => (x*y,a*x^2 + b*y^2 + c*z^2 + d*x*y + e*x*z + f*y*z)

private theorem diagonal (a b c : ℂ) : Done (splitPair a b c 0 0 0) := by
  obtain ⟨u,i,hu,hi⟩ := scaled a
  obtain ⟨v,j,hv,hj⟩ := scaled b
  obtain ⟨w,k,hw,hk⟩ := scaled c
  refine move (triangular hu hv hw 0 0) (lower (mul_ne_zero hu hv) one_ne_zero 0)
    (finish (false,true,i,j,k,false,false,false)) ?_
  intro x y z
  simp only [splitPair,model,← hi,← hj,← hk,Prod.mk.injEq]
  simp only [bit,Bool.false_eq_true,if_false,if_true]
  constructor <;> ring

private theorem normalizeLine (a e : ℂ) :
    ∃ (u w : ℂ) (s t : Bool), u ≠ 0 ∧ a*u^2 + e*u*w = bit s ∧ e*u = bit t := by
  by_cases he : e = 0
  · obtain ⟨u,i,hu,hi⟩ := scaled a
    exact ⟨u,0,i,false,hu,by simpa using hi,by simp [he,bit]⟩
  refine ⟨e⁻¹,-(a*(e⁻¹)^2),false,true,inv_ne_zero he,?_,mul_inv_cancel₀ he⟩
  rw [mul_inv_cancel₀ he]
  simp [bit]

theorem split_done (a b c d e f : ℂ) : Done (splitPair a b c d e f) := by
  by_cases hc : c = 0
  · subst c
    obtain ⟨u,w,i,k,hu,hi,hk⟩ := normalizeLine a e
    obtain ⟨v,t,j,l,hv,hj,hl⟩ := normalizeLine b f
    refine move (triangular hu hv one_ne_zero w t)
      (lower (mul_ne_zero hu hv) one_ne_zero (d*u*v+e*u*t+f*v*w))
      (finish (false,true,i,j,false,false,k,l)) ?_
    intro x y z
    simp only [splitPair,model,← hi,← hj,← hk,← hl,Prod.mk.injEq]
    simp only [bit,Bool.false_eq_true,if_false,if_true]
    constructor <;> ring
  · refine move (triangular one_ne_zero one_ne_zero one_ne_zero (-e/(2*c)) (-f/(2*c)))
      (lower one_ne_zero one_ne_zero (d-e*f/(2*c)))
      (diagonal (a-e^2/(4*c)) (b-f^2/(4*c)) c) ?_
    intro x y z
    simp only [splitPair,Prod.mk.injEq]
    constructor
    · ring
    · field_simp
      ring

end HilbertModality.Conics
