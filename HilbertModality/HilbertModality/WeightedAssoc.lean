import HilbertModality.WeightedLaw

noncomputable section
namespace HilbertModality.Binary.Wt
variable {e b d r : ℕ} (B : Frame e b d) (c : ℂ) (h : Fits e b r)
include h

theorem assoc (u v w : Vec d) :
    law B r c (law B r c u v) w = law B r c u (law B r c v w) := by
  let m := law B r c
  have h₁ (i j : Words e b) : m (m (B i) (B j)) = (m (B i)).comp (m (B j)) := by
    apply B.ext
    intro k
    change law B r c (law B r c (B i) (B j)) (B k) =
      law B r c (B i) (law B r c (B j) (B k))
    have := h.lo
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [← P_fin,← M_fin,pp,pm B c h,mp B c h,mm B c h,map_add,map_smul,
        LinearMap.add_apply,LinearMap.smul_apply] <;>
      repeat' first | omega | apply congrArg (P B) | apply congrArg (M B) |
        apply congrArg (c • ·) | apply congrArg₂ ((· + ·) : Vec d → Vec d → Vec d)
  have h₂ (i : Words e b) :
      (LinearMap.flip m w).comp (m (B i)) = (m (B i)).comp (LinearMap.flip m w) :=
    B.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : (LinearMap.flip m w).comp (LinearMap.flip m v) = LinearMap.flip m (m v w) :=
    B.ext fun i ↦ DFunLike.congr_fun (h₂ i) v
  exact DFunLike.congr_fun h₃ u

end HilbertModality.Binary.Wt
