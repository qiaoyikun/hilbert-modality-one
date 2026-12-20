import HilbertModality.QuartetPivot

/-! Completion of the square with two transverse generators. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation (name := phiQSquare) "φ" => algebraMap ℂ A.carrier

variable {W : A.carrier}

theorem Gen.squareMoves (h : Gen A x y z W) (hx : x*z = 0) (hw : x*W = 0) :
    Ternary.SquareMoves A x (fun v ↦ Gen A x v z W) where
  left := h.left
  mid hv := hv.mid
  add hv t := (hv.swap.add t).swap
  scale hv hd := (hv.swap.scale hd).swap
  write hv hp := by
    obtain ⟨a,b,c,d,rfl⟩ := hv.write _ hp
    exact ⟨a,b,by linear_combination c*hx+d*hw⟩

theorem squareStep (h : Gen A x y z W) (hx : x*z = 0) (hw0 : x*W = 0) (j : ℕ)
    {p : A.carrier} (hp : p ∈ maximal A) (he : x^(j+1)*p = y^2) :
    ∃ t u, x^(j+2)*u = (y-t*x^(j+1))^2 :=
  (h.squareMoves hx hw0).step h j hp he

theorem highSquare (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z W) (hx : x*z = 0) (hw0 : x*W = 0)
    (hd : 3 ≤ e) (dir : Binary.Direction A x) (hy : y^2 ∈ maximal A^3) :
    ∃ (Y : A.carrier) (p : ℕ) (a : ℂ), Gen A x Y z W ∧ 3 ≤ p ∧ p ≤ e+1 ∧ Y^2 = x^p ∧
      a ≠ 0 ∧ Y - φ a*y ∈ maximal A^2 :=
  (h.squareMoves hx hw0).high hn h hd dir hy

theorem squareCases (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z W) (hx : x*z = 0) (hw0 : x*W = 0)
    (dir : Binary.Direction A x) : ∃ y, Gen A x y z W ∧ (y^2 = x^2 ∨ y^2 ∈ maximal A^3) :=
  (h.squareMoves hx hw0).first hn h dir

end HilbertModality.Quartet
