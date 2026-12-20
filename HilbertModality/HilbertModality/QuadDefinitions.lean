import HilbertModality.Laws
import Mathlib.Data.Sym.Sym2

/-! Coordinates for surjective symmetric bilinear maps. -/

noncomputable section
namespace HilbertModality.Quad

abbrev Index (n q : ℕ) := Sym2 (Fin n) × Fin q

def dir {n q : ℕ} (c : Index n q → ℂ) (a : Sym2 (Fin n)) : Vec q :=
  fun k ↦ c (a,k)

def good (n q : ℕ) : Set (Index n q → ℂ) :=
  {c | Submodule.span ℂ (Set.range (dir c)) = ⊤}

end HilbertModality.Quad
