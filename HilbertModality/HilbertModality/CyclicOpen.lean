import HilbertModality.CyclicGeneration
import HilbertModality.GapPencil

/-! An open parameter domain for polynomial laws. -/
noncomputable section
namespace HilbertModality.Tower
open Infinitesimal
variable {H : HF} {ι : Type} {ℓ w : ι → ℕ}

theorem Shape.generic [Fintype ι] (hs : Shape H ℓ w) (hw : wellFormed H = true)
    (p : ι) (f : ∀ {d}, Frame ℓ d → Vec 2 → ι → ι → Vec d)
    (hv : ∀ {d} (B : Frame ℓ d) x, Valid B (f B x) p w)
    (hp : ∀ {d} (B : Frame ℓ d) i j, PolyVec (fun z ↦ f B z i j))
    (ht : ∀ {d} (B : Frame ℓ d) x, x 0 ≠ 0 → x 0 ≠ 1 → ∀ (D : ℂ →+ ℂ), Leibniz D →
      Velocity (law B (f B x)) D → ∀ i, D (x i) = 0) : ModalityAtLeast H 2 := by
  obtain ⟨F⟩ := hs.frame
  exact fromLaw (f := fun x ↦ law F (f F x)) Rows.Gap.Pencil.dim.1
    (fun x _ ↦ (hv F x).mem hw hs) (polynomial F (hp F)) Rows.Gap.Pencil.dim.2
    (fun x hx ↦ ht F x hx.1 hx.2)

end HilbertModality.Tower
