import HilbertModality.Pencil
import HilbertModality.PencilFiber
import HilbertModality.Line

/-!
# A positive-dimensional locus in row F

The diagonal pencil varies over the entire affine line. At the two
parameters with coincident directions the radical square still has rank two,
and the same finite-fibre argument applies.
-/

namespace HilbertModality
open Pencil

theorem pencil_family :
    LawFamily [1,4,2] (Set.univ : Set (Vec 1)) (fun x ↦ law (x 0)) := by
  refine ⟨affineLine.1, fun x _ ↦ law_mem _, ?_, ?_⟩
  · intro c
    obtain ⟨q,hq⟩ := law_poly c
    exact ⟨q, fun x _ ↦ hq x⟩
  · intro β _
    apply ((finite_orbit_fiber β).image (fun t : ℂ ↦ fun _ : Fin 1 ↦ t)).subset
    intro x hx
    refine ⟨x 0,hx.2,?_⟩
    funext i
    exact congrArg x (Subsingleton.elim 0 i)

theorem familyAtLeast_142 : FamilyAtLeast [1,4,2] 1 :=
  ⟨1,_,_,pencil_family,affineLine.2⟩

theorem modalityAtLeast_142 : ModalityAtLeast [1,4,2] 1 :=
  modalityAtLeast_one_of_family familyAtLeast_142

theorem infinitelyManyClasses_142 : ¬ FinitelyManyClasses [1,4,2] :=
  fun h ↦ (finitelyManyClasses_iff_not_one _).mp h modalityAtLeast_142

end HilbertModality
