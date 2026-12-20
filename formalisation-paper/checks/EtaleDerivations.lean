import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field

/-!
Independent test of a proposed interface using only Mathlib 4.21.0.
The Kähler base-change equivalence is already in Mathlib. The point of the
corollary is to expose extension and uniqueness directly for derivations.
-/

namespace ModalityPaper
open KaehlerDifferential
universe u v

section
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {M : Type v} [AddCommGroup M] [Module R M] [Module S M] [Module T M]
  [IsScalarTower R S M] [IsScalarTower R T M] [IsScalarTower S T M]

/-- Extend a derivation uniquely through a formally étale map, with values
in a module over the target. -/
theorem existsUnique_extension_of_formallyEtale [Algebra.FormallyEtale S T]
    (d : Derivation R S M) :
    ∃! e : Derivation R T M, ∀ s, e (algebraMap S T s) = d s := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale R S T
  let f := h.lift d.liftKaehlerDifferential
  refine ⟨f.compDer (D R T), ?_, ?_⟩
  · intro s
    change f (D R T (algebraMap S T s)) = d s
    rw [← KaehlerDifferential.map_D R R S T]
    exact (h.lift_eq _ _).trans (d.liftKaehlerDifferential_comp_D _)
  · intro e he
    suffices eq : e.liftKaehlerDifferential = f by
      rw [← eq, Derivation.liftKaehlerDifferential_comp]
    apply h.algHom_ext'
    rw [show f = h.lift d.liftKaehlerDifferential from rfl, h.lift_comp]
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro s
    change e.liftKaehlerDifferential
      (KaehlerDifferential.map R R S T (D R S s)) = d.liftKaehlerDifferential (D R S s)
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, he]

end

/-- No finite-degree assumption. Here IsSeparable is the algebraic notion. -/
theorem existsUnique_extension_of_isSeparable {R K L : Type u}
    [CommRing R] [Field K] [Field L] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [Algebra.IsSeparable K L]
    (d : Derivation R K L) :
    ∃! e : Derivation R L L, ∀ s, e (algebraMap K L s) = d s := by
  letI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  exact existsUnique_extension_of_formallyEtale d

#print axioms existsUnique_extension_of_formallyEtale
#print axioms existsUnique_extension_of_isSeparable

end ModalityPaper
