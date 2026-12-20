import HilbertModality.AlgebraicSystem
import HilbertModality.OrbitPolynomial

/-!
# Constructibility of the Hilbert function locus

Commutativity and associativity are polynomial identities. The ranks are
measured on all iterated products, including the last zero layer.
-/

noncomputable section
namespace HilbertModality

@[simp] theorem lawOfCoordinates_lawCoordinates {d : ℕ} (β : Law d) :
    lawOfCoordinates (lawCoordinates β) = β :=
  lawCoordinates_injective (lawCoordinates_lawOfCoordinates _)

namespace LawSpace
variable {d : ℕ}

theorem poly_coordinates (i : LawIndex d) :
    PolyOn id (fun z : LawIndex d → ℂ ↦ lawCoordinates (lawOfCoordinates z) i) := by
  simp only [lawCoordinates_lawOfCoordinates]
  exact PolyOn.coord id i

theorem poly_mul (u v : Vec d) (i : Fin d) :
    PolyOn id (fun z ↦ lawOfCoordinates z u v i) :=
  PolyOn.law_apply (β := lawOfCoordinates) (u := fun _ ↦ u) (v := fun _ ↦ v)
    poly_coordinates (fun _ ↦ PolyOn.const id _) (fun _ ↦ PolyOn.const id _) i

theorem algebraic_comm (d : ℕ) :
    AlgebraicSet {z : LawIndex d → ℂ | ∀ u v, lawOfCoordinates z u v = lawOfCoordinates z v u} := by
  refine algebraic_forall fun u ↦ algebraic_forall fun v ↦ ?_
  exact algebraic_vec_eq (f := fun z ↦ lawOfCoordinates z u v)
    (g := fun z ↦ lawOfCoordinates z v u) (poly_mul u v) (poly_mul v u)

theorem algebraic_assoc (d : ℕ) :
    AlgebraicSet {z : LawIndex d → ℂ | ∀ u v w,
      lawOfCoordinates z (lawOfCoordinates z u v) w =
        lawOfCoordinates z u (lawOfCoordinates z v w)} := by
  refine algebraic_forall fun u ↦ algebraic_forall fun v ↦ algebraic_forall fun w ↦ ?_
  apply algebraic_vec_eq
  · exact PolyOn.law_apply (β := lawOfCoordinates) (u := fun z ↦ lawOfCoordinates z u v)
      (v := fun _ ↦ w) poly_coordinates (poly_mul u v) (fun _ ↦ PolyOn.const id _)
  · exact PolyOn.law_apply (β := lawOfCoordinates) (u := fun _ ↦ u)
      (v := fun z ↦ lawOfCoordinates z v w) poly_coordinates (fun _ ↦ PolyOn.const id _)
      (poly_mul v w)

theorem constructible_power_rank (d t n : ℕ) :
    ConstructibleSet {z : LawIndex d → ℂ |
      Module.finrank ℂ (powerFromOne (lawOfCoordinates z) t) = n} := by
  convert constructible_rank_eq (u := fun z ↦ product (lawOfCoordinates z) t)
    (poly_product (β := lawOfCoordinates) poly_coordinates t) n using 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [power_eq_span]

theorem constructible_all_ranks (H : HF) :
    ConstructibleSet {z : LawIndex (radicalDim H) → ℂ | ∀ t ≤ lastDegree H,
      Module.finrank ℂ (powerFromOne (lawOfCoordinates z) t) = (H.drop (t+1)).sum} := by
  let A (t : Fin (lastDegree H+1)) := {z : LawIndex (radicalDim H) → ℂ |
    Module.finrank ℂ (powerFromOne (lawOfCoordinates z) t.val) = (H.drop (t.val+1)).sum}
  convert constructible_iInter (b := A) (fun t ↦ constructible_power_rank _ t.val _) using 1
  ext z
  rw [Set.mem_iInter]
  exact ⟨fun h t ↦ h t.val (Nat.le_of_lt_succ t.isLt),
    fun h t ht ↦ h ⟨t,Nat.lt_succ_of_le ht⟩⟩

end LawSpace

open LawSpace in
theorem constructible_X (H : HF) : ConstructibleSet (lawCoordinates '' X H) := by
  by_cases hw : wellFormed H = true
  · have hn := constructible_power_rank (radicalDim H) (lastDegree H) 0
    simp_rw [Submodule.finrank_eq_zero] at hn
    convert (algebraic_comm (radicalDim H)).constructible.inter
      ((algebraic_assoc (radicalDim H)).constructible.inter
        (hn.inter (constructible_all_ranks H))) using 1
    ext z
    constructor
    · rintro ⟨β,hβ,rfl⟩
      have hh := hβ.2
      rw [← lawOfCoordinates_lawCoordinates β] at hh
      exact hh
    · intro hz
      exact ⟨lawOfCoordinates z, ⟨hw,hz⟩, lawCoordinates_lawOfCoordinates z⟩
  · have he : X H = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hw h.1
    rw [he, Set.image_empty]
    exact constructible_empty

end HilbertModality
