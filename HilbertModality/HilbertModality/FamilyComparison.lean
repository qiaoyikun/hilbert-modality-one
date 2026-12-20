import HilbertModality.LawLocus
import HilbertModality.OrbitRelation
import HilbertModality.FamilyModel
import HilbertModality.Transversal
import HilbertModality.Conclusions

/-!
# Modality and algebraic families

The correspondence between parameters and laws has the orbit as its
forward fiber. In the reverse direction the fiber consists of *all*
parameters giving an isomorphic law. Constant orbit dimension gives the
parameter bound. Conversely a finite-fiber slice of the orbit relation
gives an irreducible affine family.
-/

noncomputable section
namespace HilbertModality
open Fibers

namespace FamilyComparison
variable {d : ℕ} {H : HF}

def orbit (d : ℕ) : Fibers.Relation (LawIndex d) (LawIndex d) :=
  fun x ↦ lawCoordinates '' lawOrbit (lawOfCoordinates x)

theorem orbit_def (d : ℕ) : ConstructibleSet (graph (orbit d)) := by
  convert constructible_lawOrbit_relation d using 1
  ext z
  constructor
  · rintro ⟨γ,hγ,he⟩
    exact ⟨_,γ,lawCoordinates_lawOfCoordinates _,he,hγ⟩
  · rintro ⟨β,γ,hβ,hγ,h⟩
    refine ⟨γ,?_,hγ⟩
    rw [← hβ,lawOfCoordinates_lawCoordinates]
    exact h

@[simp] theorem orbit_coord (β : Law d) :
    orbit d (lawCoordinates β) = lawCoordinates '' lawOrbit β := by
  rw [orbit, lawOfCoordinates_lawCoordinates]

theorem orbit_eq (x y : LawIndex d → ℂ) (h : y ∈ orbit d x) : orbit d y = orbit d x := by
  obtain ⟨γ,hγ,rfl⟩ := h
  rw [orbit_coord, lawOrbit_eq hγ]
  rfl

theorem orbit_symm (x y : LawIndex d → ℂ) (h : y ∈ orbit d x) : x ∈ orbit d y := by
  rw [orbit_eq x y h]
  exact ⟨_,lawOrbit_refl _,lawCoordinates_lawOfCoordinates x⟩

theorem stratum_def (H : HF) (j : ℕ) :
    ConstructibleSet (lawCoordinates '' Xstratum H j) := by
  have e : lawCoordinates '' Xstratum H j = lawCoordinates '' X H ∩
      {x | affineDim (orbit (radicalDim H) x) = natDim j} := by
    ext x
    constructor
    · rintro ⟨β,⟨hx,hj⟩,rfl⟩
      exact ⟨⟨β,hx,rfl⟩,by rw [Set.mem_setOf_eq,orbit_coord]; exact hj⟩
    · rintro ⟨⟨β,hx,rfl⟩,hj⟩
      rw [Set.mem_setOf_eq,orbit_coord] at hj
      exact ⟨β,⟨hx,hj⟩,rfl⟩
  rw [e]
  exact (constructible_X H).inter ((decomposition _ (orbit_def _)).stratum _)

theorem stratum_invariant (H : HF) (j : ℕ) :
    ∀ x ∈ lawCoordinates '' Xstratum H j, orbit (radicalDim H) x ⊆
      lawCoordinates '' Xstratum H j := by
  rintro _ ⟨β,hβ,rfl⟩
  rw [orbit_coord]
  exact Set.image_mono (lawOrbit_subset_stratum hβ)

theorem stratum_dim (H : HF) (j : ℕ) :
    ∀ x ∈ lawCoordinates '' Xstratum H j, affineDim (orbit (radicalDim H) x) = natDim j := by
  rintro _ ⟨β,hβ,rfl⟩
  rw [orbit_coord]
  exact hβ.2

theorem family_of_modality {r : ℕ} (h : ModalityAtLeast H r) : FamilyAtLeast H r := by
  obtain ⟨j,_,hj⟩ := h
  obtain ⟨T,hs,ht,hd,hf⟩ := transversal (orbit_def _) (stratum_def H j) orbit_eq orbit_symm
    (stratum_invariant H j) (stratum_dim H j) hj
  refine familyAtLeast_of_constructible ht (hs.trans (Set.image_mono fun _ h ↦ h.1)) hd ?_
  intro β _
  simpa only [orbit_coord] using hf (lawCoordinates β)

theorem pullback_def {ι : Type} [Fintype ι] (p : LawIndex d → MvPolynomial ι ℂ) :
    ConstructibleSet (graph (fun x : ι → ℂ ↦ orbit d (fun i ↦ MvPolynomial.eval x (p i)))) := by
  let f := fun z : ι ⊕ LawIndex d → ℂ ↦
    Sum.elim (fun i ↦ MvPolynomial.eval (z ∘ Sum.inl) (p i)) (z ∘ Sum.inr)
  apply (orbit_def d).preimage (f := f)
  rintro (i | i)
  · exact PolyOn.eval (y := fun z ↦ z ∘ Sum.inl) (fun j ↦ PolyOn.coord id _) (p i)
  · exact PolyOn.coord id _

theorem modality_of_parameters {ι : Type} [Fintype ι] {r k : ℕ}
    {P : Set (ι → ℂ)} {f : (ι → ℂ) → Law (radicalDim H)}
    (hp : ConstructibleSet P) (hf : ∀ x ∈ P, f x ∈ X H)
    (he : ∀ i : LawIndex (radicalDim H), ∃ p : MvPolynomial ι ℂ,
      ∀ x ∈ P, lawCoordinates (f x) i = MvPolynomial.eval x p)
    (hfin : ∀ β ∈ X H, affineDim {x | x ∈ P ∧ f x ∈ lawOrbit β} ≤ natDim k)
    (hr : natDim (r+k) ≤ affineDim P) : ModalityAtLeast H r := by
  classical
  choose p hp' using he
  let d := radicalDim H
  let R := fun x : ι → ℂ ↦ orbit d (fun i ↦ MvPolynomial.eval x (p i))
  have hR : ConstructibleSet (graph R) := pullback_def p
  have heq (x) (hx : x ∈ P) : R x = lawCoordinates '' lawOrbit (f x) := by
    have h : lawCoordinates (f x) = fun i ↦ MvPolynomial.eval x (p i) :=
      funext fun i ↦ hp' i x hx
    unfold R
    rw [← h, orbit_coord]
  obtain ⟨N,hN⟩ := exists_law_bound d
  let Q := fun j : Fin (N+1) ↦ P ∩ {x | affineDim (R x) = natDim j.val}
  have cov (x) (hx : x ∈ P) : ∃ j, x ∈ Q j := by
    obtain ⟨j,hj⟩ := lawDim_eq_nat (show (lawOrbit (f x)).Nonempty from ⟨_, lawOrbit_refl _⟩)
    have hle := natDim_le_natDim.mp (hj.ge.trans (hN _))
    refine ⟨⟨j,Nat.lt_succ_of_le hle⟩,hx,?_⟩
    rw [Set.mem_setOf_eq, heq x hx]
    exact hj
  obtain ⟨j,hj⟩ := max_cover (nonempty_of_dim hr) Q cov
  have hs : ConstructibleSet (Q j) :=
    hp.inter ((decomposition _ hR).stratum _)
  have hb (x) (hx : x ∈ Q j) : f x ∈ Xstratum H j.val := by
    refine ⟨hf x hx.1,?_⟩
    change affineDim (lawCoordinates '' lawOrbit (f x)) = _
    rw [← heq x hx.1]
    exact hx.2
  obtain ⟨x,hx⟩ := nonempty_of_dim (hr.trans hj)
  refine ⟨j.val,⟨f x,hb x hx⟩,?_⟩
  apply parameter_bound hR hs (hr.trans hj) _ (fun _ hx ↦ hx.2)
  · rintro _ ⟨β,hβ,rfl⟩
    refine (affineDim_mono ?_).trans (hfin β hβ.1)
    rintro y ⟨hy,hm⟩
    rw [heq y hy.1] at hm
    obtain ⟨γ,hγ,heγ⟩ := hm
    obtain rfl := lawCoordinates_injective heγ
    exact ⟨hy.1,lawOrbit_symm hγ⟩
  · intro y hy
    rw [heq y hy.1]
    exact Set.image_mono (lawOrbit_subset_stratum (hb y hy))

theorem modality_of_family {r : ℕ} (h : FamilyAtLeast H r) : ModalityAtLeast H r := by
  obtain ⟨m,P,f,⟨hp,hf,he,hfin⟩,hr⟩ := h
  exact modality_of_parameters (k := 0) hp.2.1.constructible hf he
    (fun β hβ ↦ affineDim_le_zero_of_finite (hfin β hβ)) hr

end FamilyComparison

theorem familyThresholds (H : HF) (r : ℕ) : ModalityAtLeast H r ↔ FamilyAtLeast H r :=
  ⟨FamilyComparison.family_of_modality, FamilyComparison.modality_of_family⟩

theorem presentationStatement : PresentationStatement :=
  presentation_of_transport (fun H _ _ ↦ transportShift H)
    (fun H _ _ r ↦ familyThresholds H (r+1))

theorem fiveStatements_iff_classification : FiveStatements ↔ ClassificationStatement :=
  ⟨fun h ↦ h.2.2.2.1, fun h ↦ ⟨admissibilityStatement, finitenessCriterion,
    presentationStatement,h,h.exactTwoStatement⟩⟩

theorem fiveStatements_iff_remainder : FiveStatements ↔ ClassificationRemainder :=
  fiveStatements_iff_classification.trans classification_reduction

end HilbertModality
