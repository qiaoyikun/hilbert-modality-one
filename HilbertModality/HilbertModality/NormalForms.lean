import HilbertModality.FamilyComparison

/-!
# Modality bounds from normal forms

Given an affine family with finite isomorphism fibers, pair each parameter
with every representative of its orbit in the proposed cover. Projection
onto the family is surjective and projection onto the cover has finite
fibers. The cover itself may be an arbitrary subset of the law locus.
-/

noncomputable section
namespace HilbertModality
open Fibers

variable {H : HF} {r : ℕ}

/-- A set of dimension at most r meeting every orbit bounds the modality by r. -/
theorem modalityAtMost_of_cover {T : Set (LawIndex (radicalDim H) → ℂ)}
    (ht : T ⊆ lawCoordinates '' X H) (hd : affineDim T ≤ natDim r)
    (hc : ∀ β ∈ X H, ∃ γ ∈ lawOrbit β, lawCoordinates γ ∈ T) :
    ModalityAtMost H r := by
  classical
  intro h
  obtain ⟨m,P,f,⟨hp,hf,he,hfin⟩,hr⟩ := (familyThresholds H (r+1)).mp h
  choose p heval using he
  let R : Fibers.Relation (Fin m) (LawIndex (radicalDim H)) :=
    fun x ↦ lawCoordinates '' lawOrbit (lawOfCoordinates (fun i ↦ MvPolynomial.eval x (p i)))
  have hR : ConstructibleSet (graph R) := FamilyComparison.pullback_def p
  have hRx (x : Vec m) (hx : x ∈ P) : R x = lawCoordinates '' lawOrbit (f x) := by
    have e : lawCoordinates (f x) = fun i ↦ MvPolynomial.eval x (p i) :=
      funext fun i ↦ heval i x hx
    unfold R
    rw [← e, lawOfCoordinates_lawCoordinates]
  have hrev : Decomposition (reverse R P) := decomposition _ (reverse_def hR hp.2.1.constructible)
  have hu : affineDim (overSet (reverse R P) T) ≤ affineDim T + natDim 0 := by
    apply hrev.upper
    intro y hy
    obtain ⟨β,hβ,rfl⟩ := ht hy
    apply affineDim_le_zero_of_finite
    apply (hfin β hβ).subset
    rintro x ⟨hx, hx'⟩
    rw [hRx x hx] at hx'
    obtain ⟨γ,hγ,e⟩ := hx'
    obtain rfl := lawCoordinates_injective e
    exact ⟨hx,lawOrbit_symm hγ⟩
  let project := fun z : LawIndex (radicalDim H) ⊕ Fin m → ℂ ↦ z ∘ Sum.inr
  have hsub : P ⊆ project '' overSet (reverse R P) T := by
    intro x hx
    obtain ⟨γ,hγ,ht'⟩ := hc _ (hf x hx)
    have hm : lawCoordinates γ ∈ R x := by
      rw [hRx x hx]
      exact ⟨γ,hγ,rfl⟩
    exact ⟨Sum.elim (lawCoordinates γ) x, ⟨ht',hx,hm⟩, rfl⟩
  have hproject (i : Fin m) : PolyOn id (fun z ↦ project z i) :=
    PolyOn.coord id (Sum.inr i : LawIndex (radicalDim H) ⊕ Fin m)
  have hle := (hr.trans (affineDim_mono hsub)).trans
    ((affineDim_polynomial_image _ (f := project) hproject).trans
      (hu.trans (add_le_add hd le_rfl)))
  rw [← natDim_add, Nat.add_zero, natDim_le_natDim] at hle
  exact Nat.not_succ_le_self _ hle

/-- A finite list of polynomial normal forms needs at most as many parameters
as the dimension of its common parameter space. Domains can be restricted
arbitrarily, and distinct parameters may give isomorphic laws. -/
theorem modalityAtMost_of_polynomial_cover {α : Type} [Finite α]
    (U : α → Set (Vec r)) (f : α → Vec r → Law (radicalDim H))
    (hf : ∀ i, ∀ x ∈ U i, f i x ∈ X H)
    (he : ∀ i j, ∃ p : Poly r, ∀ x ∈ U i, lawCoordinates (f i x) j = MvPolynomial.eval x p)
    (hc : ∀ β ∈ X H, ∃ i, ∃ x ∈ U i, f i x ∈ lawOrbit β) : ModalityAtMost H r := by
  classical
  choose p hp using he
  let g := fun (i : α) (x : Vec r) (j : LawIndex (radicalDim H)) ↦ MvPolynomial.eval x (p i j)
  have hg (i : α) (x : Vec r) (hx : x ∈ U i) : lawCoordinates (f i x) = g i x :=
    funext fun j ↦ hp i j x hx
  refine modalityAtMost_of_cover (T := ⋃ i, g i '' U i) ?_ ?_ ?_
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨f i x, hf i x hx, hg i x hx⟩
  · apply affineDim_iUnion_le
    intro i
    have hpoly (j) : PolyOn id (fun x ↦ g i x j) := ⟨p i j, fun _ ↦ rfl⟩
    exact (affineDim_polynomial_image (U i) (f := g i) hpoly).trans
      ((ringKrullDim_quotient_le _).trans (krull_polynomial r).le)
  · intro β hβ
    obtain ⟨i,x,hx,hγ⟩ := hc β hβ
    exact ⟨f i x,hγ,Set.mem_iUnion.mpr ⟨i,x,hx,(hg i x hx).symm⟩⟩

end HilbertModality
