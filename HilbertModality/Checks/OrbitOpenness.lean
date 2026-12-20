import HilbertModality

/-!
A separate check of the openness clause in Proposition 2.7.
In affine coordinates an orbit is open in its Zariski closure exactly
when the difference between that closure and the orbit is algebraic.
No finiteness assumption is needed.
-/

noncomputable section
namespace HilbertModality.Verification

open MvPolynomial

variable {ι : Type} {d : ℕ}

private theorem finite_union {α : Type} (C : α → Set (ι → ℂ))
    (hC : ∀ i, AlgebraicSet (C i)) {s : Set α} (hs : s.Finite) :
    AlgebraicSet (⋃ i ∈ s, C i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (algebraic_empty (ι := ι))
  | @insert i s hi hs ih =>
    rw [Set.biUnion_insert]
    exact (hC i).union ih

-- Choose a point omitting as many of the closed pieces C i as possible
-- under inclusion. Away from those pieces, membership in any C i
-- containing the point persists on S, and hence on its closure.
private theorem relative_open_piece {S : Set (ι → ℂ)}
    (hc : ConstructibleSet S) (hn : S.Nonempty) :
    ∃ x ∈ S, ∃ p ∈ vanishingIdeal (zeroLocus (vanishingIdeal S) \ S), eval x p ≠ 0 := by
  classical
  obtain ⟨n,C,D,hCD,h⟩ := hc
  let F := fun x ↦ {i | x ∉ C i}
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := Set.Finite.exists_maximalFor id _
    (Set.toFinite (F '' S)) (hn.image F)
  obtain ⟨i,hi,hd⟩ := (h x).mp hx
  let Z := D i ∪ ⋃ j ∈ F x, C j
  have hZ : AlgebraicSet Z := (hCD i).2.union
    (finite_union C (fun j ↦ (hCD j).1) (Set.toFinite (F x)))
  have hxZ : x ∉ Z := by
    rintro (ha | hb)
    · exact hd ha
    · obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hb
      exact hj hxj
  have hs : S ⊆ C i ∪ Z := by
    intro y hy
    by_cases hz : y ∈ Z
    · exact Or.inr hz
    left
    have he : F x ⊆ F y :=
      fun j hj hcj ↦ hz (Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,hcj⟩))
    by_contra ha
    exact (hm (show F y ∈ F '' S from ⟨_,hy,rfl⟩) he (show i ∈ F y from ha)) hi
  have hsub : zeroLocus (vanishingIdeal S) \ S ⊆ Z := by
    rintro y ⟨hy,hny⟩
    have hclosed := (hCD i).1.union hZ
    have hu : y ∈ C i ∪ Z :=
      hclosed.ge (zeroLocus_anti_mono (vanishingIdeal_anti_mono hs) hy)
    by_contra hz
    exact hny ((h y).mpr ⟨i,hu.resolve_right hz,fun hd' ↦ hz (Or.inl hd')⟩)
  rw [show Z = _ from hZ, mem_zeroLocus_iff] at hxZ
  push_neg at hxZ
  obtain ⟨p,hp,hnp⟩ := hxZ
  exact ⟨x,hx,p,vanishingIdeal_anti_mono hsub hp,hnp⟩

private def move (g : Vec d ≃ₗ[ℂ] Vec d) (β : Law d) : Law d :=
  (β.compr₂ g.toLinearMap).compl₁₂ g.symm.toLinearMap g.symm.toLinearMap

private theorem move_mem (g : Vec d ≃ₗ[ℂ] Vec d) (β : Law d) :
    move g β ∈ lawOrbit β := by
  refine ⟨g,fun u v ↦ ?_⟩
  change g (β u v) = g (β (g.symm (g u)) (g.symm (g v)))
  simp

private def act (g : Vec d ≃ₗ[ℂ] Vec d) (z : LawIndex d → ℂ) :=
  lawCoordinates (move g (lawOfCoordinates z))

private theorem poly_act (g : Vec d ≃ₗ[ℂ] Vec d) (i : LawIndex d) :
    PolyOn id (fun z ↦ act g z i) := by
  obtain ⟨a,b,c⟩ := i
  exact PolyOn.linear_apply
    (u := fun z ↦ lawOfCoordinates z (g.symm (basisVector a)) (g.symm (basisVector b)))
    (LawSpace.poly_mul _ _) g.toLinearMap c

private theorem stable (g : Vec d ≃ₗ[ℂ] Vec d) (β : Law d) (z : LawIndex d → ℂ) :
    act g z ∈ lawCoordinates '' lawOrbit β ↔ z ∈ lawCoordinates '' lawOrbit β := by
  constructor
  · rintro ⟨γ,hγ,he⟩
    have h := lawCoordinates_injective (show lawCoordinates γ =
      lawCoordinates (move g (lawOfCoordinates z)) from he)
    rw [h] at hγ
    exact ⟨_,lawOrbit_trans hγ (lawOrbit_symm (move_mem g _)),lawCoordinates_lawOfCoordinates z⟩
  · rintro ⟨γ,hγ,rfl⟩
    rw [act, lawOfCoordinates_lawCoordinates]
    exact ⟨_,lawOrbit_trans hγ (move_mem g _),rfl⟩

private theorem closure_map {S : Set (ι → ℂ)} {f : (ι → ℂ) → ι → ℂ}
    (hf : ∀ i, PolyOn id (fun z ↦ f z i)) (hs : Set.MapsTo f S S) :
    Set.MapsTo f (zeroLocus (vanishingIdeal S)) (zeroLocus (vanishingIdeal S)) := by
  intro x hx p hp
  obtain ⟨q,hq⟩ := PolyOn.eval (y := f) hf p
  refine (hq x).trans ?_
  apply hx
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  exact (hq y).symm.trans (mem_vanishingIdeal_iff.mp hp _ (hs hy))

/-- Every orbit of a bilinear law is relatively open in its Zariski closure. -/
theorem lawOrbit_open_in_closure (β : Law d) :
    AlgebraicSet (zeroLocus (vanishingIdeal (lawCoordinates '' lawOrbit β)) \
      (lawCoordinates '' lawOrbit β)) := by
  let S := lawCoordinates '' lawOrbit β
  have hc : ConstructibleSet S := by
    obtain ⟨ι,inst,U,f,hU,he⟩ := orbit_polynomial β
    unfold S
    rw [he]
    exact hU.constructible.image fun i ↦ ⟨f i,fun _ ↦ rfl⟩
  obtain ⟨_,⟨γ,hγ,rfl⟩,p,hp,hnp⟩ := relative_open_piece hc ⟨_,β,lawOrbit_refl β,rfl⟩
  refine le_antisymm (zeroLocus_vanishingIdeal_le _) ?_
  intro x hx
  have hclosed := algebraic_zeroLocus (vanishingIdeal S)
  refine ⟨hclosed.ge (zeroLocus_anti_mono (vanishingIdeal_anti_mono Set.diff_subset) hx),?_⟩
  rintro ⟨δ,hδ,rfl⟩
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hδ) hγ
  have he : act g (lawCoordinates δ) = lawCoordinates γ := by
    rw [act,lawOfCoordinates_lawCoordinates]
    funext ⟨i,j,k⟩
    change g (δ (g.symm (basisVector i)) (g.symm (basisVector j))) k =
      γ (basisVector i) (basisVector j) k
    rw [hg,g.apply_symm_apply,g.apply_symm_apply]
  have hm := closure_map (S := S) (f := act g) (poly_act g)
    (fun z hz ↦ (stable g β z).mpr hz)
  obtain ⟨q,hq⟩ := PolyOn.eval (y := act g) (poly_act g) p
  have hv : q ∈ vanishingIdeal (zeroLocus (vanishingIdeal S) \ S) := by
    apply mem_vanishingIdeal_iff.mpr
    rintro z ⟨hz,hz'⟩
    exact (hq z).symm.trans (mem_vanishingIdeal_iff.mp hp _
      ⟨hm hz,mt (stable g β z).mp hz'⟩)
  apply hnp
  rw [← he]
  exact (hq (lawCoordinates δ)).trans (hx q hv)

#print axioms lawOrbit_open_in_closure

end HilbertModality.Verification
