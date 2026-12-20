import HilbertModality

/-!
# Avoiding prescribed orbits

Report-only supplement. We pull back an arbitrary law family away from an
exceptional constructible set. We deduce finite avoidance and specialise
to the binary row. The external classifications of Gorenstein and standard graded
objects are used only in the mathematical text.
-/

namespace ModalityPaper
open HilbertModality

/-- The ambient classification settles the boundary examples without redoing any geometry. -/
theorem tail_examples :
    ModalityExactly [1,3,2,2] 0 ∧
    ModalityExactly [1,3,2,2,1] 2 ∧
    ModalityExactly [1,3,2,2,1,1] 1 :=
  ⟨FiniteTemplate.modality (by unfold FiniteTemplate; decide),
   (exactTwoStatement 3 1 (by decide)).mpr (.inl ⟨rfl,rfl⟩),
   OneTemplate.modality (by unfold OneTemplate; decide)⟩

theorem binary_case : ModalityExactly [1,2,2,2,2,1,1,1,1] 1 :=
  OneTemplate.modality (by unfold OneTemplate; decide)

/-- Avoid a constructible exceptional set of smaller dimension in the parameter space.
The new law family is an injective coordinate pullback of the given family. -/
theorem restrict_family {H : HF} {m r : ℕ} {P B : Set (Vec m)}
    {f : Vec m → Law (radicalDim H)} (hf : LawFamily H P f)
    (hd : natDim r ≤ affineDim P) (hB : ConstructibleSet B) (hb : affineDim B < natDim r) :
    ∃ (n : ℕ) (Q : Set (Vec n)) (j : Fin m → Fin n),
      Set.MapsTo (fun z ↦ z ∘ j) Q (P \ B) ∧ Set.InjOn (fun z ↦ z ∘ j) Q ∧
      LawFamily H Q (fun z ↦ f (z ∘ j)) ∧ natDim r ≤ affineDim Q := by
  have he : P ⊆ (P \ B) ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact .inr h
    · exact .inl ⟨hx,h⟩
  have hle := hd.trans (affineDim_mono he)
  rw [affineDim_union] at hle
  have hdim := (le_max_iff.mp hle).resolve_right (not_le.mpr hb)
  obtain ⟨n,Q,j,hir,hq,hs,hi⟩ := (hf.1.2.1.constructible.diff hB).affine_model hdim
  refine ⟨n,Q,j,hs,hi,⟨hir,fun z hz ↦ hf.2.1 _ (hs hz).1,?_,?_⟩,hq⟩
  · intro c
    obtain ⟨p,hp⟩ := hf.2.2.1 c
    refine ⟨MvPolynomial.rename j p, fun z hz ↦ ?_⟩
    rw [MvPolynomial.eval_rename]
    exact hp _ (hs hz).1
  · intro β hβ
    refine Set.Finite.of_finite_image (f := fun z ↦ z ∘ j) ?_ (hi.mono (fun _ h ↦ h.1))
    refine (hf.2.2.2 β hβ).subset ?_
    rintro _ ⟨z,⟨hz,hm⟩,rfl⟩
    exact ⟨(hs hz).1,hm⟩

/-- A positive threshold survives removal of any finite list of isomorphism classes. -/
theorem avoiding_orbits {H : HF} {r : ℕ} (hr : 0 < r) (h : ModalityAtLeast H r)
    (F : Set (Law (radicalDim H))) (hF : F.Finite) (hs : F ⊆ X H) :
    ∃ (m : ℕ) (P : Set (Vec m)) (f : Vec m → Law (radicalDim H)),
      LawFamily H P f ∧ natDim r ≤ affineDim P ∧
      ∀ x ∈ P, ∀ β ∈ F, f x ∉ lawOrbit β := by
  obtain ⟨m,P,f,hf,hd⟩ := (familyThresholds H r).mp h
  let B := ⋃ β ∈ F, {x | x ∈ P ∧ f x ∈ lawOrbit β}
  have hb : B.Finite := hF.biUnion fun β hβ ↦ hf.2.2.2 β (hs hβ)
  have hc : ConstructibleSet B := by
    letI := hb.fintype
    have e : B = ⋃ x : B, ({x.val} : Set (Vec m)) := by ext; simp
    rw [e]
    exact constructible_iUnion fun x ↦ (irreducibleAffine_singleton x.val).2.1.constructible
  have hl : affineDim B < natDim r := lt_of_le_of_lt (affineDim_le_zero_of_finite hb)
    (lt_of_not_ge (fun hh ↦ (not_le.mpr hr) (natDim_le_natDim.mp hh)))
  obtain ⟨n,Q,j,hj,_,hg,hq⟩ := restrict_family hf hd hc hl
  refine ⟨n,Q,_,hg,hq,fun z hz β hβ hm ↦ (hj hz).2 ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨β,hβ,(hj hz).1,hm⟩

/-- Arithmetic of the exceptional equality in Elias and Valla,
with their indices S = k+s and T = k. No Gorenstein classification is assumed. -/
theorem exceptional_equality (k s : ℕ) :
    (∃ i : ℕ, i+2 ≤ k ∧ 2*(i+1) = (k+s)-k+1) ↔
      s % 2 = 1 ∧ s+3 ≤ 2*k := by
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · intro h
    exact ⟨(s-1)/2,by omega⟩

/-- Throughout row A a curve can avoid arbitrary finitely many law orbits. -/
theorem binary_avoidance {k s : ℕ} (hk : 3 ≤ k) (hs : 2 ≤ s) (he : s+3 ≤ 2*k) :
    let H := [1] ++ block 2 k ++ block 1 s
    ModalityExactly H 1 ∧
    ∀ F : Set (Law (radicalDim H)), F.Finite → F ⊆ X H →
    ∃ (m : ℕ) (P : Set (Vec m)) (f : Vec m → Law (radicalDim H)),
      LawFamily H P f ∧ natDim 1 ≤ affineDim P ∧
      ∀ x ∈ P, ∀ β ∈ F, f x ∉ lawOrbit β := by
  have ho := OneTemplate.modality ((oneTemplate_iff_shape _).mpr (.a k s hk hs he))
  exact ⟨ho,avoiding_orbits (by decide : 0 < 1) ho.1⟩

/-- The next tail length and all subsequent ones are on the finite list. -/
theorem binary_after {k s : ℕ} (hk : 3 ≤ k) (he : 2*k ≤ s+2) :
    ModalityExactly ([1] ++ block 2 k ++ block 1 s) 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact FiniteTemplate.modality ((finiteTemplate_iff_shape _).mpr
    (.f4 t s (by omega) (.inr (.inr (by omega)))))

#print axioms tail_examples
#print axioms binary_case
#print axioms restrict_family
#print axioms avoiding_orbits
#print axioms exceptional_equality
#print axioms binary_avoidance
#print axioms binary_after

end ModalityPaper
