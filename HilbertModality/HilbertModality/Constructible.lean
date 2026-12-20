import HilbertModality.DenseFiber

/-!
# Constructible subsets of affine space

The definition is a finite union of differences of algebraic sets. Hilbert's
basis theorem recovers the equivalent Boolean calculus on polynomial equations.
-/

noncomputable section
namespace HilbertModality
open MvPolynomial

variable {ι κ α : Type} {A B : Set (ι → ℂ)}

theorem algebraic_zeroLocus (I : Ideal (MvPolynomial ι ℂ)) : AlgebraicSet (zeroLocus I) :=
  le_antisymm (zeroLocus_vanishingIdeal_le _)
    (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I))

theorem algebraic_empty : AlgebraicSet (∅ : Set (ι → ℂ)) := by
  simpa only [zeroLocus_top] using algebraic_zeroLocus (⊤ : Ideal (MvPolynomial ι ℂ))

theorem algebraic_univ : AlgebraicSet (Set.univ : Set (ι → ℂ)) := by
  simpa only [zeroLocus_bot] using algebraic_zeroLocus (⊥ : Ideal (MvPolynomial ι ℂ))

theorem AlgebraicSet.inter (ha : AlgebraicSet A) (hb : AlgebraicSet B) : AlgebraicSet (A ∩ B) := by
  refine le_antisymm (zeroLocus_vanishingIdeal_le _) ?_
  intro x hx
  exact ⟨(show zeroLocus (vanishingIdeal A) ≤ A from ha.ge)
    (zeroLocus_anti_mono (vanishingIdeal_anti_mono Set.inter_subset_left) hx),
    (show zeroLocus (vanishingIdeal B) ≤ B from hb.ge)
    (zeroLocus_anti_mono (vanishingIdeal_anti_mono Set.inter_subset_right) hx)⟩

theorem AlgebraicSet.union (ha : AlgebraicSet A) (hb : AlgebraicSet B) : AlgebraicSet (A ∪ B) := by
  refine le_antisymm (zeroLocus_vanishingIdeal_le _) ?_
  intro x hx
  by_contra hn
  obtain ⟨hna, hnb⟩ := not_or.mp hn
  rw [show A = _ from ha, mem_zeroLocus_iff] at hna
  rw [show B = _ from hb, mem_zeroLocus_iff] at hnb
  push_neg at hna hnb
  obtain ⟨p, hp, hpx⟩ := hna
  obtain ⟨q, hq, hqx⟩ := hnb
  have he : p * q ∈ vanishingIdeal (A ∪ B) := by
    apply mem_vanishingIdeal_iff.mpr
    rintro y (hy | hy)
    · rw [map_mul, mem_vanishingIdeal_iff.mp hp y hy, zero_mul]
    · rw [map_mul, mem_vanishingIdeal_iff.mp hq y hy, mul_zero]
  exact (mul_ne_zero hpx hqx) ((map_mul (eval x) p q).symm.trans (hx _ he))

theorem AlgebraicSet.finite_equations [Fintype ι] (h : AlgebraicSet A) :
    ∃ s : Finset (MvPolynomial ι ℂ), ∀ x, x ∈ A ↔ ∀ p ∈ s, eval x p = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishingIdeal A)
  have he : Ideal.span (s : Set (MvPolynomial ι ℂ)) = vanishingIdeal A := hs
  refine ⟨s, fun x ↦ ?_⟩
  rw [show A = _ from h, ← he, zeroLocus_span]
  rfl

private theorem from_pieces [Fintype α] (C D : α → Set (ι → ℂ))
    (hc : ∀ i, AlgebraicSet (C i) ∧ AlgebraicSet (D i))
    (h : ∀ x, x ∈ A ↔ ∃ i, x ∈ C i ∧ x ∉ D i) : ConstructibleSet A := by
  let e := (Fintype.equivFin α).symm
  refine ⟨_, C ∘ e, D ∘ e, fun i ↦ hc _, fun x ↦ ?_⟩
  rw [h]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩

theorem AlgebraicSet.constructible (ha : AlgebraicSet A) : ConstructibleSet A :=
  from_pieces (fun _ : Unit ↦ A) (fun _ ↦ ∅) (fun _ ↦ ⟨ha, algebraic_empty⟩)
    (fun _ ↦ by simp)

theorem constructible_empty : ConstructibleSet (∅ : Set (ι → ℂ)) := algebraic_empty.constructible

theorem constructible_univ : ConstructibleSet (Set.univ : Set (ι → ℂ)) :=
  algebraic_univ.constructible

theorem ConstructibleSet.union (ha : ConstructibleSet A) (hb : ConstructibleSet B) :
    ConstructibleSet (A ∪ B) := by
  obtain ⟨m, C, D, hc, h⟩ := ha
  obtain ⟨n, E, F, he, k⟩ := hb
  refine from_pieces (Sum.elim C E) (Sum.elim D F) ?_ ?_
  · rintro (i | j)
    · exact hc i
    · exact he j
  · intro x
    rw [Set.mem_union, h, k]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr j, hj⟩
    · rintro ⟨i | j, h'⟩
      · exact Or.inl ⟨i, h'⟩
      · exact Or.inr ⟨j, h'⟩

theorem ConstructibleSet.inter (ha : ConstructibleSet A) (hb : ConstructibleSet B) :
    ConstructibleSet (A ∩ B) := by
  obtain ⟨m, C, D, hc, h⟩ := ha
  obtain ⟨n, E, F, he, k⟩ := hb
  refine from_pieces (fun ij : Fin m × Fin n ↦ C ij.1 ∩ E ij.2)
    (fun ij ↦ D ij.1 ∪ F ij.2) (fun ij ↦ ⟨(hc _).1.inter (he _).1, (hc _).2.union (he _).2⟩) ?_
  intro x
  rw [Set.mem_inter_iff, h, k]
  constructor
  · rintro ⟨⟨i, hi, hd⟩, ⟨j, hj, hf⟩⟩
    exact ⟨(i,j), ⟨hi, hj⟩, not_or.mpr ⟨hd, hf⟩⟩
  · rintro ⟨⟨i,j⟩, ⟨hi, hj⟩, hn⟩
    exact ⟨⟨i, hi, fun h ↦ hn (.inl h)⟩, ⟨j, hj, fun h ↦ hn (.inr h)⟩⟩

private theorem prop_iInter [Finite α] {P : Set (ι → ℂ) → Prop}
    (ht : P Set.univ) (hi : ∀ A B, P A → P B → P (A ∩ B))
    {b : α → Set (ι → ℂ)} (h : ∀ i, P (b i)) : P (⋂ i, b i) := by
  classical
  have aux (s : Finset α) : P (⋂ i ∈ s, b i) := by
    induction s using Finset.induction_on with
    | empty => simpa using ht
    | @insert i s _ ih => simpa using hi _ _ (h i) ih
  letI := Fintype.ofFinite α
  simpa using aux Finset.univ

private theorem prop_iUnion [Finite α] {P : Set (ι → ℂ) → Prop}
    (ht : P ∅) (hi : ∀ A B, P A → P B → P (A ∪ B))
    {b : α → Set (ι → ℂ)} (h : ∀ i, P (b i)) : P (⋃ i, b i) := by
  classical
  have aux (s : Finset α) : P (⋃ i ∈ s, b i) := by
    induction s using Finset.induction_on with
    | empty => simpa using ht
    | @insert i s _ ih => simpa using hi _ _ (h i) ih
  letI := Fintype.ofFinite α
  simpa using aux Finset.univ

theorem constructible_iInter [Finite α] {b : α → Set (ι → ℂ)}
    (h : ∀ i, ConstructibleSet (b i)) : ConstructibleSet (⋂ i, b i) :=
  prop_iInter constructible_univ (fun _ _ ↦ ConstructibleSet.inter) h

theorem constructible_iUnion [Finite α] {b : α → Set (ι → ℂ)}
    (h : ∀ i, ConstructibleSet (b i)) : ConstructibleSet (⋃ i, b i) :=
  prop_iUnion constructible_empty (fun _ _ ↦ ConstructibleSet.union) h

theorem ConstructibleSet.compl (ha : ConstructibleSet A) : ConstructibleSet Aᶜ := by
  obtain ⟨m, C, D, hc, h⟩ := ha
  have he : Aᶜ = ⋂ i, (C i)ᶜ ∪ D i := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_union, h, not_exists, not_and_or,
      not_not]
  rw [he]
  refine constructible_iInter fun i ↦ ConstructibleSet.union ?_ (hc i).2.constructible
  exact from_pieces (fun _ : Unit ↦ Set.univ) (fun _ ↦ C i)
    (fun _ ↦ ⟨algebraic_univ, (hc i).1⟩) (fun _ ↦ by simp)

theorem ConstructibleSet.diff (ha : ConstructibleSet A) (hb : ConstructibleSet B) :
    ConstructibleSet (A \ B) := ha.inter hb.compl

theorem constructible_zero {f : (ι → ℂ) → ℂ} (h : PolyOn id f) :
    ConstructibleSet {x | f x = 0} := by
  obtain ⟨p, hp⟩ := h
  have he : {x | f x = 0} = zeroLocus (Ideal.span {p}) := by
    ext x
    simp [zeroLocus_span, hp]
  rw [he]
  exact (algebraic_zeroLocus _).constructible

theorem constructible_eq {f g : (ι → ℂ) → ℂ} (hf : PolyOn id f) (hg : PolyOn id g) :
    ConstructibleSet {x | f x = g x} := by
  simpa only [sub_eq_zero] using constructible_zero (hf.sub hg)

theorem ConstructibleSet.induction_on [Fintype ι] {P : Set (ι → ℂ) → Prop}
    (h : ConstructibleSet A)
    (zero : ∀ p : MvPolynomial ι ℂ, P {x | eval x p = 0})
    (univ : P Set.univ)
    (inter : ∀ A B, P A → P B → P (A ∩ B))
    (union : ∀ A B, P A → P B → P (A ∪ B))
    (compl : ∀ A, P A → P Aᶜ) : P A := by
  have aux (T : Set (ι → ℂ)) (hT : AlgebraicSet T) : P T := by
    obtain ⟨s, hs⟩ := hT.finite_equations
    have he : T = ⋂ p : s, {x | eval x p.val = 0} := by
      ext x
      simp only [hs, Set.mem_iInter, Set.mem_setOf_eq, Subtype.forall]
    rw [he]
    exact prop_iInter univ inter (fun i ↦ zero _)
  obtain ⟨m, C, D, hc, h⟩ := h
  have he : A = ⋃ i, (C i ∩ (D i)ᶜ) := by ext x; simp [h]
  rw [he]
  have h0 : P ∅ := by simpa using compl _ univ
  exact prop_iUnion h0 union (fun i ↦ inter _ _ (aux _ (hc i).1) (compl _ (aux _ (hc i).2)))

theorem ConstructibleSet.preimage [Fintype κ] {B : Set (κ → ℂ)} (h : ConstructibleSet B)
    {f : (ι → ℂ) → κ → ℂ} (hf : ∀ i, PolyOn id (fun x ↦ f x i)) :
    ConstructibleSet (f ⁻¹' B) := by
  apply h.induction_on (P := fun B ↦ ConstructibleSet (f ⁻¹' B))
  · intro p
    exact constructible_zero (PolyOn.eval (y := f) hf p)
  · exact constructible_univ
  · exact fun _ _ h k ↦ h.inter k
  · exact fun _ _ h k ↦ h.union k
  · exact fun _ h ↦ h.compl

end HilbertModality
