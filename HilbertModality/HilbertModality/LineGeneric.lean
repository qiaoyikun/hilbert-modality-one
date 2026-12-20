import HilbertModality.Constructible
import HilbertModality.ProductDimension

/-! A constructible subset of a line agrees with its generic truth value
away from the roots of finitely many nonzero specializations. -/

noncomputable section
namespace HilbertModality

variable {ι : Type} {S : Set (ι ⊕ Unit → ℂ)} {T : Set (ι → ℂ)}

def lineFiber (S : Set (ι ⊕ Unit → ℂ)) (x : ι → ℂ) : Set ℂ :=
  {y | Sum.elim x (fun _ ↦ y) ∈ S}

namespace Line

abbrev Eqn (ι : Type) := Polynomial (MvPolynomial ι ℂ)

def specialize (p : Eqn ι) (x : ι → ℂ) := p.map (MvPolynomial.eval x)

def join (x : ι → ℂ) (y : ℂ) : ι ⊕ Unit → ℂ := Sum.elim x (fun _ ↦ y)

theorem join_proj (z : ι ⊕ Unit → ℂ) : join (z ∘ Sum.inl) (z (.inr ())) = z := by
  funext i
  rcases i with i | ⟨⟩ <;> rfl

theorem polynomial (f : MvPolynomial (ι ⊕ Unit) ℂ) :
    ∃ p : Eqn ι, ∀ x y,
      MvPolynomial.eval (join x y) f = Polynomial.eval y (specialize p x) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Polynomial.C (MvPolynomial.C c), fun x y ↦ by simp [specialize]⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q, fun x y ↦ by simp only [map_add, hp, hq, specialize, Polynomial.map_add,
      Polynomial.eval_add]⟩
  | mul_X f i hf =>
    obtain ⟨p,hp⟩ := hf
    cases i with
    | inl i =>
      refine ⟨p * Polynomial.C (MvPolynomial.X i), ?_⟩
      intro x y
      rw [map_mul, hp]
      simp [specialize, join]
    | inr i =>
      refine ⟨p * Polynomial.X, ?_⟩
      intro x y
      rw [map_mul, hp]
      simp [specialize, join]

def exceptional (F : Set (Eqn ι)) (x : ι → ℂ) (y : ℂ) : Prop :=
  ∃ p ∈ F, specialize p x ≠ 0 ∧ Polynomial.eval y (specialize p x) = 0

theorem exceptional_finite {F : Set (Eqn ι)} (hf : F.Finite) (x : ι → ℂ) :
    {y | exceptional F x y}.Finite := by
  let D := {p ∈ F | specialize p x ≠ 0}
  have hd : D.Finite := hf.subset fun _ h ↦ h.1
  refine (hd.biUnion (t := fun p ↦ {y | (specialize p x).IsRoot y})
    (fun p hp ↦ Polynomial.finite_setOf_isRoot hp.2)).subset ?_
  rintro y ⟨p,hp,hne,hy⟩
  exact Set.mem_biUnion ⟨hp,hne⟩ hy

private theorem exceptional_mono {F G : Set (Eqn ι)} (h : F ⊆ G) {x : ι → ℂ} {y : ℂ} :
    exceptional F x y → exceptional G x y :=
  fun ⟨p,hp,he⟩ ↦ ⟨p,h hp,he⟩

private theorem generic [Fintype ι] (hs : ConstructibleSet S) :
    ∃ (F : Set (Eqn ι)) (A : Set (ι → ℂ)), F.Finite ∧ ConstructibleSet A ∧
      ∀ x y, ¬exceptional F x y → (join x y ∈ S ↔ x ∈ A) := by
  apply hs.induction_on (P := fun U ↦
    ∃ (F : Set (Eqn ι)) (A : Set (ι → ℂ)), F.Finite ∧ ConstructibleSet A ∧
      ∀ x y, ¬exceptional F x y → (join x y ∈ U ↔ x ∈ A))
  · intro f
    obtain ⟨p, hp⟩ := polynomial f
    refine ⟨{p}, {x | specialize p x = 0}, Set.finite_singleton _, ?_, ?_⟩
    · have he : {x | specialize p x = 0} =
          MvPolynomial.zeroLocus (Ideal.span (Set.range p.coeff)) := by
        ext x
        simp [MvPolynomial.zeroLocus_span, Polynomial.ext_iff, specialize]
      rw [he]
      exact (algebraic_zeroLocus _).constructible
    · intro x y hn
      simp only [Set.mem_setOf_eq, hp]
      refine ⟨fun h ↦ Classical.byContradiction fun hne ↦ hn ⟨p, rfl, hne, h⟩, ?_⟩
      intro h
      rw [h, Polynomial.eval_zero]
  · exact ⟨∅, Set.univ, Set.finite_empty, constructible_univ, fun _ _ _ ↦ Iff.rfl⟩
  · intro S T h k
    obtain ⟨F, A, hf, ha, h⟩ := h
    obtain ⟨G, B, hg, hb, k⟩ := k
    refine ⟨F ∪ G, A ∩ B, hf.union hg, ha.inter hb, ?_⟩
    exact fun x y hn ↦ and_congr (h x y (hn ∘ exceptional_mono Set.subset_union_left))
      (k x y (hn ∘ exceptional_mono Set.subset_union_right))
  · intro S T h k
    obtain ⟨F, A, hf, ha, h⟩ := h
    obtain ⟨G, B, hg, hb, k⟩ := k
    refine ⟨F ∪ G, A ∪ B, hf.union hg, ha.union hb, ?_⟩
    exact fun x y hn ↦ or_congr (h x y (hn ∘ exceptional_mono Set.subset_union_left))
      (k x y (hn ∘ exceptional_mono Set.subset_union_right))
  · intro S h
    obtain ⟨F, A, hf, ha, h⟩ := h
    exact ⟨F, Aᶜ, hf, ha.compl, fun x y hn ↦ not_congr (h x y hn)⟩

theorem description [Fintype ι] (hs : ConstructibleSet S) :
    ConstructibleSet {x | (lineFiber S x).Infinite} ∧
    ∃ F : Set (Eqn ι), F.Finite ∧
      ∀ x, (lineFiber S x).Finite → ∀ y ∈ lineFiber S x, exceptional F x y := by
  obtain ⟨F, A, hf, ha, h⟩ := generic hs
  have hh (x : ι → ℂ) : (lineFiber S x).Infinite ↔ x ∈ A := by
    have he := exceptional_finite hf x
    constructor
    · intro hi
      by_contra hn
      exact hi (he.subset fun y hy ↦ Classical.byContradiction fun hy' ↦ hn ((h x y hy').mp hy))
    · intro hx hfin
      letI : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
      apply (Set.infinite_univ (α := ℂ))
      apply (he.union hfin).subset
      exact fun y _ ↦ or_iff_not_imp_left.mpr fun hy ↦ (h x y hy).mpr hx
  refine ⟨by rwa [show {x | (lineFiber S x).Infinite} = A from Set.ext hh], F, hf, ?_⟩
  intro x hx y hy
  by_contra hn
  exact (hh x).mpr ((h x y hn).mp hy) hx

end Line

variable [Fintype ι]

theorem ConstructibleSet.lineInfinite (hs : ConstructibleSet S) :
    ConstructibleSet {x | (lineFiber S x).Infinite} := (Line.description hs).1

theorem affineDim_lineInfinite (_hs : ConstructibleSet S) (ht : ∀ x ∈ T, (lineFiber S x).Infinite) :
    affineDim {z | z ∈ S ∧ z ∘ Sum.inl ∈ T} = affineDim T + natDim 1 := by
  have he : MvPolynomial.vanishingIdeal {z | z ∈ S ∧ z ∘ Sum.inl ∈ T} =
      MvPolynomial.vanishingIdeal {z : ι ⊕ Unit → ℂ | z ∘ Sum.inl ∈ T} := by
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    refine ⟨?_, fun h z hz ↦ h z hz.2⟩
    intro h z hz
    obtain ⟨p,hp⟩ := Line.polynomial f
    let x := z ∘ Sum.inl
    have h0 : Line.specialize p x = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (ht x hz).mono
      intro y hy
      exact (hp x y).symm.trans (h _ ⟨hy,hz⟩)
    have hx := hp x (z (.inr ()))
    rw [h0, Polynomial.eval_zero] at hx
    exact (congrArg (fun a ↦ MvPolynomial.eval a f) (Line.join_proj z)).symm.trans hx
  have ha := affineDim_product (κ := Unit) T
  rw [Fintype.card_unit] at ha
  exact (congrArg (fun I : Ideal (MvPolynomial (ι ⊕ Unit) ℂ) ↦ ringKrullDim
    (MvPolynomial (ι ⊕ Unit) ℂ ⧸ I)) he).trans ha

end HilbertModality
