import HilbertModality.Representatives
import HilbertModality.Dimension
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Finite unions of orbits

The Krull dimension of a union of two affine subsets is the maximum of the
two dimensions. A finite cover of the law locus by orbits therefore bounds
the dimension of each nonempty stratum by the common orbit dimension.
-/

noncomputable section

namespace HilbertModality

variable {ι : Type} {d : ℕ}

/-- The spectrum of the coordinate ring is the closed set of primes
containing the vanishing ideal, with order given by inclusion. -/
theorem affineDim_eq_krullDim (S : Set (ι → ℂ)) :
    affineDim S = Order.krullDim (PrimeSpectrum.zeroLocus (R := MvPolynomial ι ℂ)
      (MvPolynomial.vanishingIdeal S)) :=
  Order.krullDim_eq_of_orderIso
    (MvPolynomial.vanishingIdeal S).primeSpectrumQuotientOrderIsoZeroLocus

private lemma coheight_le_zeroLocus {R : Type} [CommRing R]
    {T : Set (PrimeSpectrum R)} (p : T) {I : Ideal R} (hp : I ≤ p.val.asIdeal) :
    (Order.coheight p : Dim) ≤ Order.krullDim (PrimeSpectrum.zeroLocus (R := R) I) := by
  rw [Order.coheight_eq_krullDim_Ici]
  refine Order.krullDim_le_of_strictMono
    (fun q : Set.Ici p ↦ ⟨q.val.val, ?_⟩) (fun _ _ h ↦ h)
  show I ≤ q.val.val.asIdeal
  exact hp.trans q.property

theorem affineDim_union (S T : Set (ι → ℂ)) :
    affineDim (S ∪ T) = max (affineDim S) (affineDim T) := by
  refine le_antisymm ?_ (max_le (affineDim_mono Set.subset_union_left)
    (affineDim_mono Set.subset_union_right))
  have h : MvPolynomial.vanishingIdeal (S ∪ T) =
      MvPolynomial.vanishingIdeal S ⊓ MvPolynomial.vanishingIdeal T := by
    ext f
    simp only [Ideal.mem_inf, MvPolynomial.mem_vanishingIdeal_iff]
    exact ⟨fun hf ↦ ⟨fun x hx ↦ hf x (.inl hx), fun x hx ↦ hf x (.inr hx)⟩,
      fun hf x hx ↦ hx.elim (hf.1 x) (hf.2 x)⟩
  rw [affineDim_eq_krullDim, affineDim_eq_krullDim, affineDim_eq_krullDim, h,
    PrimeSpectrum.zeroLocus_inf, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun p ↦ ?_
  rcases p.property with hp | hp
  · exact le_max_of_le_left (coheight_le_zeroLocus p hp)
  · exact le_max_of_le_right (coheight_le_zeroLocus p hp)

@[simp] theorem affineDim_empty : affineDim (∅ : Set (ι → ℂ)) = ⊥ := by
  rw [affineDim_eq_krullDim, MvPolynomial.vanishingIdeal_empty,
    PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr rfl, Order.krullDim_eq_bot]

theorem lawDim_union (S T : Set (Law d)) :
    lawDim (S ∪ T) = max (lawDim S) (lawDim T) := by
  rw [lawDim, Set.image_union, affineDim_union]
  rfl

theorem lawDim_biUnion_le {α : Type} {S : Set α} (hs : S.Finite) {f : α → Set (Law d)}
    {n : Dim} (h : ∀ a ∈ S, lawDim (f a) ≤ n) :
    lawDim (⋃ a ∈ S, f a) ≤ n := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp [lawDim]
  | @insert a S _ _ ih =>
    rw [Set.biUnion_insert, lawDim_union]
    exact max_le (h a (Set.mem_insert a S)) (ih fun b hb ↦ h b (Set.mem_insert_of_mem _ hb))

theorem FiniteLawOrbits.stratum_le {H : HF} (h : FiniteLawOrbits H) (j : ℕ) :
    lawDim (Xstratum H j) ≤ natDim j := by
  obtain ⟨S, hs, hS, hcover⟩ := h
  let T := S ∩ Xstratum H j
  have hsub : Xstratum H j ⊆ ⋃ γ ∈ T, lawOrbit γ := by
    intro β hβ
    obtain ⟨γ, hγ, hβγ⟩ := hcover β hβ.1
    have hd : lawDim (lawOrbit γ) = natDim j := (lawOrbit_eq hβγ) ▸ hβ.2
    exact Set.mem_biUnion ⟨hγ, hS hγ, hd⟩ hβγ
  exact (lawDim_mono hsub).trans
    (lawDim_biUnion_le (hs.inter_of_left _) fun γ hγ ↦ hγ.2.2.le)

theorem FiniteLawOrbits.not_one {H : HF} (h : FiniteLawOrbits H) :
    ¬ ModalityAtLeast H 1 := by
  rintro ⟨j, _, hj⟩
  exact Nat.not_succ_le_self j (natDim_le_natDim.mp (hj.trans (h.stratum_le j)))

end HilbertModality
