import HilbertModality.Union
import HilbertModality.Bound
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# A finite set of possible components at modality zero

A full-dimensional subset of an affine locus shares at least one minimal
prime with that locus. If two orbits sharing a component must meet, this
gives finite orbit covers for each stratum and hence for the full locus.
-/

noncomputable section

namespace HilbertModality

open MvPolynomial

/-- A longest chain in the smaller closed set is also maximal at its lower
end in the larger one. Its bottom prime represents a shared component. -/
theorem common_minimalPrime_of_full_dimension {ι : Type} {S T : Set (ι → ℂ)}
    {j : ℕ} (hST : S ⊆ T) (hS : affineDim S = natDim j)
    (hT : ¬ natDim (j + 1) ≤ affineDim T) :
    ∃ p, p ∈ (vanishingIdeal S).minimalPrimes ∧ p ∈ (vanishingIdeal T).minimalPrimes := by
  let Z (V : Set (ι → ℂ)) := PrimeSpectrum.zeroLocus (R := MvPolynomial ι ℂ) (vanishingIdeal V)
  have hle : vanishingIdeal T ≤ vanishingIdeal S := by
    intro f hf
    exact mem_vanishingIdeal_iff.mpr fun x hx ↦ mem_vanishingIdeal_iff.mp hf x (hST hx)
  have he : Order.krullDim (Z S) = natDim j := (affineDim_eq_krullDim S).symm.trans hS
  have hfd : FiniteDimensionalOrder (Z S) := by
    rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, he]
    exact ⟨WithBot.coe_ne_bot, fun h ↦ ENat.coe_ne_top j (WithBot.coe_injective h)⟩
  let c := LTSeries.longestOf (Z S)
  have hlen : c.length = j := by
    have hc : natDim c.length = natDim j :=
      (Order.krullDim_eq_length_of_finiteDimensionalOrder (α := Z S)).symm.trans he
    exact le_antisymm (natDim_le_natDim.mp hc.le) (natDim_le_natDim.mp hc.ge)
  let incl : (Z S) → (Z T) := fun p ↦ ⟨p.val, hle.trans p.property⟩
  let chain := c.map incl (fun _ _ h ↦ h)
  let p := c.head.val.asIdeal
  have hp : p ∈ (vanishingIdeal T).minimalPrimes := by
    refine ⟨⟨c.head.val.isPrime, hle.trans c.head.property⟩, ?_⟩
    intro q hq hqp
    by_contra hpq
    let q' : Z T := ⟨⟨q, hq.1⟩, hq.2⟩
    have hlt : q' < chain.head := show q < p from lt_of_le_not_ge hqp hpq
    apply hT
    rw [affineDim_eq_krullDim, ← hlen]
    have hlength : (chain.cons q' hlt).length = c.length + 1 := by simp [chain]
    rw [← hlength]
    exact Order.LTSeries.length_le_krullDim (chain.cons q' hlt)
  exact ⟨p, ⟨⟨hp.1.1, c.head.property⟩, fun q hq hqp ↦ hp.2 ⟨hq.1, hle.trans hq.2⟩ hqp⟩, hp⟩

private theorem finite_stratum_representatives {H : HF} (hone : ¬ ModalityAtLeast H 1)
    (hinter : ∀ β γ : Law (radicalDim H), ∀ p,
      p ∈ (vanishingIdeal (lawCoordinates '' lawOrbit β)).minimalPrimes →
      p ∈ (vanishingIdeal (lawCoordinates '' lawOrbit γ)).minimalPrimes →
      (lawOrbit β ∩ lawOrbit γ).Nonempty) (j : ℕ) :
    ∃ S : Set (Law (radicalDim H)), S.Finite ∧ S ⊆ X H ∧
      ∀ β ∈ Xstratum H j, ∃ γ ∈ S, β ∈ lawOrbit γ := by
  classical
  let V := vanishingIdeal (lawCoordinates '' Xstratum H j)
  let P := {p | p ∈ V.minimalPrimes ∧ ∃ β ∈ Xstratum H j,
    p ∈ (vanishingIdeal (lawCoordinates '' lawOrbit β)).minimalPrimes}
  have hp : P.Finite := V.finite_minimalPrimes_of_isNoetherianRing.subset fun _ h ↦ h.1
  have : Finite P := hp.to_subtype
  choose f hf hf' using fun p : P ↦ p.property.2
  refine ⟨Set.range f, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hf p).1
  · intro β hβ
    have hsub := Set.image_mono (f := lawCoordinates) (lawOrbit_subset_stratum hβ)
    obtain ⟨p, hpo, hps⟩ := common_minimalPrime_of_full_dimension hsub hβ.2
      (fun h ↦ hone ⟨j, ⟨β, hβ⟩, h⟩)
    let i : P := ⟨p, hps, β, hβ, hpo⟩
    obtain ⟨γ, hγ, hγ'⟩ := hinter β (f i) p hpo (hf' i)
    exact ⟨f i, ⟨i, rfl⟩, lawOrbit_trans hγ' (lawOrbit_symm hγ)⟩

theorem finiteLawOrbits_of_not_one_aux {H : HF} (hone : ¬ ModalityAtLeast H 1)
    (hinter : ∀ β γ : Law (radicalDim H), ∀ p,
      p ∈ (vanishingIdeal (lawCoordinates '' lawOrbit β)).minimalPrimes →
      p ∈ (vanishingIdeal (lawCoordinates '' lawOrbit γ)).minimalPrimes →
      (lawOrbit β ∩ lawOrbit γ).Nonempty) :
    FiniteLawOrbits H := by
  classical
  obtain ⟨n, hn⟩ := exists_law_bound (radicalDim H)
  choose f hf hX hcover using finite_stratum_representatives hone hinter
  refine ⟨⋃ j ∈ Set.Iic n, f j, (Set.finite_Iic n).biUnion (fun j _ ↦ hf j),
    Set.iUnion₂_subset (fun j _ ↦ hX j), ?_⟩
  intro β hβ
  obtain ⟨j, hj⟩ := lawDim_eq_nat (show (lawOrbit β).Nonempty from ⟨β, lawOrbit_refl β⟩)
  have hjn : j ≤ n := natDim_le_natDim.mp (hj.ge.trans (hn _))
  obtain ⟨γ, hγ, he⟩ := hcover j β ⟨hβ, hj⟩
  exact ⟨γ, Set.mem_biUnion hjn hγ, he⟩

end HilbertModality
