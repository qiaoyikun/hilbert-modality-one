import HilbertModality.Components
import HilbertModality.PolynomialImage
import HilbertModality.OrbitPolynomial

/-! Finiteness of the isomorphism classes, without assuming numerical admissibility. -/
namespace HilbertModality

theorem lawOrbit_inter_of_common_minimalPrime {d : ℕ} (β γ : Law d) (p)
    (hβ : p ∈ (MvPolynomial.vanishingIdeal (lawCoordinates '' lawOrbit β)).minimalPrimes)
    (hγ : p ∈ (MvPolynomial.vanishingIdeal (lawCoordinates '' lawOrbit γ)).minimalPrimes) :
    (lawOrbit β ∩ lawOrbit γ).Nonempty := by
  obtain ⟨ι, _, D, f, hd, hf⟩ := orbit_polynomial β
  obtain ⟨τ, _, E, g, he, hg⟩ := orbit_polynomial γ
  have hn : ((lawCoordinates '' lawOrbit β) ∩ (lawCoordinates '' lawOrbit γ)).Nonempty := by
    rw [hf] at hβ ⊢
    rw [hg] at hγ ⊢
    exact polynomial_images_intersect hd he f g p hβ hγ
  obtain ⟨_, ⟨b, hb, rfl⟩, ⟨c, hc, hcb⟩⟩ := hn
  exact ⟨b, hb, lawCoordinates_injective hcb ▸ hc⟩

theorem finitelyManyClasses_iff_not_one (H : HF) :
    FinitelyManyClasses H ↔ ¬ ModalityAtLeast H 1 :=
  (finitelyManyClasses_iff_finiteLawOrbits H).trans
    ⟨FiniteLawOrbits.not_one,
      fun h ↦ finiteLawOrbits_of_not_one_aux h lawOrbit_inter_of_common_minimalPrime⟩

/-- On an empty locus there are finitely many classes but no orbit stratum. -/
theorem modality_zero_iff (H : HF) :
    ModalityExactly H 0 ↔ Realizable H ∧ FinitelyManyClasses H :=
  and_congr (modalityAtLeast_zero_iff H) (finitelyManyClasses_iff_not_one H).symm

theorem finiteness_of_realizable {H : HF} (h : Realizable H) :
    ModalityExactly H 0 ↔ FinitelyManyClasses H :=
  (modality_zero_iff H).trans (and_iff_right h)

theorem finitenessCriterion_iff :
    FinitenessCriterion ↔ ∀ H, Admissible H → Realizable H := by
  constructor
  · intro h H ha
    by_contra he
    have hf : FinitelyManyClasses H :=
      ⟨0, Fin.elim0, fun k ↦ k.elim0, fun A hA ↦ (he ⟨A, hA⟩).elim⟩
    exact he ((modality_zero_iff H).mp ((h H ha).mpr hf)).1
  · exact fun h H ha ↦ finiteness_of_realizable (h H ha)

theorem AdmissibilityStatement.finiteness (ha : AdmissibilityStatement) : FinitenessCriterion :=
  finitenessCriterion_iff.mpr fun H h ↦
    (ha H (Bool.and_eq_true_iff.mp h).1).1.mp h

end HilbertModality
