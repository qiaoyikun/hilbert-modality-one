import HilbertModality.OrderIdeal
import HilbertModality.MonomialLaw
import HilbertModality.Finiteness
import HilbertModality.LawToIdeal
import HilbertModality.Lifting
import HilbertModality.OneOutput

/-! Existence for all admissible functions, and the finiteness criterion. -/

namespace HilbertModality

theorem Admissible.realizable {H : HF} (ha : Admissible H) : Realizable H :=
  (Lex.standardSet ha).realizable ha.wellFormed

theorem Admissible.nonempty_X {H : HF} (ha : Admissible H) : (X H).Nonempty :=
  (realizable_iff_nonempty_X H).mp ha.realizable

theorem Admissible.nonempty_Y {H : HF} (ha : Admissible H) : (Y H).Nonempty :=
  (nonempty_X_iff_nonempty_Y H).mp ha.nonempty_X

theorem Admissible.modality_ge_zero {H : HF} (ha : Admissible H) : ModalityAtLeast H 0 :=
  (modalityAtLeast_zero_iff H).mpr ha.realizable

/-- Proposition 2.7 for all admissible Hilbert functions. -/
theorem finitenessCriterion : FinitenessCriterion :=
  fun _ ha ↦ finiteness_of_realizable ha.realizable

/-- The pointwise equivalence of the two presentations, including the lifting of isomorphisms. -/
theorem orbitCorrespondence (H : HF) : OrbitCorrespondence H :=
  ⟨fun _ h ↦ exists_presents_of_mem_X h, fun _ h ↦ exists_presents_of_mem_Y h,
    fun _ _ _ _ h k ↦ presents_orbit_iff h k⟩

theorem field_modality : ModalityExactly [1] 0 :=
  (modality_zero_iff _).mpr field_realizable_finite

theorem squareZero_modality {n : ℕ} (hn : 1 ≤ n) : ModalityExactly [1,n] 0 :=
  (modality_zero_iff _).mpr (squareZero_realizable_finite hn)

theorem oneOutput_modality {n : ℕ} (hn : 1 ≤ n) : ModalityExactly [1,n,1] 0 :=
  (modality_zero_iff _).mpr ⟨oneOutput_realizable hn, oneOutput_finite n⟩

end HilbertModality
