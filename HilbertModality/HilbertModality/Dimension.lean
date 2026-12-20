import HilbertModality.Statements

/-! Dimension inequalities and thresholds for the law space. -/
noncomputable section

namespace HilbertModality

@[simp] theorem natDim_le_natDim {r s : ℕ} : natDim r ≤ natDim s ↔ r ≤ s :=
  WithBot.coe_le_coe.trans ENat.coe_le_coe

theorem modalityAtLeast_mono {H : HF} {r s : ℕ} (hrs : r ≤ s)
    (h : ModalityAtLeast H s) : ModalityAtLeast H r := by
  obtain ⟨j, hne, hd⟩ := h
  exact ⟨j, hne, le_trans (natDim_le_natDim.mpr (Nat.add_le_add_left hrs j)) hd⟩

theorem ModalityExactly.unique {H : HF} {r s : ℕ} (hr : ModalityExactly H r)
    (hs : ModalityExactly H s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (hr.2 (modalityAtLeast_mono h hs.1)).elim
  · exact h
  · exact (hs.2 (modalityAtLeast_mono h hr.1)).elim

theorem affineDim_mono {ι : Type} {S T : Set (ι → ℂ)} (h : S ⊆ T) :
    affineDim S ≤ affineDim T := by
  have hle : MvPolynomial.vanishingIdeal T ≤ MvPolynomial.vanishingIdeal S := by
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hp ⊢
    exact fun x hx ↦ hp x (h hx)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)

theorem lawDim_mono {d : ℕ} {S T : Set (Law d)} (h : S ⊆ T) :
    lawDim S ≤ lawDim T := affineDim_mono (Set.image_mono h)

end HilbertModality
