import HilbertModality.IncidenceChange
import HilbertModality.IncidenceFibers
import HilbertModality.FiniteTransport

/-!
# Dimension shift for arbitrary invariant sets of laws

Source coordinates add (n+1)d parameters and normalized quotient coordinates
add (d+1)d. The common additive d comes from the image of the unit. Only the
law side needs a finite cover. Padded words give such a cover even though
the definition of the ideal dimension takes a supremum over arbitrary marks.
-/

noncomputable section
namespace HilbertModality

theorem affineDim_iUnion_le {α ι : Type} [Finite α] {f : α → Set (ι → ℂ)}
    {n : Dim} (h : ∀ a, affineDim (f a) ≤ n) : affineDim (⋃ a, f a) ≤ n := by
  suffices hb : ∀ s : Set α, s.Finite → affineDim (⋃ a ∈ s, f a) ≤ n by
    simpa using hb Set.univ (Set.finite_univ)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert, affineDim_union]
    exact max_le (h a) ih

variable {H : HF}

theorem exists_max_chart {R : Set (Ideal (Trunc H))} (hr : R.Nonempty) (hy : R ⊆ Y H) :
    ∃ u, idealDim H R = affineDim (chart H R u) := by
  obtain ⟨n,hn⟩ := idealDim_eq_nat hr hy
  have hu (u : Marks H) : affineDim (chart H R u) ≤ idealDim H R :=
    le_iSup (fun v ↦ affineDim (chart H R v)) u
  suffices h : ∃ u, natDim n ≤ affineDim (chart H R u) by
    obtain ⟨u,h⟩ := h
    exact ⟨u,le_antisymm (hn.le.trans h) (hu u)⟩
  cases n with
  | zero =>
    obtain ⟨J,hJ⟩ := hr
    obtain ⟨u,z,hz⟩ := exists_chart hJ (hy hJ)
    exact ⟨u,(affineDim_singleton z).ge.trans
      (affineDim_mono (Set.singleton_subset_iff.mpr hz))⟩
  | succ n =>
    have ht : natDim n < idealDim H R := by
      rw [hn, lt_iff_not_ge, natDim_le_natDim]
      omega
    obtain ⟨u,hu'⟩ := lt_iSup_iff.mp ht
    obtain ⟨m,hm⟩ := dim_eq_nat_of_bounds
      ((natDim_le_natDim.mpr (Nat.zero_le n)).trans hu'.le) ((hu u).trans hn.le)
    refine ⟨u, ?_⟩
    rw [hm, natDim_le_natDim]
    rw [hm, lt_iff_not_ge, natDim_le_natDim] at hu'
    omega

theorem transportShift (H : HF) : TransportShift H := by
  intro S hs hi
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S
    simp [ShiftOn, lawDim]
  let R := idealCounterpart H S
  have hr : R.Nonempty := by
    obtain ⟨β,hβ⟩ := hne
    obtain ⟨J,hJ⟩ := exists_presents_of_mem_X (hs hβ)
    exact ⟨J,β,hβ,hJ⟩
  have hy : R ⊆ Y H := by
    rintro J ⟨β,_,hp⟩
    exact hp.2.1
  let l := natDim (Fintype.card (GeneratorIndex H))
  let r := natDim (Fintype.card (FrameIndex H))
  have hc (u : Marks H) :
      affineDim (Set.range (Marked.left (S := S) (u := u))) =
        affineDim (chart H R u) + r :=
    (Marked.change S u).trans (Marked.right_dim hi u)
  have he : lawDim S + l = idealDim H R + r := by
    apply le_antisymm
    · unfold l
      rw [← Marked.left_union_dim hs]
      apply affineDim_iUnion_le
      intro w
      rw [hc]
      exact add_le_add_right (le_iSup (fun u ↦ affineDim (chart H R u)) _) _
    · obtain ⟨u,hu⟩ := exists_max_chart hr hy
      rw [hu, ← hc]
      unfold lawDim l
      rw [← affineDim_product (κ := GeneratorIndex H)]
      apply affineDim_mono
      rintro _ ⟨m,rfl⟩
      exact m.left_mem
  obtain ⟨a,ha⟩ := lawDim_eq_nat hne
  obtain ⟨b,hb⟩ := idealDim_eq_nat hr hy
  change lawDim S + natDim (embDim H * radicalDim H) =
    idealDim H R + natDim (radicalDim H ^ 2)
  unfold l r at he
  rw [ha, hb, ← natDim_add, ← natDim_add] at he ⊢
  have h := natDim_injective he
  simp only [GeneratorIndex, FrameIndex, QuotIndex, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option, add_mul, one_mul] at h
  rw [pow_two]
  exact congrArg natDim (by omega)

theorem orbitShift (H : HF) : OrbitShift H := (transportShift H).orbit

theorem unionShift (H : HF) : UnionShift H := (transportShift H).union

theorem presentationThresholds (H : HF) (r : ℕ) :
    ModalityAtLeast H r ↔ PresentationAtLeast H r := (transportShift H).thresholds r

end HilbertModality
