import HilbertModality.FiniteTransport

/-! Uniqueness of normalized quotient coordinates and the square-zero comparison. -/

noncomputable section
namespace HilbertModality

variable {H : HF} {J : Ideal (Trunc H)}

/-- Normalization on the marked vectors determines the quotient map uniquely. -/
theorem normalized_map_unique {u : Marks H}
    {q q' : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)}
    (hq : ∀ i, q (u i) = basisVector i) (hk : ∀ a, q a = 0 ↔ a ∈ J)
    (hq' : ∀ i, q' (u i) = basisVector i) (hk' : ∀ a, q' a = 0 ↔ a ∈ J) :
    q = q' := by
  have expand (v : Vec (radicalDim H + 1)) : ∑ i, v i • basisVector i = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (QuotIndex H)).sum_repr v
  apply LinearMap.ext
  intro a
  have h : a - ∑ i, q a i • u i ∈ J := by
    rw [← hk, map_sub, map_sum]
    simp only [map_smul, hq, expand, sub_self]
  have h' := (hk' _).mpr h
  rw [map_sub, map_sum] at h'
  symm; simpa only [map_smul, hq', expand, sub_eq_zero] using h'

theorem chart_singleton_subsingleton (H : HF) (J : Ideal (Trunc H)) (u : Marks H) :
    (chart H {J} u).Subsingleton := by
  rintro x ⟨K, hK, q, hq, hk, hx⟩ y ⟨L, hL, q', hq', hk', hy⟩
  obtain rfl := Set.mem_singleton_iff.mp hK
  obtain rfl := Set.mem_singleton_iff.mp hL
  obtain rfl := normalized_map_unique hq hk hq' hk'
  funext ⟨w,i⟩
  exact (hx w i).trans (hy w i).symm

theorem idealDim_singleton (h : J ∈ Y H) : idealDim H {J} = natDim 0 := by
  obtain ⟨n, hn⟩ := idealDim_eq_nat (Set.singleton_nonempty _) (Set.singleton_subset_iff.mpr h)
  refine le_antisymm (iSup_le (fun u ↦ ?_)) ((natDim_le_natDim.mpr (Nat.zero_le n)).trans hn.ge)
  exact affineDim_le_zero_of_finite (chart_singleton_subsingleton H J u).finite

private theorem shape_of_degree_one (hw : wellFormed H = true) (he : lastDegree H = 1) :
    ∃ n, 1 ≤ n ∧ H = [1, n] := by
  match H with
  | [] | [_] => simp [lastDegree] at he
  | [a, b] =>
    have h : a = 1 ∧ 0 < b := by simpa [wellFormed] using hw
    exact ⟨b, h.2, by rw [h.1]⟩
  | _ :: _ :: _ :: _ =>
    simp only [lastDegree, List.length_cons] at he
    omega

theorem finiteLawOrbits_of_degree_one (hw : wellFormed H = true) (he : lastDegree H = 1) :
    FiniteLawOrbits H := by
  obtain ⟨n, hn, rfl⟩ := shape_of_degree_one hw he
  exact (finitelyManyClasses_iff_finiteLawOrbits _).mp (squareZero_realizable_finite hn).2

theorem orbitShift_of_degree_one (he : lastDegree H = 1) : OrbitShift H := by
  intro β J hp
  obtain ⟨n, hn, rfl⟩ := shape_of_degree_one hp.1.1 he
  have hβ : lawOrbit β = {β} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (lawOrbit_refl β))
    have h0 : β = 0 := (X_squareZero hn).le hp.1
    exact (lawOrbit_subset_X hp.1).trans (by rw [X_squareZero hn, h0])
  have hj : idealOrbit [1,n] J = {J} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (idealOrbit_refl _ _))
    have hz : plusIdeal [1,n] ^ 2 = ⊥ := plusIdeal_nilpotent _
    have h0 (K) (hk : K ∈ Y [1,n]) : K = ⊥ := eq_bot_iff.mpr (hk.2.1.trans hz.le)
    exact fun K hk ↦ Set.mem_singleton_iff.mpr
      ((h0 K (idealOrbit_subset_Y hp.2.1 hk)).trans (h0 J hp.2.1).symm)
  rw [hβ, hj, idealDim_singleton hp.2.1, lawDim, Set.image_singleton, affineDim_singleton]
  simp [embDim, radicalDim, coeff, sq]

/-- All presentation comparisons for positive socle degree one. -/
theorem presentation_of_degree_one (hw : wellFormed H = true) (he : lastDegree H = 1) :
    LawRealization H ∧ OrbitCorrespondence H ∧ OrbitShift H ∧ UnionShift H ∧
      (∀ r, ModalityAtLeast H r ↔ PresentationAtLeast H r) ∧
      (∀ r, ModalityAtLeast H r ↔ FamilyAtLeast H r) := by
  have hf := finiteLawOrbits_of_degree_one hw he
  have ho := orbitShift_of_degree_one he
  exact ⟨lawRealization H, orbitCorrespondence H, ho, hf.union ho,
    hf.presentation_thresholds, hf.family_thresholds⟩

/-- The remaining dimensions are needed only for realizable functions with
socle degree at least two, and positive thresholds only for infinite moduli. -/
theorem presentation_reduction_ge_two :
    PresentationStatement ↔
      ∀ H, Realizable H → 2 ≤ lastDegree H → OrbitShift H ∧
        (¬ FinitelyManyClasses H → UnionShift H ∧
          (∀ r, ModalityAtLeast H (r + 1) ↔ PresentationAtLeast H (r + 1)) ∧
          (∀ r, ModalityAtLeast H (r + 1) ↔ FamilyAtLeast H (r + 1))) := by
  rw [presentation_reduction]
  constructor
  · exact fun h H hr he ↦ h H hr (by omega)
  · intro h H hr he
    rcases he.eq_or_lt with h1 | h2
    · have hf := finiteLawOrbits_of_degree_one hr.choose_spec.1 h1.symm
      exact ⟨orbitShift_of_degree_one h1.symm, fun hn ↦
        (hn ((finitelyManyClasses_iff_finiteLawOrbits _).mpr hf)).elim⟩
    · exact h H hr h2

end HilbertModality
