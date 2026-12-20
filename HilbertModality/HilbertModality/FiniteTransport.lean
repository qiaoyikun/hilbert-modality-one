import HilbertModality.Transport

/-!
# Presentation and family thresholds for a finite set of isomorphism classes

The empty locus is allowed. In the finite case the two threshold comparisons
do not require a dimension formula for individual orbits. Such a formula
does suffice for the dimension of every invariant union.
-/

noncomputable section
namespace HilbertModality
variable {H : HF}

@[simp] theorem idealDim_empty (H : HF) : idealDim H ∅ = ⊥ := by
  simp [idealDim, chart, Set.setOf_false]

theorem idealDim_union (S T : Set (Ideal (Trunc H))) :
    idealDim H (S ∪ T) = max (idealDim H S) (idealDim H T) := by
  refine le_antisymm ?_ (max_le (idealDim_mono Set.subset_union_left)
    (idealDim_mono Set.subset_union_right))
  apply iSup_le
  intro u
  have he : chart H (S ∪ T) u = chart H S u ∪ chart H T u := by
    ext z
    constructor
    · rintro ⟨J, hj | hj, hz⟩
      · exact Or.inl ⟨J, hj, hz⟩
      · exact Or.inr ⟨J, hj, hz⟩
    · rintro (⟨J, hj, hz⟩ | ⟨J, hj, hz⟩)
      · exact ⟨J, Or.inl hj, hz⟩
      · exact ⟨J, Or.inr hj, hz⟩
  rw [he, affineDim_union]
  exact max_le_max (le_iSup (fun v ↦ affineDim (chart H S v)) u)
    (le_iSup (fun v ↦ affineDim (chart H T v)) u)

theorem idealCounterpart_union (S T : Set (Law (radicalDim H))) :
    idealCounterpart H (S ∪ T) = idealCounterpart H S ∪ idealCounterpart H T := by
  ext J
  constructor
  · rintro ⟨β, hβ | hβ, hp⟩
    · exact Or.inl ⟨β, hβ, hp⟩
    · exact Or.inr ⟨β, hβ, hp⟩
  · rintro (⟨β, hβ, hp⟩ | ⟨β, hβ, hp⟩)
    · exact ⟨β, Or.inl hβ, hp⟩
    · exact ⟨β, Or.inr hβ, hp⟩

@[simp] theorem idealCounterpart_empty (H : HF) : idealCounterpart H ∅ = ∅ := by
  ext
  simp [idealCounterpart]

theorem ShiftOn.union {S T : Set (Law (radicalDim H))} (hS : ShiftOn H S)
    (hT : ShiftOn H T) : ShiftOn H (S ∪ T) := by
  unfold ShiftOn at *
  rw [lawDim_union, idealCounterpart_union, idealDim_union, ← max_add_add_right,
    ← max_add_add_right, hS, hT]

theorem OrbitShift.finite_union (ho : OrbitShift H)
    {R : Set (Law (radicalDim H))} (hf : R.Finite) (hr : R ⊆ X H) :
    ShiftOn H (⋃ β ∈ R, lawOrbit β) := by
  induction R, hf using Set.Finite.induction_on with
  | empty => simp [ShiftOn, lawDim]
  | @insert β R _ _ ih =>
    rw [Set.biUnion_insert]
    refine ShiftOn.union ?_ (ih (fun _ h ↦ hr (Set.mem_insert_of_mem _ h)))
    obtain ⟨J, hp⟩ := exists_presents_of_mem_X (hr (Set.mem_insert β R))
    rw [ShiftOn, idealCounterpart_orbit hp]
    exact ho _ _ hp

theorem FiniteLawOrbits.restrict (h : FiniteLawOrbits H) {S : Set (Law (radicalDim H))}
    (hs : S ⊆ X H) (hi : ∀ β ∈ S, lawOrbit β ⊆ S) :
    ∃ R : Set (Law (radicalDim H)), R.Finite ∧ R ⊆ S ∧ S = ⋃ β ∈ R, lawOrbit β := by
  obtain ⟨R, hr, _, hc⟩ := h
  refine ⟨R ∩ S, hr.inter_of_left _, Set.inter_subset_right, ?_⟩
  ext β
  constructor
  · intro hβ
    obtain ⟨γ, hγ, hβγ⟩ := hc β (hs hβ)
    exact Set.mem_biUnion ⟨hγ, hi β hβ (lawOrbit_symm hβγ)⟩ hβγ
  · intro hβ
    obtain ⟨γ, hγ, hβγ⟩ := Set.mem_iUnion₂.mp hβ
    exact hi γ hγ.2 hβγ

theorem FiniteLawOrbits.transport (hf : FiniteLawOrbits H) (ho : OrbitShift H) :
    TransportShift H := by
  intro S hs hi
  obtain ⟨R, hr, hrs, he⟩ := hf.restrict hs hi
  rw [he]
  exact ho.finite_union hr (hrs.trans hs)

theorem FiniteLawOrbits.union (hf : FiniteLawOrbits H) (ho : OrbitShift H) :
    UnionShift H := (hf.transport ho).union

private theorem counterpart_bound {R : Set (Law (radicalDim H))}
    (hf : R.Finite) {j : ℕ}
    (h : ∀ β ∈ R, ∃ J ∈ Ystratum H j, Presents H β J) :
    idealDim H (idealCounterpart H (⋃ β ∈ R, lawOrbit β)) ≤ natDim j := by
  induction R, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert β R _ _ ih =>
    obtain ⟨J, hj, hp⟩ := h β (Set.mem_insert β R)
    rw [Set.biUnion_insert, idealCounterpart_union, idealDim_union,
      idealCounterpart_orbit hp]
    exact max_le hj.2.le (ih (fun γ hγ ↦ h γ (Set.mem_insert_of_mem _ hγ)))

theorem FiniteLawOrbits.ideal_stratum_le (hf : FiniteLawOrbits H) (j : ℕ) :
    idealDim H (Ystratum H j) ≤ natDim j := by
  let S := {β | ∃ J ∈ Ystratum H j, Presents H β J}
  have hs : S ⊆ X H := by
    rintro β ⟨J, _, hp⟩
    exact hp.1
  have hi : ∀ β ∈ S, lawOrbit β ⊆ S := by
    rintro β ⟨J, hj, hp⟩ γ hγ
    obtain ⟨K, hk⟩ := exists_presents_of_mem_X (lawOrbit_subset_X hp.1 hγ)
    exact ⟨K, idealOrbit_subset_stratum hj ((presents_orbit_iff hp hk).mp hγ), hk⟩
  obtain ⟨R, hr, hrs, he⟩ := hf.restrict hs hi
  have hsub : Ystratum H j ⊆ idealCounterpart H S := by
    intro J hj
    obtain ⟨β, hp⟩ := exists_presents_of_mem_Y hj.1
    exact ⟨β, ⟨J, hj, hp⟩, hp⟩
  rw [he] at hsub
  exact (idealDim_mono hsub).trans (counterpart_bound hr (fun _ h ↦ hrs h))

theorem FiniteLawOrbits.presentation_thresholds (hf : FiniteLawOrbits H) (r : ℕ) :
    ModalityAtLeast H r ↔ PresentationAtLeast H r := by
  cases r with
  | zero => rw [modalityAtLeast_zero_iff, presentationAtLeast_zero_iff]
  | succ r =>
    refine iff_of_false (fun h ↦ hf.not_one (modalityAtLeast_mono (Nat.succ_pos r) h)) ?_
    rintro ⟨j, _, hj⟩
    have := natDim_le_natDim.mp (hj.trans (hf.ideal_stratum_le j))
    omega

theorem FiniteLawOrbits.finite_parameters (hf : FiniteLawOrbits H)
    {m : ℕ} {P : Set (Vec m)} {f : Vec m → Law (radicalDim H)} (h : LawFamily H P f) :
    P.Finite := by
  obtain ⟨R, hr, hs, hc⟩ := hf
  refine (hr.biUnion (fun β hβ ↦ h.2.2.2 β (hs hβ))).subset ?_
  intro x hx
  obtain ⟨β, hβ, hb⟩ := hc (f x) (h.2.1 x hx)
  exact Set.mem_biUnion hβ ⟨hx, hb⟩

theorem affineDim_le_zero_of_finite {ι : Type} {P : Set (ι → ℂ)} (hp : P.Finite) :
    affineDim P ≤ natDim 0 := by
  induction P, hp using Set.Finite.induction_on with
  | empty => simp
  | @insert x P _ _ ih =>
    rw [Set.insert_eq, affineDim_union, affineDim_singleton]
    exact max_le le_rfl ih

theorem FiniteLawOrbits.family_thresholds (hf : FiniteLawOrbits H) (r : ℕ) :
    ModalityAtLeast H r ↔ FamilyAtLeast H r := by
  cases r with
  | zero => rw [modalityAtLeast_zero_iff, familyAtLeast_zero_iff]
  | succ r =>
    refine iff_of_false (fun h ↦ hf.not_one (modalityAtLeast_mono (Nat.succ_pos r) h)) ?_
    rintro ⟨m, P, f, h, hd⟩
    have := natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite (hf.finite_parameters h)))
    omega

/-- For finite or empty sets of isomorphism classes only the individual
orbit identity is needed. It is vacuous in the empty case. -/
theorem presentation_reduction :
    PresentationStatement ↔
      ∀ H, Realizable H → 1 ≤ lastDegree H → OrbitShift H ∧
        (¬ FinitelyManyClasses H → UnionShift H ∧
          (∀ r, ModalityAtLeast H (r + 1) ↔ PresentationAtLeast H (r + 1)) ∧
          (∀ r, ModalityAtLeast H (r + 1) ↔ FamilyAtLeast H (r + 1))) := by
  constructor
  · intro h H hr he
    obtain ⟨_, ho, hu, hi, hf⟩ := (h H hr.choose_spec.1).2 he
    exact ⟨ho, fun _ ↦ ⟨hu, fun r ↦ hi _, fun r ↦ hf _⟩⟩
  · intro h H _
    refine ⟨lawRealization H, fun he ↦ ⟨orbitCorrespondence H, ?_⟩⟩
    have ho : OrbitShift H := fun β J hp ↦
      (h H ((realizable_iff_nonempty_X H).mpr ⟨β, hp.1⟩) he).1 β J hp
    by_cases hf : FinitelyManyClasses H
    · have hf' := (finitelyManyClasses_iff_finiteLawOrbits H).mp hf
      exact ⟨ho, hf'.union ho, hf'.presentation_thresholds, hf'.family_thresholds⟩
    · have hr : Realizable H := by
        by_contra hh
        exact hf ⟨0, Fin.elim0, fun i ↦ i.elim0, fun A hA ↦ (hh ⟨A, hA⟩).elim⟩
      obtain ⟨hu, hi, hf'⟩ := (h H hr he).2 hf
      refine ⟨ho, hu, ?_, ?_⟩
      · rintro (_ | r)
        · rw [modalityAtLeast_zero_iff, presentationAtLeast_zero_iff]
        · exact hi r
      · rintro (_ | r)
        · rw [modalityAtLeast_zero_iff, familyAtLeast_zero_iff]
        · exact hf' r

end HilbertModality
