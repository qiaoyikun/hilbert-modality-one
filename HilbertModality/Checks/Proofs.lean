import HilbertModality

/-!
The examples require terms of the original types. The axiom reports below
inspect the proofs themselves, including the complete classification and all five targets.
-/
open HilbertModality

example : AdmissibilityStatement := admissibilityStatement
example : FinitenessCriterion := finitenessCriterion
example : PresentationStatement := presentationStatement
example (H : HF) : TransportShift H := transportShift H
example (H : HF) (r : ℕ) : ModalityAtLeast H r ↔ FamilyAtLeast H r := familyThresholds H r
example (H : HF) (r : ℕ) : ModalityAtLeast H r ↔ PresentationAtLeast H r :=
  presentationThresholds H r
example : ModalityAtLeast [1,3,3] 1 := quadratic_lower (by decide) (by decide) (by decide) (by decide)
example : ModalityAtLeast [1,5,2] 2 := quadratic_lower (by decide) (by decide) (by decide) (by decide)
example : ModalityAtLeast [1,4,3] 6 := quadratic_lower (by decide) (by decide) (by decide) (by decide)
example : FiveStatements ↔ ClassificationStatement := fiveStatements_iff_classification
example : FiveStatements ↔ GeometricBounds := fiveStatements_iff_geometricBounds
example (H : HF) : LawRealization H := lawRealization H
example (H : HF) : OrbitCorrespondence H := orbitCorrespondence H
example : ModalityExactly [1,2,1] 0 := oneOutput_modality (by decide)
example : FamilyAtLeast [1,4,2] 1 := familyAtLeast_142
example : ModalityAtLeast [1,4,2] 1 := modalityAtLeast_142
example : ClassificationStatement → ExactTwoStatement :=
  ClassificationStatement.exactTwoStatement
example : FiveStatements ↔ PresentationRemainder ∧ ClassificationRemainder := fiveStatements_iff

namespace HilbertModality.Verification

/-- The finite-union clause of Proposition 2.7, for any orbit dimension. -/
theorem stratum_finite_of_zero (H : HF) (ha : Admissible H) (h : ModalityExactly H 0) (j : ℕ) :
    ∃ S : Set (Law (radicalDim H)), S.Finite ∧ S ⊆ Xstratum H j ∧
      Xstratum H j = ⋃ β ∈ S, lawOrbit β :=
  ((finitelyManyClasses_iff_finiteLawOrbits H).mp ((finitenessCriterion H ha).mp h)).restrict
    (fun _ hβ ↦ hβ.1) (fun _ hβ ↦ lawOrbit_subset_stratum hβ)

/-- Proposition 2.13 on every nonempty stratum, with both field derivations explicit. -/
theorem stratum_le_of_lifting (H : HF)
    (h : ∀ β ∈ X H, ∀ D E : ℂ →+ ℂ, Infinitesimal.Leibniz D → Infinitesimal.Leibniz E →
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ Nonempty (Infinitesimal.Velocity β (a • D + b • E)))
    (j : ℕ) (hj : (Xstratum H j).Nonempty) :
    lawDim (Xstratum H j) ≤ natDim (j+1) := by
  obtain ⟨n, hn⟩ := lawDim_eq_nat hj
  rw [hn, natDim_le_natDim]
  by_contra! hlt
  apply Infinitesimal.upper (H := H) h
  refine ⟨j, hj, ?_⟩
  rw [hn, natDim_le_natDim]
  omega

#print axioms stratum_finite_of_zero
#print axioms stratum_le_of_lifting

end HilbertModality.Verification

#print axioms Infinitesimal.upper
#print axioms Infinitesimal.intrinsic
#print axioms Infinitesimal.fromLaw
#print axioms modalityAtMost_of_polynomial_tables

#print PresentationRemainder
#print ClassificationRemainder
#print OffListBound

#print axioms admissibilityStatement
#print axioms finitenessCriterion
#print axioms admissible_iff_realizable
#print axioms Lex.raise_split
#print axioms modality_zero_iff
#print axioms lawRealization
#print axioms orbitCorrespondence
#print axioms presentation_of_degree_one
#print axioms FiniteLawOrbits.presentation_thresholds
#print axioms FiniteLawOrbits.family_thresholds
#print axioms presentation_of_transport
#print axioms field_modality
#print axioms squareZero_modality
#print axioms oneOutput_modality
#print axioms f1_modality
#print axioms f2_modality
#print axioms f3_modality
#print axioms oneRelation_modality
#print axioms twoClassesPossible
#print axioms template_realizations
#print axioms finite_one_disjoint
#print axioms boundary_classification
#print axioms pencil_family
#print axioms familyAtLeast_142
#print axioms modalityAtLeast_142
#print axioms infinitelyManyClasses_142
#print axioms narrow_off_lists_iff
#print axioms ClassificationStatement.exactTwoStatement
#print axioms classification_reduction
#print axioms presentation_remainder_iff
#print axioms fiveStatements_iff

#print axioms transportShift
#print axioms presentationThresholds
#print axioms Fibers.decomposition
#print axioms Fibers.transversal
#print axioms familyThresholds
#print axioms presentationStatement
#print axioms modalityAtMost_of_cover
#print axioms modalityAtMost_of_polynomial_cover
#print axioms quadratic_lower
#print axioms quadratic_off_lists
#print axioms pencil_lower
#print axioms finite_quadratic_iff
#print axioms finite_quadratic_necessary
#print axioms quadratic_modality_at_most_one_necessary
#print axioms fiveStatements_iff_classification
#print axioms fiveStatements_iff_geometricBounds

example : ClassificationStatement ↔ ResidualBounds := classification_iff_residual

example : ModalityAtLeast [1,2,3,4,1] 1 :=
  lastLayer_lower (by unfold Admissible; decide) (by decide)

example : ModalityAtLeast [1,3,6,1] 1 :=
  lastLayer_lower (by unfold Admissible; decide) (by decide)

example : ModalityAtLeast [1,3,6,2] 8 :=
  lastLayer_lower (by unfold Admissible; decide) (by decide)

example : ModalityAtLeast [1,4,6,2] 8 :=
  modality_mono_embedding (n := 3)
    (lastLayer_lower (by unfold Admissible; decide) (by decide)) (by decide)

-- The top has maximal growth, so the last-layer bound alone gives zero.
example : lastLayerBound [1,5,10,20] = 0 := by decide
example : ModalityAtLeast [1,5,10,20] 3 := by
  apply extra_lower (n := 4) (k := 1) (L := [10]) (q := 20)
  · unfold Admissible
    decide
  · decide
  · exact fun _ ha ↦ LargeEmbedding.strict_two ha
  · decide

example : ModalityAtLeast [1,4,10,19] 2 := by
  apply lower_of_large_capacity
  · unfold Admissible
    decide
  all_goals decide

#print axioms Admissible.lastLayer
#print axioms modality_mono_embedding
#print axioms extra_lower
#print axioms LargeEmbedding.full_extension
#print axioms full_penultimate_classification
#print axioms classification_iff_residual

#print axioms cubic_proper_classification
#print axioms cubic_triangular
#print ResidualOffList
#print ResidualBounds

#print axioms full_penultimate_lower
#print KnownLowerRange

-- The endpoint cases in two and three variables include one-list functions.
example : ModalityAtLeast [1,2,3,2] 1 :=
  (full_penultimate_lower (H := [1,2,3,2]) (by unfold Admissible; decide) (by decide)
    (by unfold FullPenultimate; decide) (by unfold FiniteTemplate; decide)).1

example : ModalityAtLeast [1,3,6,9] 1 :=
  (full_penultimate_lower (H := [1,3,6,9]) (by unfold Admissible; decide) (by decide)
    (by unfold FullPenultimate; decide) (by unfold FiniteTemplate; decide)).1

-- Ternary quadrics, F4 through F6, both bounds in row A and the reduction to RemainingBounds.
example : FinitelyManyClasses [1,3,2] := finite_132
example : FinitelyManyClasses [1,3,4] := finite_134
example {H : HF} (hf : f4 H = true) : ModalityExactly H 0 := f4_modality hf
example : FinitelyManyClasses [1,2,2,2,1,1,1,1] := f4_finite (by decide)
example : ModalityAtMost [1,2,2,2,1,1,1] 1 := rowA_upper (by decide)
example {H : HF} (h : rowA H = true) : ModalityExactly H 1 := rowA_modality h
example : ModalityExactly [1,2,2,2,1,1] 1 := rowA_modality (by decide)
example : ModalityExactly [1,2,2,2,1,1,1] 1 := rowA_modality (by decide)
example : ModalityAtLeast (narrow 5 7) 1 := narrow_lower_of_binary (by decide) (by decide) (by decide)
example {H : HF} (h : f5 H = true) : ModalityExactly H 0 := f5_modality h
example : FinitelyManyClasses [1,2,3,1] := f5_finite (by decide)
example : FinitelyManyClasses [1,2,3,1,1,1,1] := f5_finite (by decide)
example {H : HF} (h : f6 H = true) : ModalityExactly H 0 := f6_modality h
example : FinitelyManyClasses [1,2,3,4,1,1] := f6_finite (by decide)
example : FinitelyManyClasses [1,2,3,4,1,1,1,1,1] := f6_finite (by decide)
example : ResidualBounds ↔ RemainingBounds := residualBounds_iff_remaining
example : ClassificationStatement ↔ RemainingBounds := classification_iff_remaining
#print axioms finite_132
#print axioms finite_134
#print axioms quadratic_finite_iff
#print axioms f4_modality
#print axioms f5_modality
#print axioms f6_modality
#print axioms rowA_upper
#print axioms rowA_lower
#print axioms rowA_modality
#print axioms Binary.dichotomy
#print axioms narrow_lower_of_binary
#print axioms residualBounds_iff_remaining
#print axioms classification_iff_remaining

example : FinitelyManyClasses [1,3,5,7] := finite_1357
example : ModalityExactly [1,3,5,7] 0 := modality_1357
example : ModalityExactly [1,3,6,1,1] 0 := f12_modality (by decide)
example (s : ℕ) (hs : 2 ≤ s) : ModalityExactly ([1,3,6] ++ block 1 s) 0 :=
  modality_136_tail s hs
example : ResidualBounds ↔ ReducedBounds := residualBounds_iff_reduced
example : ClassificationStatement ↔ ReducedBounds := classification_iff_reduced
#print axioms finite_1357
#print axioms f11_modality
#print axioms f12_modality
#print axioms modality_136_tail
#print axioms finite_except_middle
#print axioms residualBounds_iff_reduced
#print axioms classification_iff_reduced

-- All lengths in the four middle rows, including the degenerate endpoints.
example (s : ℕ) (h : s = 2 ∨ 4 ≤ s) : ModalityExactly ([1,2,3,2] ++ block 1 s) 0 :=
  modality_1232_tail s h
example (u : ℕ) (hl : 1 ≤ u) (hu : u ≤ 3) : ModalityExactly ([1,2,3] ++ block 3 u) 0 :=
  modality_123_plateau u hl hu
example (s : ℕ) : ModalityExactly ([1,3,2] ++ block 1 s) 0 := modality_132_tail s
example (t : ℕ) (ht : 2 ≤ t) (hm : t % 3 ≠ 1) : ModalityExactly ([1,3] ++ block 2 t) 0 :=
  modality_13_plateau t ht hm
example : f7 [1,2,3,2,1,1,1] = false := by decide
example : f8 [1,2,3,3,3,3,3] = false := by decide
example : f10 [1,3,2,2,2,2] = false := by decide
example {H : HF} (h : FiniteTemplate H) : FinitelyManyClasses H := h.finite
example {H : HF} (h : FiniteTemplate H) : ModalityExactly H 0 := h.modality
example : ResidualBounds ↔ PositiveBounds := residualBounds_iff_positive
example : ClassificationStatement ↔ PositiveBounds := classification_iff_positive

#print axioms f7_modality
#print axioms f8_modality
#print axioms f9_modality
#print axioms f10_modality
#print axioms FiniteTemplate.finite
#print axioms FiniteTemplate.modality
#print axioms residual_finite
#print axioms residualBounds_iff_positive
#print axioms classification_iff_positive

-- Pure plateaux of twos. At t = 1 the ternary result is F9, despite the residue.
example (t : ℕ) (ht : 1 ≤ t) :
    ModalityExactly ([1,3] ++ block 2 t) (if 2 ≤ t ∧ t%3 = 1 then 1 else 0) :=
  modality_13_twos t ht
example (t : ℕ) (ht : 1 ≤ t) :
    FinitelyManyClasses ([1,3] ++ block 2 t) ↔ t = 1 ∨ t%3 ≠ 1 :=
  finite_13_twos_iff t ht
example : ModalityExactly [1,3,2] 0 := modality_13_twos 1 (by decide)
example : ModalityExactly [1,3,2,2,2,2] 1 := modality_13_resonant 4 (by decide) rfl
example : ModalityExactly (narrow 8 0) 1 := modality_13_resonant 7 (by decide) rfl
example (n t : ℕ) (hn : 3 ≤ n) (ht : 1 ≤ t) :
    ModalityAtLeast ([1,n] ++ block 2 t) (n-3) := plateau_lower hn ht
example : ModalityAtLeast [1,4,2,2] 1 := plateau_four_lower (t := 2) (by decide)
example : ModalityAtLeast [1,5,2,2] 2 := plateau_off_lower (n := 5) (t := 2) (by decide) (by decide)
example : ModalityAtLeast ([1,8] ++ block 2 12) 5 :=
  plateau_lower (n := 8) (t := 12) (by decide) (by decide)
example : ResidualBounds ↔ PlateauBounds := residualBounds_iff_plateau
example : ClassificationStatement ↔ PlateauBounds := classification_iff_plateau

#print axioms Resonance.invariant
#print axioms Ternary.Ten.upper
#print axioms modality_13_resonant
#print axioms modality_13_twos
#print axioms finite_13_twos_iff
#print axioms Axes.bound
#print axioms plateau_lower
#print axioms residualBounds_iff_plateau
#print axioms classification_iff_plateau

example (H : HF) (ha : Admissible H) (hc : coeff H 2 ≤ 2) :
    FinitelyManyClasses H ↔ FiniteTemplate H := low_second_finite_iff ha hc
example : ModalityAtLeast [1,3,2,2,1] 1 := Drop.lower (k := 3) (s := 1) (by decide) (by decide)
example : ModalityAtLeast (narrow 4 15) 1 := Drop.lower (by decide) (by decide)
example : ModalityAtLeast [1,4,2,1] 1 := FlagPencil.lower (s := 1) (by decide)
example : ModalityAtLeast [1,4,2,1,1,1,1] 1 := FlagPencil.lower (s := 4) (by decide)
example : ModalityAtLeast [1,4,6,10] 1 :=
  ternary_full_extension (L := [6]) (q := 10) (by decide) (by decide)
example : ModalityAtLeast [1,3,3,1] 1 := CubicForm.positive (by decide) (by decide) (by decide)
example : ModalityAtLeast [1,4,3,1] 1 := CubicForm.positive (by decide) (by decide) (by decide)
example : ModalityAtLeast [1,4,7,1] 4 := CubicForm.lower (by decide) (by decide) (by decide)
  (by decide)
example (H : HF) (ha : Admissible H) (hl : H.sum ≤ 8) :
    FinitelyManyClasses H ↔ FiniteTemplate H := length_eight_finite_iff ha hl
example : IntrinsicFiniteClassification ↔ RemainingInfinitude :=
  intrinsicFiniteClassification_iff_remainingInfinitude
example : FiniteClassification ↔ RemainingInfinitude :=
  finiteClassification_iff_remainingInfinitude

#print axioms Drop.invariant
#print axioms Drop.lower
#print axioms FlagPencil.lower
#print axioms low_second_finite_iff
#print axioms single_extra_lower
#print axioms ternary_full_extension
#print axioms CubicForm.lower
#print axioms cubic_scalar_finite_iff
#print axioms length_eight_finite_iff
#print axioms intrinsicFiniteClassification_iff_remainingInfinitude
#print axioms finiteClassification_iff_remainingInfinitude

example {H : HF} (ha : Admissible H) (hl : H.sum ≤ 9) :
    FinitelyManyClasses H ↔ FiniteTemplate H := length_nine_finite_iff ha hl
example : RemainingInfinitude := remainingInfinitude
example : IntrinsicFiniteClassification := intrinsicFiniteClassification
example : FiniteClassification := finiteClassification
example {H : HF} (ha : Admissible H) :
    Finite (IsomorphismClasses H) ↔ FiniteTemplate H := finite_isomorphism_classes ha
example {H : HF} (ha : Admissible H) :
    Infinite (IsomorphismClasses H) ↔ ¬ FiniteTemplate H := infinite_isomorphism_classes ha
example {H : HF} (ha : Admissible H) (hf : ¬ FiniteTemplate H) :
    ∃ A : ℕ → LocalModel, (∀ n, HasHilbert (A n) H) ∧
      Pairwise (fun i j ↦ ¬ Isomorphic (A i) (A j)) := pairwise_nonisomorphic ha hf
example {H : HF} (h : OneTemplate H) : ModalityAtLeast H 1 := h.lower
example : ResidualBounds ↔ HigherModalityBounds := residualBounds_iff_higher
example : ClassificationStatement ↔ HigherModalityBounds := classification_iff_higher

-- The exceptional scalar tail between two finite ones, and the cutoff for F8.
example : Finite (IsomorphismClasses [1,2,3,2,1,1]) :=
  (finite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,2,3,2,1,1,1]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Finite (IsomorphismClasses [1,2,3,2,1,1,1,1]) :=
  (finite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Finite (IsomorphismClasses [1,2,3,3,3,3]) :=
  (finite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,2,3,3,3,3,3]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)

-- The ternary endpoint in F11 and its extension by an extra generator.
example : Finite (IsomorphismClasses [1,3,5,7]) :=
  (finite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,4,5,7]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)

-- The two sides of e = 2t - 2 for t = 4, followed by a drop from three to two.
example : Infinite (IsomorphismClasses [1,2,3,2,2,1,1]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,2,3,2,2,1,1,1]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,2,3,3,3,2,1]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)

-- Ternary cases with three, four and five quadrics, and the scalar tail of F12.
example : Infinite (IsomorphismClasses [1,3,3,2]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,3,4,5,3]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,3,5,7,3]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Infinite (IsomorphismClasses [1,3,6,1]) :=
  (infinite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)
example : Finite (IsomorphismClasses [1,3,6,1,1]) :=
  (finite_isomorphism_classes (by rfl)).mpr (by unfold FiniteTemplate; decide)

example (H : HF) : FiniteTemplate H ↔ FiniteShape H := finiteTemplate_iff_shape H
example {H : HF} (ha : Admissible H) :
    Finite (IsomorphismClasses H) ↔ FiniteShape H := finite_classes_iff_shape ha
example (H : HF) :
    Nonempty (IsomorphismClasses H) ∧ Finite (IsomorphismClasses H) ↔ FiniteShape H :=
  finite_nonempty_classes_iff_shape H

-- Classifying arbitrary inputs distinguishes the empty quotient from finite, nonempty ones.
example (H : HF) : classCount H = .empty ↔ IsEmpty (IsomorphismClasses H) :=
  (classCount_correct H).1
example (H : HF) : classCount H = .finite ↔
    Nonempty (IsomorphismClasses H) ∧ Finite (IsomorphismClasses H) :=
  (classCount_correct H).2.1
example (H : HF) : classCount H = .infinite ↔ Infinite (IsomorphismClasses H) :=
  (classCount_correct H).2.2

example : classCount [] = .empty := by decide
example : classCount [1,2,4] = .empty := by decide
example : classCount [1,2,3,2,0] = .empty := by decide
example : classCount [1] = .finite := by decide
example : classCount [1,2,3,2,1,1] = .finite := by decide
example : classCount [1,2,3,2,1,1,1] = .infinite := by decide

#print axioms finiteTemplate_iff_shape
#print axioms finite_classes_iff_shape
#print axioms finite_nonempty_classes_iff_shape
#print axioms classes_nonempty_iff
#print axioms classCount_correct
#print axioms length_nine_finite_iff
#print axioms Rows.Four.lower
#print axioms Rows.ternaryInfinitude
#print axioms Rows.binaryInfinitude
#print axioms classes_finite_iff
#print axioms finite_isomorphism_classes
#print axioms infinite_isomorphism_classes
#print axioms pairwise_nonisomorphic
#print axioms modalityAtLeast_one_iff
#print axioms OneTemplate.lower
#print axioms residualBounds_iff_higher
#print axioms classification_iff_higher
#print axioms remainingInfinitude
#print axioms intrinsicFiniteClassification
#print axioms finiteClassification

-- The four bounds and their consequences have the original, unconditional types.
example : HigherModalityBounds := higherModalityBounds
example : ResidualBounds := residualBounds
example : OneClassification := oneClassification
example : RemainingCases := remainingCases
example : ThresholdClassification := thresholdClassification
example : NarrowComplement := narrowComplement
example : ClassificationStatement := classificationStatement
example : ExactTwoStatement := exactTwoStatement
example : FiveStatements := fiveStatements
example (H : HF) (h : OneTemplate H) : ModalityExactly H 1 := h.modality
example (H : HF) (ha : Admissible H) :
    ModalityAtMost H 1 ↔ FiniteTemplate H ∨ OneTemplate H := thresholdClassification H ha

-- Rows B to G, including the gap in the block of terminal twos in row C.
example : ModalityExactly [1,2,3,2,1,1,1] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,2,3,3,2,2] 1 := OneTemplate.modality (by rfl)
example : ModalityAtLeast [1,2,3,3,2,2,2] 2 :=
  remainingCases _ (by rfl) (by unfold FiniteTemplate; decide) (by unfold OneTemplate; decide)
example : ModalityExactly [1,2,3,3,2,2,2,2] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,2,3,3,2,1,1] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,2,3,4,1] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,3,2,2,1,1] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,4,2] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,4,9,16] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly [1,3,2,2,1] 2 := (exactTwoStatement 3 1 le_rfl).mpr (by decide)
example : ModalityExactly (narrow 4 2) 2 := (exactTwoStatement 4 2 (by decide)).mpr (by decide)
example : ModalityExactly (narrow 5 3) 2 := (exactTwoStatement 5 3 (by decide)).mpr (by decide)
example : ModalityAtLeast [1,5,2] 2 :=
  remainingCases _ (by rfl) (by unfold FiniteTemplate; decide) (by unfold OneTemplate; decide)

-- The paper's free indices give the same result as the executable row tests.
example (H : HF) : OneTemplate H ↔ OneShape H := oneTemplate_iff_shape H
example {H : HF} (ha : Admissible H) :
    ModalityExactly H 1 ↔ OneShape H := modality_one_iff_shape ha
example {H : HF} (ha : Admissible H) :
    ModalityAtMost H 1 ↔ FiniteShape H ∨ OneShape H := modality_at_most_one_iff_shape ha
example {H : HF} (ha : Admissible H) :
    ModalityAtLeast H 2 ↔ ¬FiniteShape H ∧ ¬OneShape H := modality_at_least_two_iff_shape ha

example (b : ℕ) (hb : 2 ≤ b) (he : b ≠ 3) :
    ModalityExactly ([1,2] ++ block 3 2 ++ block 2 b) 1 := by
  simpa [block] using (oneTemplate_of_shape (.c 2 b 0 (by unfold InRowC; omega))).modality

#print axioms oneTemplate_iff_shape
#print axioms modality_one_iff_shape
#print axioms modality_at_most_one_iff_shape
#print axioms modality_at_least_two_iff_shape
#print axioms Pencil4.plateau
#print axioms LaterOneRows.upper
#print axioms Rows.off_list
#print axioms Narrow.exactRange
#print axioms higherModalityBounds
#print axioms residualBounds
#print axioms classificationStatement
#print axioms oneClassification
#print axioms thresholdClassification
#print axioms remainingCases
#print axioms OneTemplate.modality
#print axioms narrowComplement
#print axioms exactTwoStatement
#print axioms fiveStatements

-- Main results of the paper and the scalar-tail lemma.
#print axioms MainResults.threshold
#print axioms MainResults.one_parameter
#print axioms MainResults.embedding_bound
#print axioms MainResults.quadratic_examples
#print axioms MainResults.quadratic_threshold
#print axioms MainResults.conditional_limits
#print axioms ScalarTail.exists_power
#print axioms ScalarTail.chain_of_power
#print axioms ScalarTail.exists_chain
#print axioms ScalarTail.Chain.span
#print axioms ScalarTail.Chain.covector
#print axioms ScalarTail.Chain.pure
#print axioms ScalarTail.Chain.graded
#print axioms ScalarTail.scalar_tail

-- The terminal formula, the boundary strictness and the order theorem.
#print axioms HilbertModality.MainResults.terminal_formula
#print axioms HilbertModality.MainResults.terminal_threshold
#print axioms HilbertModality.MainResults.terminal_cases
#print axioms HilbertModality.MainResults.terminal_one_iff
#print axioms HilbertModality.MainResults.binary_terminal
#print axioms HilbertModality.MainResults.quadratic_formula
#print axioms TerminalGeometry.automorphism_dimension
#print axioms TerminalGeometry.Presentation.local_coordinates
#print axioms TerminalGeometry.Presentation.modality_by_open_ideals
#print axioms TerminalGeometry.Parameters.classOrbit_presentation
#print axioms TerminalGeometry.Parameters.generic_unique
#print axioms TerminalGeometry.Parameters.local_parameters
#print axioms TerminalGeometry.Terminal.Paired.dual_shifts
#print axioms TerminalGeometry.Terminal.Paired.recognition
#print axioms TerminalGeometry.Terminal.Paired.strict_minima
#print axioms TerminalGeometry.Terminal.Shape.uniform_formula
#print axioms TerminalGeometry.Terminal.Shape.uniform_boundary
#print axioms TerminalGeometry.Terminal.Shape.uniform_dense
#print axioms TerminalGeometry.Terminal.Shape.direct_extrema
#print axioms TerminalGeometry.Terminal.Shape.unique_stratum
#print axioms TerminalGeometry.Terminal.Shape.smaller_finite
#print axioms TerminalGeometry.Terminal.Shape.one_dense
#print axioms TerminalGeometry.Terminal.Shape.one_constructible
#print axioms TerminalGeometry.Terminal.Shape.finite_exceptional
#print axioms TerminalGeometry.Terminal.Shape.one_classification
#print axioms TerminalGeometry.Terminal.Quadrics.distinct_cost
#print axioms TerminalGeometry.Terminal.Quadrics.repeated_cost
#print axioms TerminalGeometry.Terminal.Quadrics.two_drops
#print axioms TerminalGeometry.Coordinates.Leading.plane
#print axioms HilbertModality.MainResults.quadratic_pencils

-- Fields, symmetric restriction and the two binary quartic diagrams.
#print axioms TerminalGeometry.Terminal.Paired.count_eq
#print axioms TerminalGeometry.Terminal.Shape.restriction_bound
#print axioms TerminalGeometry.Terminal.Shape.off_top_count
#print axioms TerminalGeometry.Terminal.Shape.integral_dense
#print axioms TerminalGeometry.Terminal.Shape.irregular_field
#print axioms TerminalGeometry.Terminal.Shape.one_incoming
#print axioms TerminalGeometry.Terminal.Shape.generic_arrows
#print axioms TerminalGeometry.TerminalQuartic.arrow_iff
#print axioms TerminalGeometry.TerminalQuartic.dimensions
#print axioms TerminalGeometry.TerminalQuartic.Relation.arrow_iff
#print axioms TerminalGeometry.TerminalQuartic.Relation.dimensions

-- Explicit terminal calculations and fields of definition.
#print axioms TerminalGeometry.Terminal.Flow.derivation_dimension
#print axioms TerminalGeometry.Terminal.Flow.monomial_dimension
#print axioms TerminalGeometry.Terminal.Paired.powers_coordinate
#print axioms TerminalGeometry.BinaryPencil.dual_eq
#print axioms TerminalGeometry.BinaryPencil.project_arrow
#print axioms TerminalGeometry.BinaryPencil.square_criterion
#print axioms TerminalGeometry.BinaryPencil.real_obstruction
#print axioms TerminalGeometry.BinaryPencil.law_dimensions
#print axioms TerminalGeometry.TernaryCubic.eight_singular
#print axioms TerminalGeometry.TernaryCubic.definition_fields
#print axioms TerminalGeometry.TernaryCubic.Input.dual_classify_iff
#print axioms TerminalGeometry.Congruence.simultaneous
#print axioms TerminalGeometry.SingularPencil.AllSingular.normal_four
#print axioms TerminalGeometry.SingularPencil.FourVariables.counts
#print axioms TerminalGeometry.Segre.Four.score_complete
#print axioms TerminalGeometry.Segre.Four.counts
