import HilbertModality.PlateauResult
import HilbertModality.AxesLower

/-! The plateau part of rows E and F and its complement in every embedding dimension. -/
namespace HilbertModality

def TwoPlateau (H : HF) : Prop :=
  ∃ n t, 2 ≤ n ∧ 1 ≤ t ∧ H = [1,n] ++ block 2 t

namespace TwoPlateau
variable {t : ℕ} {H : HF}

theorem binary (ht : 1 ≤ t) : FiniteTemplate ([1,2] ++ block 2 t) := by
  have hf : f4 ([1,2] ++ block 2 t) = true := by
    simp [f4,block,List.count_replicate,ht]
  exact finite_rows_split.mpr (.inr (.inl hf))

theorem ternary (ht : 1 ≤ t) (hf : ¬FiniteTemplate ([1,3] ++ block 2 t)) :
    rowE ([1,3] ++ block 2 t) = true ∧ ModalityExactly ([1,3] ++ block 2 t) 1 := by
  have hl : 2 ≤ t := by
    by_contra h
    have he : t = 1 := by omega
    subst t
    exact hf (by unfold FiniteTemplate;decide)
  have hm : t%3 = 1 := by
    by_contra hm
    have h10 : f10 ([1,3] ++ block 2 t) = true := by simp [f10,block,hl,hm]
    simp only [List.cons_append,List.nil_append] at h10
    exact hf (by simp [FiniteTemplate,finiteTests,h10])
  refine ⟨?_,modality_13_resonant t hl hm⟩
  have h3 : 3 ≤ t+1 := by omega
  have hmod : (t+1)%3 = 2 := by omega
  simp [rowE,block,List.count_replicate,narrow,h3,hmod]

theorem four (ht : 1 ≤ t) : LaterOneRows ([1,4] ++ block 2 t) := by
  have hf : rowF ([1,4] ++ block 2 t) = true := by
    simp [rowF,block,List.count_replicate,ht]
  exact .inr (.inr (.inr (.inr (.inl hf))))

theorem off (hp : TwoPlateau H) (hf : ¬FiniteTemplate H) (ho : ¬OneTemplate H) :
    ModalityAtLeast H 2 := by
  obtain ⟨n,t,hn,ht,rfl⟩ := hp
  rcases show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl|rfl|rfl|h
  · exact (hf (binary ht)).elim
  · have he := (ternary ht hf).1
    exact (ho (one_rows_split.mpr (.inr (.inr (.inr (.inr (.inl he))))))).elim
  · exact (ho (one_rows_split.mpr (.inr (four ht)))).elim
  exact plateau_off_lower h ht

theorem listed (hp : TwoPlateau H) (ho : LaterOneRows H) :
    ModalityExactly H 1 ∨ ∃ t, 1 ≤ t ∧ H = [1,4] ++ block 2 t := by
  have hf : ¬FiniteTemplate H :=
    fun hf ↦ finite_one_disjoint _ ⟨hf,one_rows_split.mpr (.inr ho)⟩
  obtain ⟨n,t,hn,ht,rfl⟩ := hp
  rcases show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl|rfl|rfl|h
  · exact (hf (binary ht)).elim
  · exact .inl (ternary ht hf).2
  · exact .inr ⟨t,ht,rfl⟩
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp [LaterOneRows,rowB,rowC,rowD,rowE,rowF,rowG,narrow,h2,h3,h4] at ho

end TwoPlateau
end HilbertModality

/-! Remove all plateau lower bounds from the classification. For this family
only the upper bound in embedding dimension four remains. -/
namespace HilbertModality
open TopLayer

def PlateauBounds : Prop :=
  (∀ t, 1 ≤ t → ModalityAtMost ([1,4] ++ block 2 t) 1) ∧
  (∀ H, LaterOneRows H → ¬TwoPlateau H → ModalityAtMost H 1) ∧
  (∀ n L q, LaterOneRows (seq n L q) → 1 ≤ L.length → ¬FullPenultimate (seq n L q) →
    LayerGap n L q 1 → ¬(2 ≤ n ∧ rowA (seq 2 L q) = true) → ¬TwoPlateau (seq n L q) →
    ModalityAtLeast (seq n L q) 1) ∧
  (∀ n L q, Admissible (seq n L q) → ¬FiniteTemplate (seq n L q) → ¬OneTemplate (seq n L q) →
    1 ≤ L.length → FirstOutside n L q →
    (n ≤ 5 ∨ monomialCount (n-1) 2 < coeff (seq n L q) 2) →
    ¬KnownLowerRange (seq n L q) → LayerGap n L q 2 → ¬TwoPlateau (seq n L q) →
    ModalityAtLeast (seq n L q) 2) ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem positiveBounds_iff_plateau : PositiveBounds ↔ PlateauBounds := by
  constructor
  · rintro ⟨hu,hl,ho,ht⟩
    exact ⟨fun _ h ↦ hu _ (TwoPlateau.four h),fun H h _ ↦ hu H h,
      fun n L q h a b c d _ ↦ hl n L q h a b c d,
      fun n L q h a b c d e f g _ ↦ ho n L q h a b c d e f g,ht⟩
  rintro ⟨hp,hu,hl,ho,ht⟩
  refine ⟨?_,?_,?_,ht⟩
  · intro H h
    by_cases hx : TwoPlateau H
    · rcases hx.listed h with h1|⟨t,ht,rfl⟩
      · exact h1.2
      exact hp t ht
    exact hu H h hx
  · intro n L q h a b c d
    by_cases hx : TwoPlateau (seq n L q)
    · rcases hx.listed h with h1|⟨t,ht,he⟩
      · exact h1.1
      rw [he]
      exact plateau_four_lower ht
    exact hl n L q h a b c d hx
  · intro n L q h a b c d e f g
    by_cases hx : TwoPlateau (seq n L q)
    · exact hx.off a b
    exact ho n L q h a b c d e f g hx

theorem residualBounds_iff_plateau : ResidualBounds ↔ PlateauBounds :=
  residualBounds_iff_positive.trans positiveBounds_iff_plateau

theorem classification_iff_plateau : ClassificationStatement ↔ PlateauBounds :=
  classification_iff_positive.trans positiveBounds_iff_plateau

end HilbertModality
