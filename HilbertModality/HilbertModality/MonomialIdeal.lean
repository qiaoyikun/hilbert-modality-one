import HilbertModality.StandardSet
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! A lexicographic order ideal gives a monomial ideal and a graded quotient. -/

noncomputable section
namespace HilbertModality
namespace MonomialIdeal

open MvPolynomial

variable {n : ℕ} {S : Finset (Multiset ℕ)} {H : HF}

def word (a : Fin n →₀ ℕ) : Multiset ℕ := a.toMultiset.map Fin.val

theorem word_card (a : Fin n →₀ ℕ) : (word a).card = a.degree := by
  rw [word, Multiset.card_map, Finsupp.card_toMultiset]
  rfl

theorem word_count (a : Fin n →₀ ℕ) (i : Fin n) : (word a).count i.val = a i := by
  rw [word, Multiset.count_map_eq_count' _ _ Fin.val_injective, Finsupp.count_toMultiset]

theorem word_count_zero (a : Fin n →₀ ℕ) {i : ℕ} (hi : ¬i < n) :
    (word a).count i = 0 := by
  rw [Multiset.count_eq_zero, word, Multiset.mem_map]
  rintro ⟨j, _, rfl⟩
  exact hi j.isLt

def exponent (n : ℕ) (w : Multiset ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ w.count i.val)

theorem exponent_word (a : Fin n →₀ ℕ) : exponent n (word a) = a := by
  ext i
  exact word_count a i

theorem word_exponent (w : Multiset ℕ) (h : ∀ i ∈ w, i < n) :
    word (exponent n w) = w := by
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i < n
  · exact word_count (exponent n w) ⟨i, hi⟩
  rw [word_count_zero _ hi, Multiset.count_eq_zero_of_notMem (fun hw ↦ hi (h i hw))]

private def ideal (n : ℕ) (S : Finset (Multiset ℕ)) : Ideal (Poly n) :=
  Ideal.span ((fun a ↦ monomial a (1 : ℂ)) '' {a | word a ∉ S})

private theorem mem_ideal (hs : StandardSet H S) (p : Poly n) :
    p ∈ ideal n S ↔ ∀ a ∈ p.support, word a ∉ S := by
  rw [ideal, mem_ideal_span_monomial_image]
  constructor
  · intro h a ha hw
    obtain ⟨b, hb, hba⟩ := h a ha
    obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hba
    rw [word, Finsupp.toMultiset_add, Multiset.map_add] at hw
    exact hb (hs.2.1 (word b) (word c) hw)
  · exact fun h a ha ↦ ⟨a, h a ha, le_rfl⟩

private theorem monomial_mem (hs : StandardSet H S) (a : Fin n →₀ ℕ) :
    monomial a (1 : ℂ) ∈ ideal n S ↔ word a ∉ S := by
  rw [mem_ideal hs]
  simp [mem_support_iff, coeff_monomial]

private theorem homogeneous (hs : StandardSet H S) (p : Poly n) (hp : p ∈ ideal n S)
    (i : ℕ) : homogeneousComponent i p ∈ ideal n S := by
  rw [mem_ideal hs] at hp ⊢
  intro a ha
  apply hp
  rw [mem_support_iff, coeff_homogeneousComponent] at ha
  rw [mem_support_iff]
  split at ha
  · exact ha
  · exact (ha rfl).elim

private theorem lex (hs : StandardSet H S)
    (hl : ∀ a b : Multiset ℕ, a.card = b.card →
      (∃ j, a.count j < b.count j ∧ ∀ i, j < i → a.count i = b.count i) →
      b ∈ S → a ∈ S) : IsLexIdeal (ideal n S) := by
  constructor
  · apply le_antisymm
    · unfold ideal
      apply Ideal.span_mono
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨(monomial_mem hs a).mpr ha, a, rfl⟩
    · exact Ideal.span_le.mpr fun _ h ↦ h.1
  · intro a b hab he ha
    apply (monomial_mem hs b).mpr
    intro hb
    apply (monomial_mem hs a).mp ha
    refine hl (word a) (word b) ?_ ?_ hb
    · rw [word_card, word_card, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, hab]
    · obtain ⟨j, hj, hij⟩ := he
      refine ⟨j.val, by rw [word_count, word_count]; exact hj, ?_⟩
      intro i hi
      by_cases hi' : i < n
      · exact (word_count a ⟨i, hi'⟩).trans
          ((hij ⟨i, hi'⟩ hi).trans (word_count b ⟨i, hi'⟩).symm)
      · rw [word_count_zero _ hi', word_count_zero _ hi']

private def standard (S : Finset (Multiset ℕ)) (i : ℕ) :=
  S.filter fun w ↦ w.card = i

private def poly (n : ℕ) (w : Multiset ℕ) : Poly n := monomial (exponent n w) (1 : ℂ)

private def q (n : ℕ) (S : Finset (Multiset ℕ)) : Poly n →ₗ[ℂ] (Poly n ⧸ ideal n S) :=
  (Ideal.Quotient.mkₐ ℂ (ideal n S)).toLinearMap

private def standardImage (n : ℕ) (S : Finset (Multiset ℕ)) (i : ℕ)
    (w : standard S i) : Poly n ⧸ ideal n S := q n S (poly n w.val)

private theorem coefficient (hs : StandardSet H S) (p : Poly n) (h : q n S p = 0)
    (a : Fin n →₀ ℕ) (ha : word a ∈ S) : MvPolynomial.coeff a p = 0 := by
  have hp : p ∈ ideal n S := Ideal.Quotient.eq_zero_iff_mem.mp h
  by_contra hn
  exact (mem_ideal hs p).mp hp a (mem_support_iff.mpr hn) ha

private theorem independent (hs : StandardSet H S)
    (hb : ∀ a ∈ S, ∀ j ∈ a, j < n) (i : ℕ) :
    LinearIndependent ℂ (standardImage n S i) := by
  classical
  have hw (w : standard S i) : word (exponent n w.val) = w.val :=
    word_exponent _ (hb _ (Finset.mem_filter.mp w.property).1)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg w
  let p := ∑ v : standard S i, g v • poly n v.val
  have hp : q n S p = 0 := by
    unfold p
    rw [map_sum]
    simp only [map_smul]
    exact hg
  have hs' : word (exponent n w.val) ∈ S := by
    rw [hw]
    exact (Finset.mem_filter.mp w.property).1
  have hz := coefficient hs p hp _ hs'
  unfold p at hz
  rw [coeff_sum, Finset.sum_eq_single w] at hz
  · simpa [poly] using hz
  · intro v _ hv
    have hne : exponent n v.val ≠ exponent n w.val := by
      intro he
      apply hv
      apply Subtype.ext
      rw [← hw v, ← hw w, he]
    simp [poly, hne]
  · simp

private theorem homogeneous_map_eq (hs : StandardSet H S)
    (hb : ∀ a ∈ S, ∀ j ∈ a, j < n) (i : ℕ) :
    (homogeneousSubmodule (Fin n) ℂ i).map (q n S) =
      Submodule.span ℂ (Set.range (standardImage n S i)) := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have hh := (mem_homogeneousSubmodule i p).mp hp
    rw [p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro a ha
    have hd : (word a).card = i := by
      rw [word_card, Finsupp.degree_eq_weight_one]
      exact hh (mem_support_iff.mp ha)
    have he : monomial a (MvPolynomial.coeff a p) =
        MvPolynomial.coeff a p • monomial a (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [he, map_smul]
    apply Submodule.smul_mem
    by_cases hw : word a ∈ S
    · apply Submodule.subset_span
      refine ⟨⟨word a, Finset.mem_filter.mpr ⟨hw, hd⟩⟩, ?_⟩
      simp only [standardImage, poly, exponent_word]
    · have hz : q n S (monomial a (1 : ℂ)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((monomial_mem hs a).mpr hw)
      rw [hz]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    refine ⟨poly n w.val, ?_, rfl⟩
    apply (mem_homogeneousSubmodule i _).mpr
    apply isHomogeneous_monomial
    obtain ⟨hs', hd⟩ := Finset.mem_filter.mp w.property
    rw [← word_card, word_exponent w.val (hb _ hs'), hd]

end MonomialIdeal

open MonomialIdeal in
/-- An initial segment in each degree gives a homogeneous quotient by a lex ideal. -/
theorem StandardSet.hasLexQuotient {H : HF} {S : Finset (Multiset ℕ)}
    (hs : StandardSet H S) (hb : ∀ a ∈ S, ∀ i ∈ a, i < embDim H)
    (hl : ∀ a b : Multiset ℕ, a.card = b.card →
      (∃ j, a.count j < b.count j ∧ ∀ i, j < i → a.count i = b.count i) →
      b ∈ S → a ∈ S) : HasLexQuotient H := by
  refine ⟨ideal (embDim H) S, ⟨homogeneous hs, ?_⟩, lex hs hl⟩
  intro i
  change Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin (embDim H)) ℂ i).map
    (q (embDim H) S)) = coeff H i
  rw [homogeneous_map_eq hs hb i, finrank_span_eq_card (independent hs hb i),
    Fintype.card_coe]
  exact hs.2.2 i

end HilbertModality
