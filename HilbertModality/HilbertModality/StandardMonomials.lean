import HilbertModality.MonomialIdeal
import HilbertModality.Realization
import Mathlib.Data.Finsupp.Lex

/-!
# Standard monomials of a graded quotient

In each degree, take the first independent monomials in lexicographic order.
A dependence on preceding monomials persists under multiplication. This gives
a finite order ideal with the prescribed degree counts.
-/

noncomputable section
namespace HilbertModality
namespace StandardMonomials

open MvPolynomial Module MonomialIdeal

variable {n : ℕ} (I : Ideal (Poly n))

private def v (a : Fin n →₀ ℕ) : Poly n ⧸ I := Ideal.Quotient.mk I (monomial a 1)

private theorem v_add (a b : Fin n →₀ ℕ) : v I (a + b) = v I a * v I b := by
  rw [v, v, v, ← map_mul, monomial_mul, one_mul]

private def before (d : Fin n →₀ ℕ) : Submodule ℂ (Poly n ⧸ I) :=
  Submodule.span ℂ (v I '' {a | a.degree = d.degree ∧ toLex a < toLex d})

private def standard (d : Fin n →₀ ℕ) : Prop := v I d ∉ before I d

private theorem divisor (a b : Fin n →₀ ℕ) (h : standard I (a + b)) : standard I a := by
  intro ha
  apply h
  rw [v_add]
  generalize v I a = x at ha ⊢
  unfold before at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, ⟨hd, hlt⟩, rfl⟩ := hx
    rw [← v_add]
    apply Submodule.subset_span
    refine ⟨d + b, ⟨?_, ?_⟩, rfl⟩
    · rw [Finsupp.degree_add, Finsupp.degree_add, hd]
    · exact add_lt_add_right hlt (toLex b)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

private def slice (i : ℕ) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (Finsupp.finite_of_degree_le i).toFinset.filter fun a ↦ a.degree = i ∧ standard I a

private theorem mem_slice {a : Fin n →₀ ℕ} {i : ℕ} :
    a ∈ slice I i ↔ a.degree = i ∧ standard I a := by
  simp only [slice, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨And.right, fun ha ↦ ⟨ha.1.le, ha⟩⟩

private def basisVec (i : ℕ) (a : slice I i) := v I a.val

private theorem independent (i : ℕ) : LinearIndependent ℂ (basisVec I i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg k
  by_contra hk
  let S := Finset.univ.filter fun a ↦ g a ≠ 0
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨d, hd, hmax⟩ := S.exists_max_image (fun a ↦ toLex a.val) hS
  have hd' := (Finset.mem_filter.mp hd).2
  obtain ⟨hdeg, hstd⟩ := (mem_slice I).mp d.property
  apply hstd
  apply ((before I d).smul_mem_iff hd').mp
  change g d • basisVec I i d ∈ _
  rw [← Finset.add_sum_erase _ (fun a ↦ g a • basisVec I i a) (Finset.mem_univ d)] at hg
  rw [eq_neg_of_add_eq_zero_left hg]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro a ha
  by_cases h : g a = 0
  · rw [h, zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨a.val, ⟨((mem_slice I).mp a.property).1.trans hdeg.symm, ?_⟩, rfl⟩
  apply lt_of_le_of_ne (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact fun he ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext (toLex.injective he))

private theorem spanning (i : ℕ) (a : Fin n →₀ ℕ) (ha : a.degree = i) :
    v I a ∈ Submodule.span ℂ (Set.range (basisVec I i)) := by
  classical
  let U := Submodule.span ℂ (Set.range (basisVec I i))
  let S := (Finsupp.finite_of_degree_le i).toFinset.filter
    fun d : Fin n →₀ ℕ ↦ d.degree = i ∧ v I d ∉ U
  have hs (d : Fin n →₀ ℕ) : d ∈ S ↔ d.degree = i ∧ v I d ∉ U := by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨And.right, fun h ↦ ⟨h.1.le, h⟩⟩
  by_contra h
  obtain ⟨d, hd, hmin⟩ := S.exists_min_image toLex ⟨a, (hs _).mpr ⟨ha, h⟩⟩
  obtain ⟨hdeg, hnot⟩ := (hs _).mp hd
  apply hnot
  by_cases hstd : standard I d
  · exact Submodule.subset_span ⟨⟨d, (mem_slice I).mpr ⟨hdeg, hstd⟩⟩, rfl⟩
  have hin : before I d ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, ⟨hb, hlt⟩, rfl⟩
    by_contra hn
    exact hlt.not_ge (hmin _ ((hs _).mpr ⟨hb.trans hdeg, hn⟩))
  exact hin (not_not.mp hstd)

private theorem forms_eq_span (i : ℕ) :
    (homogeneousSubmodule (Fin n) ℂ i).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap =
      Submodule.span ℂ (Set.range (basisVec I i)) := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have he : homogeneousComponent i p = p := (homogeneousComponent_of_mem hp).trans (if_pos rfl)
    rw [← he, homogeneousComponent_apply, map_sum]
    apply Submodule.sum_mem
    intro a ha
    have hm : monomial a (MvPolynomial.coeff a p) =
        MvPolynomial.coeff a p • monomial a (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul]
    exact Submodule.smul_mem _ _ (spanning I i _ (Finset.mem_filter.mp ha).2)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨monomial a.val 1, (mem_homogeneousSubmodule i _).mpr ?_, rfl⟩
    exact isHomogeneous_monomial _ ((mem_slice I).mp a.property).1

private def words (m : ℕ) : Finset (Multiset ℕ) :=
  (Finset.range m).biUnion fun i ↦ (slice I i).image word

private theorem mem_words {m : ℕ} {a : Multiset ℕ} :
    a ∈ words I m ↔ ∃ d, standard I d ∧ d.degree < m ∧ word d = a := by
  rw [words, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, ha⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hdeg, hstd⟩ := (mem_slice I).mp hd
    exact ⟨d, hstd, hdeg ▸ Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨d, hstd, hdeg, rfl⟩
    exact ⟨_, Finset.mem_range.mpr hdeg,
      Finset.mem_image.mpr ⟨d, (mem_slice I).mpr ⟨rfl, hstd⟩, rfl⟩⟩

private theorem closed (m : ℕ) (a b : Multiset ℕ) (hab : a + b ∈ words I m) :
    a ∈ words I m := by
  obtain ⟨d, hs, hd, he⟩ := (mem_words I).mp hab
  have hsum : exponent n a + exponent n b = d := by
    rw [← exponent_word d, he]
    ext j
    exact (Multiset.count_add j.val a b).symm
  have ha : word (exponent n a) = a := by
    apply word_exponent
    intro i hi
    have hm : i ∈ word d := he.symm ▸ Multiset.mem_add.mpr (Or.inl hi)
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hm
    exact j.isLt
  rw [← hsum] at hd hs
  rw [Finsupp.degree_add] at hd
  exact (mem_words I).mpr ⟨_, divisor I _ _ hs, by omega, ha⟩

variable {H : HF} {J : Ideal (Poly (embDim H))}

private theorem count (h : GradedRealization H J) (i : ℕ) :
    ((words J H.length).filter fun a ↦ a.card = i).card = HilbertModality.coeff H i := by
  have hc : (slice J i).card = HilbertModality.coeff H i := by
    have he := h.2 i
    rwa [forms_eq_span, finrank_span_eq_card (independent J i), Fintype.card_coe] at he
  have he : ((words J H.length).filter fun a ↦ a.card = i) = (slice J i).image word := by
    ext a
    rw [Finset.mem_filter, mem_words, Finset.mem_image]
    constructor
    · rintro ⟨⟨d, hs, _, rfl⟩, hd⟩
      exact ⟨d, (mem_slice J).mpr ⟨(word_card d).symm.trans hd, hs⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hdeg, hs⟩ := (mem_slice J).mp hd
      refine ⟨⟨d, hs, ?_, rfl⟩, (word_card d).trans hdeg⟩
      rw [hdeg]
      by_contra! hi
      have hz : (slice J i).card = 0 := by
        simp [hc, HilbertModality.coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
      exact (Finset.card_pos.mpr ⟨d, hd⟩).ne' hz
  rw [he, Finset.card_image_of_injective _ (Function.LeftInverse.injective exponent_word), hc]

end StandardMonomials

open StandardMonomials in
/-- The degree counts of a graded quotient are realized by a finite monomial order ideal. -/
theorem HasGradedQuotient.standardSet {H : HF} (hq : HasGradedQuotient H)
    (hw : wellFormed H = true) : ∃ S, StandardSet H S := by
  obtain ⟨I, hI⟩ := hq
  refine ⟨words I H.length, ?_, closed I _, count hI⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp ((count hI 0).trans (coeff_zero hw) ▸ Nat.zero_lt_one)
  obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
  exact Multiset.card_eq_zero.mp hc ▸ ha

end HilbertModality
