import HilbertModality.Criterion
import HilbertModality.Graded
import HilbertModality.MonomialIdeal

/-!
# Full Hilbert functions

In family F1 every monomial through the last degree survives. The natural
projection from the truncated polynomial ring onto any realization is an
isomorphism by comparison of vector space dimensions.
-/

noncomputable section
namespace HilbertModality
open Module MonomialIdeal

variable {H : HF} {A : LocalModel}

private theorem full_coeff (hf : f1 H = true) {i : ℕ} (hi : i < lastDegree H) :
    coeff H (i + 1) = Nat.multichoose (embDim H) (i + 1) := by
  rw [Nat.multichoose_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 i
    (List.mem_range.mpr hi))

theorem f1_admissible (hf : f1 H = true) : Admissible H := by
  have h1 := (Bool.and_eq_true_iff.mp hf).1
  have hn : 1 ≤ embDim H := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).1).1
  have hw : wellFormed H = true := by
    refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h1).2, ?_⟩
    rw [List.all_eq_true]
    intro a ha
    rw [decide_eq_true_eq]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_tail]
    rw [List.length_tail] at hi
    have hl : i + 1 < H.length := by omega
    have hc := full_coeff hf (i := i) (by simpa [lastDegree] using hi)
    have hp : 0 < Nat.multichoose (embDim H) (i + 1) :=
      Nat.lt_of_lt_of_le hn (Lex.multi_strict i).le_apply
    rw [← hc] at hp
    simpa [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using hp
  refine Bool.and_eq_true_iff.mpr ⟨hw, List.all_eq_true.mpr ?_⟩
  intro i hi
  rw [decide_eq_true_eq]
  have hi' := List.mem_range.mp hi
  rw [full_coeff hf (by omega), full_coeff hf (by omega), Lex.raise_step]
  have hb : Lex.base i (Nat.multichoose (embDim H) (i + 1)) = embDim H :=
    Lex.base_eq le_rfl (Lex.multi_strict i (Nat.lt_succ_self _))
  rw [hb]
  exact Nat.le_add_right _ _

private theorem full_standard (ha : Admissible H) (hf : f1 H = true)
    (a : Fin (embDim H) →₀ ℕ) (h : a.degree ≤ lastDegree H) :
    word a ∈ Lex.standard H := by
  rw [Lex.mem_standard, word_card]
  have hd : coeff H a.degree = Nat.multichoose (embDim H) a.degree := by
    cases he : a.degree with
    | zero => simp [coeff_zero ha.wellFormed]
    | succ i => exact full_coeff hf (by omega)
  have he : Lex.seg a.degree (coeff H a.degree) = Lex.box (embDim H) a.degree := by
    apply Finset.eq_of_subset_of_card_le (Lex.seg_bounded hd.le)
    rw [Lex.box_card, Lex.seg_card _ _ (fun hx ↦ by rw [hx, coeff_zero ha.wellFormed]), hd]
  rw [he]
  refine Lex.mem_box.mpr ⟨word_card a, fun j hj ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hj
  exact i.isLt

open MvPolynomial in
private theorem full_trunc_rank_le (ha : Admissible H) (hf : f1 H = true) :
    finrank ℂ (Trunc H) ≤ H.sum := by
  let q := (Ideal.Quotient.mkₐ ℂ (cutoff H)).toLinearMap
  let v : Lex.standard H → Trunc H := fun w ↦ q (monomial (exponent _ w.val) 1)
  have hs : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) x
    change q p ∈ _
    rw [p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro a _
    by_cases h : a.degree ≤ lastDegree H
    · have he : monomial a (MvPolynomial.coeff a p) =
          MvPolynomial.coeff a p • monomial a (1 : ℂ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [he, map_smul]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨word a, full_standard ha hf a h⟩, by simp only [v,
        exponent_word]⟩
    · have hz : q (monomial a (MvPolynomial.coeff a p)) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.pow_le_pow_right (Nat.lt_of_not_ge h)
        apply homogeneous_mem_variable_power
        exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ rfl)
      rw [hz]
      exact Submodule.zero_mem _
  have hr : finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ Fintype.card (Lex.standard H) :=
    finrank_range_le_card v
  rw [hs, finrank_top, Fintype.card_coe] at hr
  have hc : (Lex.standard H).card = H.sum := by simpa using (Lex.standardSet ha).tail_card 0
  exact hr.trans_eq hc

theorem HasHilbert.finrank_sum (h : HasHilbert A H) : finrank ℂ A.carrier = H.sum := by
  have hp := h.power_rank 0
  rwa [powerSpace, pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top,
    finrank_top, List.drop_zero] at hp

/-- Every member of F1 is the full truncated polynomial algebra. -/
theorem HasHilbert.truncEquiv_of_f1 (h : HasHilbert A H) (hf : f1 H = true) :
    Nonempty (Trunc H ≃ₐ[ℂ] A.carrier) := by
  obtain ⟨f, hs, _⟩ := h.exists_trunc_projection
  have ht := finiteDimensional_trunc H
  have he : Module.finrank ℂ (Trunc H) = Module.finrank ℂ A.carrier := by
    apply le_antisymm ((full_trunc_rank_le (f1_admissible hf) hf).trans_eq h.finrank_sum.symm)
    have hdim := f.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from hs),
      finrank_top] at hdim
    exact (Nat.le_add_right _ _).trans_eq hdim
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
      (f := f.toLinearMap)).mpr hs, hs⟩⟩

theorem f1_modality (hf : f1 H = true) : ModalityExactly H 0 := by
  have hr := (f1_admissible hf).realizable
  obtain ⟨B, hb⟩ := hr
  refine (modality_zero_iff _).mpr ⟨⟨B, hb⟩, 1, fun _ ↦ B, fun _ ↦ hb, ?_⟩
  intro A ha
  obtain ⟨f⟩ := ha.truncEquiv_of_f1 hf
  obtain ⟨g⟩ := hb.truncEquiv_of_f1 hf
  exact ⟨0, ⟨f.symm.trans g⟩⟩

theorem f1_trunc_rank (hf : f1 H = true) : Module.finrank ℂ (Trunc H) = H.sum := by
  obtain ⟨A, ha⟩ := (f1_admissible hf).realizable
  obtain ⟨f⟩ := ha.truncEquiv_of_f1 hf
  exact f.toLinearEquiv.finrank_eq.trans ha.finrank_sum

theorem trunc_rank_three (n m : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℂ (Trunc [1,n,m]) = 1 + n + monomialCount n 2 := by
  have hf : f1 [1,n,monomialCount n 2] = true := by
    simp [f1, lastDegree, embDim, coeff, List.range_succ, monomialCount, hn]
  have h := f1_trunc_rank hf
  rw [List.sum_cons, List.sum_cons, List.sum_singleton, ← add_assoc] at h
  exact h

theorem Admissible.f1_of_embDim_one (ha : Admissible H) (he : embDim H = 1) :
    f1 H = true := by
  have hl : 1 ≤ lastDegree H := by
    by_contra! h
    have hs : H.length ≤ 1 := by unfold lastDegree at h; omega
    simp [embDim, coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hs] at he
  have hp (i : ℕ) (hi : i < lastDegree H) : 0 < coeff H (i + 1) := by
    have hi' : i < H.tail.length := by simpa [lastDegree] using hi
    have hl' : i + 1 < H.length := by unfold lastDegree at hi; omega
    have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha.wellFormed).2 _
      (List.getElem_mem hi')
    simpa [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl',
      List.getElem_tail] using hm
  have hu (i : ℕ) (hi : i < lastDegree H) : coeff H (i + 1) = 1 := by
    induction i with
    | zero => exact he
    | succ i ih =>
      have h := ha.growth i
      rw [ih (by omega), macaulay, if_pos (by omega)] at h
      exact Nat.le_antisymm h (hp _ hi)
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨by simp [he, hl], (Bool.and_eq_true_iff.mp ha.wellFormed).1⟩, List.all_eq_true.mpr ?_⟩
  intro i hi
  rw [beq_iff_eq, hu i (List.mem_range.mp hi), he, monomialCount, ← Nat.multichoose_eq]
  simp

theorem Admissible.modality_of_embDim_le_one (ha : Admissible H) (he : embDim H ≤ 1) :
    ModalityExactly H 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with hz | hone
  · have hw := ha.wellFormed
    have hh : H = [1] := by
      cases H with
      | nil => simp [HilbertModality.wellFormed] at hw
      | cons x l =>
        cases l with
        | nil => simpa [HilbertModality.wellFormed] using hw
        | cons y l =>
          change y = 0 at hz
          simp [HilbertModality.wellFormed, hz] at hw
    rw [hh]
    exact field_modality
  · exact f1_modality (ha.f1_of_embDim_one hone)

end HilbertModality
