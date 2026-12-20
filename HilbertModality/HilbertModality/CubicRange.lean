import HilbertModality.Penultimate
import HilbertModality.SocleMonotone

/-!
# Cubic functions with a large second layer

For w at least 17, the least number of generators a needed for w quadratic
monomials satisfies a² + 2 ≤ w^{⟨2⟩}. Thus every proper positive choice
of the final entry gives at least two parameters, even after adding generators.
-/
namespace HilbertModality
open LargeEmbedding TopLayer

variable {a n w q : ℕ}

private theorem cubic_growth (ha : 6 ≤ a) :
    (a+1)*(a+1) + 2 ≤ Nat.multichoose a 3 := by
  induction a, ha using Nat.le_induction with
  | base => rw [Nat.multichoose_eq]; decide
  | succ a ha ih =>
    have h : (a+1+1)*(a+1) = Nat.multichoose (a+1) 2 * 2 := by
      simpa [Nat.multichoose_eq] using Nat.succ_mul_choose_eq (a+1) 1
    rw [Nat.multichoose_succ_succ a 2]
    nlinarith only [ih,h,ha]

theorem least_quadratic_width (ha : Admissible [1,n,w,q]) (hw : 17 ≤ w) :
    ∃ a ≤ n, 6 ≤ a ∧ Admissible [1,a,w,q] ∧ a*a + 2 ≤ macaulay 2 w := by
  have hn : w ≤ monomialCount n 2 := by
    rw [monomialCount,← Nat.multichoose_eq]
    exact ha.degree_bound 1
  have ex : ∃ a, w ≤ monomialCount a 2 := ⟨n,hn⟩
  let a := Nat.find ex
  have hm : w ≤ monomialCount a 2 := Nat.find_spec ex
  have h6 : 6 ≤ a := by
    by_contra! h
    have hb : monomialCount a 2 ≤ monomialCount 5 2 := by
      rcases (show a ≤ 5 by omega).eq_or_lt with he | hl
      · rw [he]
      · exact (strict_two hl).le
    exact (show ¬ 17 ≤ monomialCount 5 2 by decide) (hw.trans (hm.trans hb))
  refine ⟨a,Nat.find_min' ex hn,h6,change_first (L := [w,q]) ha (by omega) hm,?_⟩
  rcases h6.eq_or_lt with he | he
  · rw [← he]
    exact le_trans (show 6*6 + 2 ≤ macaulay 2 17 by decide) (Lex.raise_mono 2 hw)
  · have hmin : monomialCount (a-1) 2 < w :=
      lt_of_not_ge (Nat.find_min ex (show a-1 < a by omega))
    rw [monomialCount,← Nat.multichoose_eq] at hmin
    refine le_trans ?_ (Lex.raise_mono 2 hmin.le)
    rw [Lex.raise_full 1]
    have hc := cubic_growth (a := a-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hc

theorem cubic_proper_lower (ha : Admissible [1,n,w,q]) (hw : 17 ≤ w)
    (hq : q < macaulay 2 w) : ModalityAtLeast [1,n,w,q] 2 := by
  obtain ⟨a,hle,_,hb,hm⟩ := least_quadratic_width ha hw
  exact modality_mono_embedding (n := a) (L := [w,q])
    (lower_of_large_capacity hb (by simp [lastDegree]) hm hq) hle

theorem cubic_proper_classification (ha : Admissible [1,n,w,q]) (hw : 17 ≤ w)
    (hq : q < macaulay 2 w) :
    ¬FiniteTemplate [1,n,w,q] ∧ ¬OneTemplate [1,n,w,q] ∧
    ¬FinitelyManyClasses [1,n,w,q] ∧ ModalityAtLeast [1,n,w,q] 2 := by
  have hl := cubic_proper_lower ha hw hq
  obtain ⟨a,hle,h6,_⟩ := least_quadratic_width ha hw
  have hu : ¬ ModalityExactly [1,n,w,q] 0 :=
    fun h ↦ h.2 (modalityAtLeast_mono (by decide : 1 ≤ 2) hl)
  have ht : ¬(FiniteTemplate [1,n,w,q] ∨ OneTemplate [1,n,w,q]) :=
    fun h ↦ hu (f1_modality (large_template (n := n) (L := [w,q]) (by omega) (by simp [lastDegree])
      (show 2 ≤ w by omega) h))
  exact ⟨fun h ↦ ht (.inl h),fun h ↦ ht (.inr h),
    fun h ↦ hu ((finitenessCriterion _ ha).mpr h),hl⟩

/-- For a triangular second coefficient the only finite case in this range
is the full algebra on exactly a generators. -/
theorem cubic_triangular (ha : Admissible [1,n,w,q]) (hw : w = monomialCount a 2)
    (ha4 : 4 ≤ a) :
    (n = a ∧ q = monomialCount a 3 ∧ ModalityExactly [1,n,w,q] 0 ∧ FiniteTemplate [1,n,w,q]) ∨
    (¬FiniteTemplate [1,n,w,q] ∧ ¬OneTemplate [1,n,w,q] ∧ ModalityAtLeast [1,n,w,q] 2) := by
  have hle : a ≤ n := by
    by_contra! h
    have hu : w ≤ monomialCount n 2 := by
      rw [monomialCount,← Nat.multichoose_eq]
      exact ha.degree_bound 1
    exact hu.not_gt ((strict_two h).trans_eq hw.symm)
  have hb : Admissible [1,a,w,q] := change_first (L := [w,q]) ha (by omega) hw.le
  have hd := full_penultimate_dichotomy hb ha4 (by simp [lastDegree]) hw
  rcases hle.eq_or_lt with he | he
  · subst n
    rcases hd with ⟨hf,h₀⟩ | hh
    · have hq : q = monomialCount a 3 := beq_iff_eq.mp
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 2
          (List.mem_range.mpr (by simp [lastDegree])))
      exact .inl ⟨rfl,hq,h₀,FirstFiniteRows.template (.inr (.inl hf))⟩
    · exact .inr hh
  have hl : ModalityAtLeast [1,n,w,q] 2 := by
    rcases hd with ⟨hf,_⟩ | ⟨_,_,h₂⟩
    · exact modality_mono_embedding (n := a+1) (L := [w,q])
        (full_extension (n := a) (L := [w]) (q := q) ha4 (by simp) hf) he
    · exact modality_mono_embedding h₂ he.le
  have hm : 2 ≤ w := by
    rw [hw]
    exact le_trans (by decide : 2 ≤ monomialCount 3 2) (strict_two (show 3 < a by omega)).le
  have ht : ¬(FiniteTemplate [1,n,w,q] ∨ OneTemplate [1,n,w,q]) := by
    intro h
    have hf := large_template (n := n) (L := [w,q]) (by omega) (by simp [lastDegree]) (show 2 ≤ w from hm) h
    exact (f1_modality hf).2 (modalityAtLeast_mono (by decide : 1 ≤ 2) hl)
  exact .inr ⟨fun h ↦ ht (.inl h),fun h ↦ ht (.inr h),hl⟩

end HilbertModality
