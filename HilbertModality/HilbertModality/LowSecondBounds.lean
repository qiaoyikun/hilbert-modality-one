import HilbertModality.NarrowInterval
import HilbertModality.ScalarPair

/-! All off-list cases with quadratic coefficient at most two, and the narrow complement. -/
noncomputable section
namespace HilbertModality
open Module TopLayer
variable {H : HF} {n : ℕ}

theorem narrowComplement : NarrowComplement := by
  intro k s hk _ he h₉ h₁₀
  exact Tower.Interior.exact hk ((narrow_complement_iff hk).mp ⟨he,h₉,h₁₀⟩)

theorem two_blocks_off {n t s : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hf : ¬FiniteTemplate ([1,n] ++ block 2 t ++ block 1 s))
    (ho : ¬OneTemplate ([1,n] ++ block 2 t ++ block 1 s)) :
    ModalityAtLeast ([1,n] ++ block 2 t ++ block 1 s) 2 := by
  by_cases hs : s = 0
  · exact TwoPlateau.off ⟨n,t,hn,ht,by simp [hs,block]⟩ hf ho
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl|rfl|h
  · have hu : 2 ≤ s ∧ s+1 ≤ 2*t := by
      by_contra hh
      have ha : s = 0 ∨ s = 1 ∨ 2*t ≤ s := by omega
      exact hf (finite_rows_split.mpr (.inr (.inl
        (by simp [f4,block,List.count_replicate,ht,or_assoc,ha]))))
    apply (ho _).elim
    apply one_rows_split.mpr
    left
    have hk : 3 ≤ t+1 := by omega
    have ht' : s+3 ≤ 2*(t+1) := by omega
    simp [rowA,block,List.count_replicate,hk,ht',hu.1,List.replicate_succ]
  · by_cases ht' : t = 1
    · subst t
      have he : f9 ([1,3] ++ block 2 1 ++ block 1 s) = true := by simp [f9,block]
      exact (hf (by simp only [FiniteTemplate,finiteTests,List.any_cons,he,
        Bool.true_or,Bool.or_true])).elim
    have hk : 3 ≤ t+1 := by omega
    exact Tower.Interior.exact_range hk ((narrow_off_lists_iff hk).mp ⟨hf,ho⟩)
  by_cases ht' : t = 1
  · subst t
    by_cases he : n = 4
    · subst n
      have hu : rowF ([1,4] ++ block 2 1 ++ block 1 s) = true := by
        simp [rowF,block,List.count_replicate]
      exact (ho (one_rows_split.mpr (.inr (.inr (.inr (.inr (.inr (.inl hu)))))))).elim
    exact modality_mono_embedding (L := 2 :: block 1 s)
      (Tower.ScalarPair.lower (by omega : 1 ≤ s)) (by omega : 5 ≤ n)
  exact modality_mono_embedding (L := block 2 t ++ block 1 s)
    (Tower.TwoExtra.lower (by omega : 3 ≤ t+1) (by omega : 1 ≤ s)) h

theorem low_second_two {H : HF} (ha : Admissible H) (hc : coeff H 2 ≤ 2)
    (hf : ¬FiniteTemplate H) (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  obtain ⟨hn,_,hm,_⟩ := ha.off_finite_boundary hf
  obtain ⟨n,t,s,ht,rfl⟩ := ha.two_shape (le_antisymm hc hm)
  exact two_blocks_off (n := n) hn ht hf ho

end HilbertModality
