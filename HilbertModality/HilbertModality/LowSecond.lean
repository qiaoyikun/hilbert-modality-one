import HilbertModality.DropInvariant
import HilbertModality.FlagOrbit
import HilbertModality.PlateauBounds

/-! Finiteness in every embedding dimension for second coefficient at most two. -/
namespace HilbertModality

private theorem blocks (L : HF) (hp : ∀ a ∈ L, 0 < a)
    (hh : L.getD 0 0 ≤ 2) (hm : ∀ i, L.getD (i+1) 0 ≤ L.getD i 0) :
    ∃ t s, L = block 2 t ++ block 1 s := by
  induction L with
  | nil => exact ⟨0,0,rfl⟩
  | cons a L ih =>
    change a ≤ 2 at hh
    have ha := hp a (by simp)
    have hb : L.getD 0 0 ≤ a := hm 0
    obtain ⟨t,s,rfl⟩ := ih (fun _ h ↦ hp _ (List.mem_cons_of_mem a h))
      (hb.trans hh) (fun i ↦ hm (i+1))
    rcases show a = 2 ∨ a = 1 by omega with rfl|rfl
    · exact ⟨t+1,s,by simp [block,List.replicate_succ]⟩
    cases t with
    | zero => exact ⟨0,s+1,by simp [block,List.replicate_succ]⟩
    | succ t =>
      change 2 ≤ 1 at hb
      omega

theorem Admissible.two_shape {H : HF} (ha : Admissible H) (hc : coeff H 2 = 2) :
    ∃ n t s, 1 ≤ t ∧ H = [1,n] ++ block 2 t ++ block 1 s := by
  match H with
  | [] | [_] => simp [coeff] at hc
  | a::n::L =>
    have hw := ha.wellFormed
    simp only [HilbertModality.wellFormed,List.head?_cons,beq_iff_eq,Bool.and_eq_true,
      List.tail_cons,List.all_eq_true,decide_eq_true_eq,Option.some.injEq] at hw
    obtain ⟨rfl,hp⟩ := hw
    have hu (i : ℕ) : coeff (1::n::L) (i+2) ≤ 2 := by
      induction i with
      | zero => exact hc.le
      | succ i ih =>
        apply (ha.growth (i+1)).trans
        rw [macaulay,if_pos (ih.trans (by omega : 2 ≤ i+1+1))]
        exact ih
    have hm (i : ℕ) : L.getD (i+1) 0 ≤ L.getD i 0 := by
      have hv := ha.growth (i+1)
      rw [macaulay,if_pos ((hu i).trans (by omega : 2 ≤ i+1+1))] at hv
      exact hv
    obtain ⟨t,s,rfl⟩ := blocks L (fun _ h ↦ hp _ (List.mem_cons_of_mem n h)) hc.le hm
    refine ⟨n,t,s,?_,rfl⟩
    cases t with
    | succ t => omega
    | zero => cases s <;> simp [coeff,block,List.replicate_succ] at hc

theorem twos_lower {n t s : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hf : ¬FiniteTemplate ([1,n] ++ block 2 t ++ block 1 s)) :
    ModalityAtLeast ([1,n] ++ block 2 t ++ block 1 s) 1 := by
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl|rfl|h
  · have hs : 2 ≤ s ∧ s+1 ≤ 2*t := by
      by_contra hh
      have ha : s = 0 ∨ s = 1 ∨ 2*t ≤ s := by omega
      apply hf
      apply finite_rows_split.mpr
      right;left
      simp [f4,block,List.count_replicate,ht,or_assoc,ha]
    have hk : 3 ≤ t+1 := by omega
    have ht' : s+3 ≤ 2*(t+1) := by omega
    apply rowA_lower
    simp [rowA,block,List.count_replicate,hk,ht',hs.1,List.replicate_succ]
  · by_cases hs : s = 0
    · subst s
      simp only [block,List.replicate_zero,List.append_nil] at hf ⊢
      exact (TwoPlateau.ternary ht hf).2.1
    have hk : 3 ≤ t+1 := by
      by_contra hh
      have ht' : t = 1 := by omega
      subst t
      have he : f9 ([1,3] ++ block 2 1 ++ block 1 s) = true := by simp [f9,block]
      exact hf (by simp only [FiniteTemplate,finiteTests,List.any_cons,he,
          Bool.true_or,Bool.or_true])
    exact Drop.lower (k := t+1) hk (by omega : 1 ≤ s)
  · by_cases hs : s = 0
    · subst s
      simp only [block,List.replicate_zero,List.append_nil]
      exact modality_mono_embedding (L := block 2 t) (plateau_four_lower ht) h
    by_cases ht' : t = 1
    · subst t
      exact modality_mono_embedding (L := 2 :: block 1 s)
        (FlagPencil.lower (by omega : 1 ≤ s)) h
    exact modality_mono_embedding (L := block 2 t ++ block 1 s)
      (Drop.lower (by omega : 3 ≤ t+1) (by omega : 1 ≤ s)) (by omega : 3 ≤ n)

theorem low_second_lower {H : HF} (ha : Admissible H) (hc : coeff H 2 ≤ 2)
    (hf : ¬FiniteTemplate H) : ModalityAtLeast H 1 := by
  obtain ⟨hn,_,hm,_⟩ := ha.off_finite_boundary hf
  obtain ⟨n,t,s,ht,rfl⟩ := ha.two_shape (le_antisymm hc hm)
  exact twos_lower (n := n) hn ht hf

theorem low_second_finite_iff {H : HF} (ha : Admissible H) (hc : coeff H 2 ≤ 2) :
    FinitelyManyClasses H ↔ FiniteTemplate H := by
  refine ⟨fun h ↦ ?_,FiniteTemplate.finite⟩
  by_contra hf
  exact (finitelyManyClasses_iff_not_one _).mp h (low_second_lower ha hc hf)

end HilbertModality
