import HilbertModality.BinaryCases
import HilbertModality.BinaryUpper
import HilbertModality.BinaryLower
import HilbertModality.SocleMonotone

/-! The complete dichotomy for binary Hilbert functions with h₂ = 2. -/
namespace HilbertModality

theorem rowA_modality {F : HF} (h : rowA F = true) : ModalityExactly F 1 :=
  ⟨rowA_lower h,rowA_upper h⟩

theorem rowA_extension {n : ℕ} {L : HF} (hn : 2 ≤ n)
    (h : rowA (1::2::L) = true) : ModalityAtLeast (1::n::L) 1 :=
  modality_mono_embedding (rowA_lower h) hn

theorem narrow_lower_of_binary {k s : ℕ} (hk : 3 ≤ k) (hs : 2 ≤ s) (ht : s+3 ≤ 2*k) :
    ModalityAtLeast (narrow k s) 1 := by
  have ha : rowA ([1] ++ block 2 k ++ block 1 s) = true := by
    unfold rowA
    simp [block,List.count_replicate,hk,hs,ht]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  rw [narrow,Nat.add_sub_cancel]
  exact rowA_extension (L := block 2 t ++ block 1 s) (by decide) ha

namespace Binary

theorem dichotomy (t s : ℕ) :
    (s = 0 ∨ s = 1 ∨ 2*t+2 ≤ s) ∧ ModalityExactly (H t s) 0 ∨
    (2 ≤ s ∧ s+3 ≤ 2*(t+2)) ∧ ModalityExactly (H t s) 1 := by
  have hf : wellFormed (H t s) = true := by
    simp [H,wellFormed,block,List.all_eq_true]
  by_cases hl : 2 ≤ s ∧ s+3 ≤ 2*(t+2)
  · exact .inr ⟨hl,lower t s hl.1 hl.2 hf,upper t s hl.1⟩
  have hr : s = 0 ∨ s = 1 ∨ 2*t+2 ≤ s := by omega
  refine .inl ⟨hr,?_⟩
  apply f4_modality
  unfold f4
  have he : ((H t s).drop 2).count 2 = t+1 := by simp [H,block,List.count_replicate]
  have he' : ((H t s).drop 2).count 1 = s := by simp [H,block,List.count_replicate]
  rw [he,he']
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨by omega,by omega⟩,rfl⟩

end Binary
end HilbertModality
