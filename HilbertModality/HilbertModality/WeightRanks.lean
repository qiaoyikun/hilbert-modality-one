import HilbertModality.WeightSpaces
import HilbertModality.WeightedAssoc
import HilbertModality.BinaryFinite

/-! Compute the ordinary powers before using the auxiliary weight. -/
noncomputable section
namespace HilbertModality.Binary.Wt
open Module
variable {e b d r t s : ℕ} (B : Frame e b d) (c : ℂ)

theorem powers (h : Fits e b r) (n : ℕ) :
    powerFromOne (law B r c) n = F B 1 (n+1) := by
  have hr := h.lo
  induction n with
  | zero => rw [powerFromOne,first B le_rfl]
  | succ n ih =>
    rw [powerFromOne,ih]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,v,hv,rfl⟩
      have hu : u ∈ F B 1 1 := by rw [first B le_rfl];trivial
      rw [show n+1+1 = 1+(n+1) by omega]
      exact mul B c h (by omega) hu hv
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi⟩,rfl⟩
      apply Submodule.subset_span
      rcases i with i | i <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hi
      · refine ⟨P B 0,P B (i.val-1),pure_mem B (by omega),?_⟩
        rw [pp,show 0+(i.val-1)+1=i.val by omega,P_fin]
      · refine ⟨P B 0,M B (i.val-1),mixed_mem B (by omega),?_⟩
        rw [pm B c h,show 0+(i.val-1)+1=i.val by omega,M_fin]

private def shift (e b n : ℕ) : Words (e-n) (b-n) → High e b 1 (n+1)
  | .inl i => ⟨.inl ⟨i.val+n,by omega⟩,by simp only [wt,Sum.elim_inl];omega⟩
  | .inr i => ⟨.inr ⟨i.val+n,by omega⟩,by simp only [wt,Sum.elim_inr];omega⟩

theorem rank (n : ℕ) : finrank ℂ (F B 1 (n+1)) = (e-n)+(b-n) := by
  have hb : Function.Bijective (shift e b n) := by
    constructor
    · rintro (i|i) (j|j) <;> simp [shift,Fin.ext_iff]
    · rintro ⟨i,hi⟩
      rcases i with i | i <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hi
      · exact ⟨.inl ⟨i.val-n,by omega⟩,by simp [shift,Fin.ext_iff,Nat.sub_add_cancel (by omega : n ≤ i.val)]⟩
      · exact ⟨.inr ⟨i.val-n,by omega⟩,by simp [shift,Fin.ext_iff,Nat.sub_add_cancel (by omega : n ≤ i.val)]⟩
  have hs : LinearIndependent ℂ (fun i : High e b 1 (n+1) ↦ B i.val) :=
    B.linearIndependent.comp _ Subtype.val_injective
  rw [F,finrank_span_eq_card hs,← Fintype.card_congr (Equiv.ofBijective _ hb)]
  simp [Words]

theorem mem_X (hf : wellFormed (H t s) = true)
    (D : Frame (t+2+s) (t+2) (radicalDim (H t s))) (h : Fits (t+2+s) (t+2) r) :
    law D r c ∈ X (H t s) := by
  refine ⟨hf,comm D r c,assoc D c h,?_,?_⟩
  · rw [degree,powers D c h,last D (by omega)]
  · intro n _
    rw [powers D c h,rank]
    have he : (H t s).tail = List.replicate (t+2) 2 ++ List.replicate s 1 := rfl
    change _ = ((H t s).tail.drop n).sum
    rw [he,List.drop_append_eq_append_drop]
    simp [List.drop_replicate,List.sum_replicate]
    omega

end HilbertModality.Binary.Wt
