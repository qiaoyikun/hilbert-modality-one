import HilbertModality.StemRows
import HilbertModality.RowCount

noncomputable section
namespace HilbertModality.Rows.Stem
variable {H : HF} {k : ℕ} {c : ℂ} (h : Shape H)
include h

theorem decomp (hk : 0 < k) {f : Row} (hf : f ∈ data H c k) :
    (Supported k f ∧ f (P (lastDegree H)) = 0) ∨
      k = lastDegree H ∧ f = stem H c k := by
  have hl := h.len
  have support (ht : Supported k f) (he : k < lastDegree H) :
      Supported k f ∧ f (P (lastDegree H)) = 0 :=
    ⟨ht,ht _ (by rw [pc];omega)⟩
  by_cases he : lastDegree H < k
  · simp [data,he] at hf
  by_cases hh : k = 1
  · subst k;rw [low h] at hf
    exact .inl (support (box_mem hf).1 (by omega))
  by_cases hh : k = 2
  · subst k
    rw [quad h,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    left;apply support _ (by omega)
    rcases hf with rfl|rfl|rfl
    · exact sp _
    · exact sm (by decide)
    · exact sr
  by_cases ht : f = stem H c k
  · by_cases heq : k = lastDegree H
    · exact .inr ⟨heq,ht⟩
    left;apply support _ (by omega)
    simpa [ht,stem,heq] using sp k
  have hm : f = delta (M k) := by
    rw [rows c (by omega) (by omega)] at hf
    split at hf <;> simp [ht] at hf
    exact hf
  left
  rw [hm]
  refine ⟨sm hk,if_neg ?_⟩
  intro heq
  have he' := congrArg Multiset.card heq
  rw [pc,mc hk] at he'
  exact pm k (he' ▸ heq)

theorem valid (c : ℂ) : Valid H (data H c) where
  wf := h.adm.wellFormed
  size := fun _ ↦ size h c
  cut := fun _ _ he ↦ by simp [data,he]
  step := step h c
  support := by
    intro k hk f hf a ha
    rcases decomp h hk hf with ⟨ht,_⟩|⟨rfl,rfl⟩
    · exact ht a ha.ne'
    rw [stem_at (by have := h.len;omega)]
    exact sp _ a ha.ne'

theorem letters (B : Model H (data H c)) : B.letters 3 := by
  apply letters_box B (low h c)
  intro k hk f hf i _
  rcases decomp h (by omega) hf with ⟨ht,_⟩|⟨rfl,rfl⟩
  · exact ht _ (by simp;omega)
  rw [stem_at (by simp)]
  exact sp _ _ (by simp;have := h.len;omega)

def correction (B : Model H (data H c)) (a : W) : Space H :=
  (((lastDegree H:ℂ)-2) * T c a) • B.val (P (lastDegree H))

theorem change (B : Model H (data H c)) :
    Change B 2 (lastDegree H) (correction B) := by
  have hl := h.len
  have hp := B.positive (a := P (lastDegree H))
    (show lastDegree H-1 < (P (lastDegree H)).card by rw [pc];omega)
  refine ⟨hl,?_,fun a ↦ Submodule.smul_mem _ _ hp,?_,?_⟩
  · intro a ha
    simp [correction,st c _ ha]
  · intro a y
    have hv := law_mul_mem y (Submodule.smul_mem _ (((lastDegree H:ℂ)-2)*T c a) hp)
    rw [Nat.sub_add_cancel (by omega),B.mem.2.2.2.1,Submodule.mem_bot] at hv
    exact (B.mem.2.1 _ y).trans hv
  intro k hk f hf L hL a ha
  rw [correction,map_smul,hL _ (by rw [pc];omega),smul_eq_mul]
  rcases decomp h hk hf with ⟨ht,hz⟩|⟨rfl,rfl⟩
  · rw [hz]
    by_cases he : a.card = k
    · simp [he]
    simp [ht _ he]
  have hh : stem H c (lastDegree H) (P (lastDegree H)) = 1 := by
    rw [stem_at (by rw [pc];omega),delta,if_pos rfl]
  rw [hh,mul_one]
  by_cases he : a.card = 2
  · rw [stem,if_pos rfl,Pi.add_apply,sp _ _ (by omega),zero_add,he];simp
  rw [st c _ he,stem_at he]
  by_cases he' : a.card = lastDegree H
  · simp [he']
  simp [sp _ _ he']

end HilbertModality.Rows.Stem
