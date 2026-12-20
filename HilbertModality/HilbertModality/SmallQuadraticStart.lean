import HilbertModality.ForkBounds
import HilbertModality.LargeCubicBounds

/-! Small quadratic layers at the first embedding dimension outside both tables. -/
noncomputable section
namespace HilbertModality.Rows.SmallLayer
open Module Fibers TopLayer LargeEmbedding
variable {n : ℕ} {a b q : ℕ} {L : HF}

set_option maxHeartbeats 800000 in
theorem possible (ha : 3 ≤ a) (hu : a ≤ 5)
    (ht : FiniteTemplate (1::3::a::b::L) ∨ OneTemplate (1::3::a::b::L)) :
    (a = 3 ∧ b ≤ 2) ∨ a::b::L = [4,5] ∨ a::b::L = [5,7] ∨ a::b::L = [5,7,9] := by
  let F := 1::3::a::b::L
  have hn : a ≠ 2 := by omega
  have h6 : a ≠ 6 := by omega
  have hf : f1 F = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    unfold f1 at hh
    dsimp only at hh
    have he := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 1
      (List.mem_range.mpr (show 1 < lastDegree F by simp [F,lastDegree])))
    exact h6 he
  have hr : rowA F = false := by
    unfold rowA
    generalize F.tail.count 2 = t
    cases t <;> simp [F,block,List.replicate_succ]
  have he : rowE F = false := by
    unfold rowE
    generalize (F.drop 2).count 2 = t
    cases t <;> simp [F,narrow,block,List.replicate_succ,hn]
  change FiniteTemplate F ∨ OneTemplate F at ht
  simp only [FiniteTemplate,finiteTests,OneTemplate,oneTests,List.any_cons,List.any_nil,
    Bool.or_eq_true,hf,hr,he,Bool.false_eq_true,false_or,or_false] at ht
  simp [F,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,rowB,rowC,rowD,rowF,rowG,
    block,List.replicate_succ,embDim,coeff,hn,h6,show a ≠ 1 by omega] at ht ⊢
  rcases ht with h|⟨h,h',_⟩|h|h
  · exact .inr (.inr (.inl h))
  · exact .inl ⟨h,by omega⟩
  · exact .inr (.inl h)
  exact .inr (.inr (.inr h))

theorem four (h : Admissible (1::4::a::b::L)) (ha : 3 ≤ a) (hu : a ≤ 5)
    (ht : FiniteTemplate (1::3::a::b::L) ∨ OneTemplate (1::3::a::b::L)) :
    ModalityAtLeast (1::4::a::b::L) 2 := by
  rcases possible ha hu ht with ⟨rfl,hb⟩|h'|h'|h'
  · have he : 3 ≤ lastDegree (1::4::3::b::L) := by simp [lastDegree]
    have hp : 0 < b := pos h.wellFormed (by decide : 0 < 3) he
    interval_cases b
    · refine vary_rank h (by decide : 2 ≤ 2) (by omega) (by decide : 0 < 4)
        le_rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [coeff,monomialCount] <;> decide
    exact Fork.lower ⟨h,rfl,rfl,rfl⟩
  · rw [h'] at h ⊢
    exact Band.three h rfl rfl (by decide) (by decide) (by decide)
  · rw [h'] at h ⊢
    exact Band.three h rfl rfl (by decide) (by decide) (by decide)
  rw [h'] at h ⊢
  exact Band.four h rfl rfl (by decide) (by decide) (by decide)

theorem first (ha : Admissible (seq n L q)) (hn : 4 ≤ n) (hl : 1 ≤ L.length)
    (hm : 3 ≤ coeff (seq n L q) 2) (hu : coeff (seq n L q) 2 ≤ 5)
    (hf : FirstOutside n L q) : ModalityAtLeast (seq n L q) 2 := by
  have hg := change_first (n := n) (L := L ++ [q]) ha (by decide : 0 < 3)
    (hu.trans (show 5 ≤ 6 by decide))
  have ht := hf 3 (by omega) hg
  have hh := change_first (n := n) (L := L ++ [q]) ha (by decide : 0 < 4)
    (hu.trans (show 5 ≤ 10 by decide))
  apply modality_mono_embedding (L := L ++ [q]) _ hn
  change FiniteTemplate (1::3::(L ++ [q])) ∨ OneTemplate (1::3::(L ++ [q])) at ht
  change 3 ≤ coeff (1::n::(L ++ [q])) 2 at hm
  change coeff (1::n::(L ++ [q])) 2 ≤ 5 at hu
  have he : 2 ≤ (L ++ [q]).length := by simp;omega
  generalize L ++ [q] = T at *
  match T with
  | [] | [_] => simp at he
  | a :: b :: R => exact four hh hm hu ht
end HilbertModality.Rows.SmallLayer
