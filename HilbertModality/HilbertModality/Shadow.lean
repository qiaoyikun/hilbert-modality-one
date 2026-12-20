import HilbertModality.Segments

/-! Counting the segments and checking the divisor condition for adjacent degrees. -/
namespace HilbertModality.Lex
open Nat

private theorem split_card (n d : ℕ) (t : Finset (Multiset ℕ)) :
    (box n d ∪ t.image (Multiset.cons n)).card = (box n d).card + t.card := by
  have hi : Function.Injective (Multiset.cons n) := fun _ _ e ↦
    (Multiset.cons_inj_right n).mp e
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hi]
  apply Finset.disjoint_left.mpr
  intro b h h'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h'
  exact (lt_irrefl n) ((mem_box.mp h).2 n (Multiset.mem_cons_self _ _))

theorem box_card (n d : ℕ) : (box n d).card = multichoose n d := by
  induction d generalizing n with
  | zero => simp [box]
  | succ d ih =>
    induction n with
    | zero => simp [box]
    | succ n hn => rw [box, split_card, hn, ih, multichoose_succ_succ]

theorem seg_card (d h : ℕ) (h0 : d = 0 → h ≤ 1) : (seg d h).card = h := by
  induction d generalizing h with
  | zero =>
    have := h0 rfl
    rcases show h = 0 ∨ h = 1 by omega with rfl | rfl <;> simp [seg]
  | succ d ih =>
    rw [seg, split_card, box_card, ih _ (by
      rintro rfl
      have := rem_lt 0 h
      simp at this
      omega)]
    exact Nat.add_sub_of_le (lower _ _)

theorem box_mono {m n : ℕ} (h : m ≤ n) (d : ℕ) : box m d ⊆ box n d :=
  fun _ ha ↦ mem_box.mpr ⟨(mem_box.mp ha).1, fun i hi ↦ ((mem_box.mp ha).2 i hi).trans_le h⟩

theorem seg_mono (d : ℕ) {h k : ℕ} (hle : h ≤ k) : seg d h ⊆ seg d k := by
  induction d generalizing h k with
  | zero =>
    rw [seg, seg]
    split <;> split <;> first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | omega
  | succ d ih =>
    rcases (base_mono d hle).eq_or_lt with he | hlt
    · have hr : rem d h ≤ rem d k := by unfold rem; rw [he]; omega
      rw [seg, seg, he]
      exact Finset.union_subset_union (by exact Finset.Subset.refl _) (Finset.image_mono _ (ih hr))
    · intro a ha
      have := box_mono hlt (d+1) (seg_bounded (upper d h).le ha)
      rw [seg]
      exact Finset.mem_union_left _ this

/-- Every one-letter deletion from the raised segment lands in the original segment. -/
theorem shadow {d h : ℕ} {x : ℕ} {a : Multiset ℕ}
    (ha : x ::ₘ a ∈ seg (d + 1) (macaulay d h)) : a ∈ seg d h := by
  induction d generalizing h x a with
  | zero =>
    have hz : seg 1 (macaulay 0 h) = ∅ := by
      rw [macaulay, Finset.card_eq_zero.mp (seg_card 1 0 (by simp))]
    rw [hz] at ha
    contradiction
  | succ d ih =>
    have hd : a.card = d + 1 := Nat.succ.inj ((Multiset.card_cons x a).symm.trans (degree ha))
    have hb := seg_bounded (raise_lt (Nat.succ_pos _) (upper d h)).le ha
    rw [seg, Finset.mem_union, Finset.mem_image]
    by_cases hm : base d h ∈ a
    · obtain ⟨c, rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [seg, base_raise, rem_raise, Multiset.cons_swap, Finset.mem_union,
        Finset.mem_image] at ha
      rcases ha with ha | ⟨y, hy, he⟩
      · exact ((lt_irrefl _) ((mem_box.mp ha).2 _ (Multiset.mem_cons_self _ _))).elim
      · have he' := (Multiset.cons_inj_right _).mp he
        subst y
        exact Or.inr ⟨c, ih hy, rfl⟩
    · refine Or.inl (mem_box.mpr ⟨hd, fun i hi ↦ ?_⟩)
      have h1 := (mem_box.mp hb).2 i (Multiset.mem_cons_of_mem hi)
      exact lt_of_le_of_ne (Nat.le_of_lt_succ h1) (fun e ↦ hm (e ▸ hi))

end HilbertModality.Lex
