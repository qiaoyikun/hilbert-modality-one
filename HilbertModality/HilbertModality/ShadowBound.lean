import HilbertModality.StandardSet
import HilbertModality.Growth

/-!
A multiset shadow bound, conditional only on a numerical inequality for Macaulay
raising. Split each family into monomials avoiding x and those divisible by x.
After deleting x the latter have lower degree and lie in the preceding family.
-/

namespace HilbertModality
namespace ShadowBound

private abbrev Family := Finset (Multiset ℕ)

private def without (A : Family) (x : ℕ) : Family := A.filter (fun w ↦ x ∉ w)

private def divide (A : Family) (x : ℕ) : Family :=
  (A.filter (fun w ↦ x ∈ w)).image (fun w ↦ w.erase x)

private theorem mem_without {x : ℕ} {w : Multiset ℕ} {A : Family} :
    w ∈ without A x ↔ w ∈ A ∧ x ∉ w := Finset.mem_filter

private theorem mem_divide {x : ℕ} {w : Multiset ℕ} {A : Family} :
    w ∈ divide A x ↔ x ::ₘ w ∈ A := by
  rw [divide, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, hx⟩ := Finset.mem_filter.mp hz
    rwa [Multiset.cons_erase hx]
  · intro h
    exact ⟨_, Finset.mem_filter.mpr ⟨h, Multiset.mem_cons_self _ _⟩, Multiset.erase_cons_head _ _⟩

private theorem split_card (A : Family) (x : ℕ) :
    (without A x).card + (divide A x).card = A.card := by
  unfold divide without
  rw [Finset.card_image_iff.mpr, add_comm]
  · exact A.filter_card_add_filter_neg_card_eq_card (fun w ↦ x ∈ w)
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact (Multiset.cons_erase ha').symm.trans
      ((congrArg (Multiset.cons x) he).trans (Multiset.cons_erase hb'))

theorem one (a : ℕ) : macaulay 1 a = a.multichoose 2 := by
  have h : Lex.base 0 a = a := Lex.base_eq (by simp) (by simp)
  rw [Lex.raise_step, h, macaulay, add_zero]

theorem start (a b : ℕ) (hb : 0 < b) :
    macaulay 1 a + (a + b) ≤ macaulay 1 (a + b) := by
  rw [one, one]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [← Nat.add_assoc a c 1, Nat.multichoose_succ_succ _ 1, Nat.multichoose_one_right]
  exact Nat.add_le_add_right ((Lex.multi_strict 1).monotone (Nat.le_add_right a c)) _

private theorem bound
    (hM : ∀ u a b : ℕ, macaulay (u+2) a + min (a+b) (macaulay (u+1) b) ≤
      macaulay (u+2) (a+b))
    (d : ℕ) (A B : Family)
    (ha : ∀ w ∈ A, w.card = d + 1) (hb : ∀ w ∈ B, w.card = d + 2)
    (hs : ∀ y w, y ::ₘ w ∈ B → w ∈ A) : B.card ≤ macaulay (d + 1) A.card := by
  by_cases he : B = ∅
  · simp [he]
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < z.card by rw [hb z hz]; omega)
  obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hy
  have hw := hs y w hz
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < w.card by rw [ha w hw]; omega)
  have hsub : without A x ⊂ A := by
    apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    exact ⟨w, hw, fun h ↦ (mem_without.mp h).2 hx⟩
  have hleft := bound hM d (without A x) (without B x)
    (fun a h ↦ ha a (mem_without.mp h).1)
    (fun a h ↦ hb a (mem_without.mp h).1)
    (fun i a h ↦ mem_without.mpr
      ⟨hs i a (mem_without.mp h).1,
        fun h' ↦ (mem_without.mp h).2 (Multiset.mem_cons_of_mem h')⟩)
  have hright : (divide B x).card ≤ A.card :=
    Finset.card_le_card (fun a h ↦ hs x a (mem_divide.mp h))
  rw [← split_card B x, ← split_card A x]
  rw [← split_card A x] at hright
  cases d with
  | zero =>
    have hpos : 0 < (divide A x).card :=
      Finset.card_pos.mpr ⟨w.erase x, mem_divide.mpr (by rwa [Multiset.cons_erase hx])⟩
    exact (Nat.add_le_add hleft hright).trans (start _ _ hpos)
  | succ d =>
    have hdiv : (divide B x).card ≤ macaulay (d + 1) (divide A x).card := by
      apply bound hM d
      · intro a h
        exact Nat.succ.inj ((Multiset.card_cons x a).symm.trans (ha _ (mem_divide.mp h)))
      · intro a h
        exact Nat.succ.inj ((Multiset.card_cons x a).symm.trans (hb _ (mem_divide.mp h)))
      · intro i a h
        apply mem_divide.mpr
        apply hs i
        rw [Multiset.cons_swap]
        exact mem_divide.mp h
    exact (Nat.add_le_add hleft (le_min hright hdiv)).trans (hM _ _ _)
termination_by (d, A.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_lt_card hsub)
  · exact Prod.Lex.left _ _ (by omega)

end ShadowBound

theorem StandardSet.admissible {H : HF} {S : Finset (Multiset ℕ)}
    (hs : StandardSet H S) (hw : wellFormed H = true)
    (hM : ∀ u a b : ℕ, macaulay (u+2) a + min (a+b) (macaulay (u+1) b) ≤
      macaulay (u+2) (a+b)) : Admissible H := by
  refine Bool.and_eq_true_iff.mpr ⟨hw, List.all_eq_true.mpr ?_⟩
  intro d _
  apply decide_eq_true
  rw [← hs.2.2, ← hs.2.2]
  apply ShadowBound.bound hM
  · exact fun _ h ↦ (Finset.mem_filter.mp h).2
  · exact fun _ h ↦ (Finset.mem_filter.mp h).2
  · intro y w h
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hs.2.1 w {y} ?_, ?_⟩
    · rwa [add_comm, Multiset.singleton_add]
    · exact Nat.succ.inj ((Multiset.card_cons y w).symm.trans he)

end HilbertModality
