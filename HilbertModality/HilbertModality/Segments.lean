import HilbertModality.Growth
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Initial segments of weakly decreasing monomial words in each degree. -/
namespace HilbertModality.Lex
open Nat

/-- The full degree d on the variables with indices less than n. -/
def box : ℕ → ℕ → Finset (Multiset ℕ)
  | _, 0 => {0}
  | 0, _+1 => ∅
  | n+1, d+1 => box n (d+1) ∪ (box (n+1) d).image (Multiset.cons n)
termination_by n d => n + d

theorem mem_box {a : Multiset ℕ} {n d : ℕ} :
    a ∈ box n d ↔ a.card = d ∧ ∀ i ∈ a, i < n := by
  induction d generalizing n a with
  | zero =>
    rw [box, Finset.mem_singleton, Multiset.card_eq_zero]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, And.left⟩
  | succ d ih =>
    induction n generalizing a with
    | zero =>
      simp only [box, Finset.notMem_empty, false_iff]
      rintro ⟨hc, he⟩
      obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hc]; omega)
      exact Nat.not_lt_zero _ (he i hi)
    | succ n hn =>
      rw [box, Finset.mem_union, Finset.mem_image, hn]
      constructor
      · rintro (⟨hc, ha⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨hc, fun i hi ↦ Nat.lt_succ_of_lt (ha i hi)⟩
        · obtain ⟨hc, he⟩ := ih.mp hb
          refine ⟨by simp [hc], fun i hi ↦ ?_⟩
          rcases Multiset.mem_cons.mp hi with rfl | hi
          · exact Nat.lt_succ_self _
          exact he i hi
      · rintro ⟨hc, he⟩
        by_cases ha : n ∈ a
        · obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem ha
          refine Or.inr ⟨b, ih.mpr ⟨?_, fun i hi ↦ he _ (Multiset.mem_cons_of_mem hi)⟩, rfl⟩
          exact Nat.succ.inj ((Multiset.card_cons n b).symm.trans hc)
        · refine Or.inl ⟨hc, fun i hi ↦ ?_⟩
          exact lt_of_le_of_ne (Nat.le_of_lt_succ (he i hi)) (fun h ↦ ha (h ▸ hi))

/-- The greedy segment consists of a full block and one partial block. -/
def seg : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, h => if h = 0 then ∅ else {0}
  | d+1, h => box (base d h) (d + 1) ∪ (seg d (rem d h)).image (Multiset.cons (base d h))

theorem degree {a : Multiset ℕ} {d h : ℕ} (ha : a ∈ seg d h) : a.card = d := by
  induction d generalizing a h with
  | zero =>
    rw [seg] at ha
    split at ha
    · contradiction
    · rw [Finset.mem_singleton.mp ha]; rfl
  | succ d ih =>
    rw [seg, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with ha | ⟨b, hb, rfl⟩
    · exact (mem_box.mp ha).1
    · rw [Multiset.card_cons, ih hb]

theorem seg_bounded {h n d : ℕ} (hle : h ≤ multichoose n d) : seg d h ⊆ box n d := by
  induction d generalizing h n with
  | zero =>
    rw [seg, box]
    split <;> simp
  | succ d ih =>
    have hb := (multi_strict d).le_iff_le.mp ((lower _ _).trans hle)
    intro a ha
    rw [seg, Finset.mem_union, Finset.mem_image] at ha
    apply mem_box.mpr
    rcases ha with ha | ⟨b, hmem, rfl⟩
    · exact ⟨(mem_box.mp ha).1, fun i hi ↦ lt_of_lt_of_le ((mem_box.mp ha).2 i hi) hb⟩
    have hbn : base d h < n := by
      by_contra! hge
      have hr : rem d h = 0 := Nat.sub_eq_zero_of_le
        (hle.trans ((multi_strict d).monotone hge))
      rw [hr] at hmem
      have h0 : ∀ t, seg t 0 = ∅ := by
        intro t
        induction t with
        | zero => simp [seg]
        | succ t ht =>
          rw [seg, show rem t 0 = 0 by simp [rem], ht,
            show base t 0 = 0 from base_eq (by simp) (by simp), box]
          simp
      rw [h0] at hmem
      contradiction
    obtain ⟨hd, hv⟩ := mem_box.mp (ih (rem_lt d h).le hmem)
    refine ⟨by simp [hd], fun i hi ↦ ?_⟩
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact hbn
    · exact lt_of_lt_of_le (hv i hi) hbn

end HilbertModality.Lex
