import HilbertModality.CountFamilies
import HilbertModality.OneShape

/-!
# Counting rows A–G by length

Each row is an image of its index set in the set of Hilbert functions. The tag reads
only a short prefix, except for the isolated sequences. Recovering the block lengths
gives injectivity even when two indices give the same total length.
-/
noncomputable section
namespace HilbertModality.Counts

def rowTag : HF → ℕ
  | 1 :: 2 :: 2 :: _ => 1
  | 1 :: 2 :: 3 :: 2 :: _ => 2
  | 1 :: 2 :: 3 :: 3 :: _ => 3
  | [1,2,3,4,1] => 4
  | 1 :: 2 :: 3 :: 4 :: 5 :: _ => 5
  | 1 :: 2 :: 3 :: 4 :: 4 :: _ => 6
  | 1 :: 3 :: 2 :: _ => 7
  | 1 :: 4 :: 2 :: _ => 8
  | 1 :: 3 :: 3 :: _ => 9
  | [1,3,4,5] => 10
  | [1,3,5,7,9] => 11
  | [1,3,6,1] => 12
  | [1,3,6,9] => 13
  | [1,4,8] => 14
  | [1,4,9,16] => 15
  | _ => 0

def domA : Set Pair := {p | 3 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2+3 ≤ 2*p.1}
def domB : Set Pair := {p | InRowB p.1 p.2}
def domC : Set Triple := {p | InRowC p.1 p.2.1 p.2.2}
def domE : Set Pair := {p | 3 ≤ p.1 ∧
  ((p.2 = 0 ∧ p.1 % 3 = 2) ∨ (0 < p.2 ∧ p ≠ (3,1) ∧ p ≠ (4,2) ∧
    (p.2 < 3 ∨ 2*p.1 < p.2+7)))}
def domF : Set Pair := {p | 1 ≤ p.1 ∧ (p.1 = 1 ∨ p.2 = 0)}

def makeA (p : Pair) : HF := [1] ++ block 2 p.1 ++ block 1 p.2
def makeB (p : Pair) : HF := [1,2,3] ++ block 2 (p.1-2) ++ block 1 p.2
def makeC (p : Triple) : HF := [1,2] ++ block 3 p.1 ++ block 2 p.2.1 ++ block 1 p.2.2
def makeE (p : Pair) : HF := narrow p.1 p.2
def makeF (p : Pair) : HF := [1,4] ++ block 2 p.1 ++ block 1 p.2

def A : Set HF := makeA '' domA
def B : Set HF := makeB '' domB
def C : Set HF := makeC '' domC
def D : Set HF := {([1,2,3,4,1] : HF)} ∪ tailOf [1,2,3,4,5] '' Set.Ici 2 ∪
  (fun u ↦ [1,2,3,4] ++ block 4 u) '' Set.Icc 1 4
def E : Set HF := makeE '' domE
def F : Set HF := makeF '' domF
def G : Set HF := tailOf [1,3,3] '' Set.univ ∪ {([1,3,4,5] : HF)} ∪ {([1,3,5,7,9] : HF)} ∪
  {([1,3,6,1] : HF)} ∪ {([1,3,6,9] : HF)} ∪ {([1,4,8] : HF)} ∪ {([1,4,9,16] : HF)}

def oneList : Set HF := A ∪ B ∪ C ∪ D ∪ E ∪ F ∪ G

def exceptRay (a j d l : ℕ) := bit (a ≤ l ∧ (l-a) % j = 0 ∧ l ≠ d)

def numA := stair 9

def numB (l : ℕ) :=
  (point 8 l + (point 9 l + point 11 l)) +
  ((point 10 l + (point 11 l + ray 13 1 l)) +
  ((point 12 l + ray 17 1 l) +
  ((ray 14 2 l + (ray 15 2 l + exceptRay 16 2 18 l)) + (ray 19 4 l + stair 21 l))))

def numC (l : ℕ) :=
  ray 18 3 l + ((ray 11 1 l + exceptRay 14 1 15 l) + (ray 13 1 l + exceptRay 13 2 15 l))

def numD (l : ℕ) :=
  point 11 l + ray 17 1 l + (point 14 l + (point 18 l + (point 22 l + point 26 l)))

def numE (l : ℕ) :=
  ray 12 6 l + (ray 10 1 l + ((point 11 l + ray 13 1 l) + (ray 13 1 l + stair 16 l)))

def numF (l : ℕ) := ray 7 1 l + ray 9 2 l

def numG (l : ℕ) :=
  ray 7 1 l + point 13 l + point 25 l + point 11 l + point 19 l + point 13 l + point 30 l

def numOne (l : ℕ) := numA l + numB l + numC l + numD l + numE l + numF l + numG l

/-- The indexed families agree separately with the row tests of the classification. -/
def accepted (test : HF → Bool) : Set HF := {H | test H = true}

theorem accepted_A : accepted rowA = A := by
  ext H
  constructor
  · intro h
    change rowA H = true at h
    simp only [rowA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hk,hs⟩,hr⟩,hh⟩ := h
    exact ⟨(H.tail.count 2,H.tail.count 1), ⟨hk,hs,hr⟩, hh.symm⟩
  rintro ⟨⟨k,s⟩, h, rfl⟩
  obtain ⟨hk,hs,hr⟩ := show 3 ≤ k ∧ 2 ≤ s ∧ s+3 ≤ 2*k from h
  simp [accepted, rowA, makeA, block, List.count_replicate, hk, hs, hr]

theorem accepted_B : accepted rowB = B := by
  ext H
  constructor
  · intro h
    change rowB H = true at h
    simp only [rowB, Bool.and_eq_true, beq_iff_eq, bRange_iff_indices] at h
    refine ⟨((H.drop 3).count 2 + 2,(H.drop 3).count 1), h.1, ?_⟩
    simpa only [makeB, Nat.add_sub_cancel] using h.2.symm
  rintro ⟨⟨k,s⟩, h, rfl⟩
  change InRowB k s at h
  have hk : 2 ≤ k := by unfold InRowB at h; omega
  simp [accepted, rowB, makeB, block, List.count_replicate, Nat.sub_add_cancel hk,
    bRange_iff_indices.mpr h]

theorem accepted_C : accepted rowC = C := by
  ext H
  constructor
  · intro h
    change rowC H = true at h
    simp only [rowC, Bool.and_eq_true, beq_iff_eq, cRange_iff_indices] at h
    exact ⟨((H.drop 2).count 3,(H.drop 2).count 2,(H.drop 2).count 1), h.1, h.2.symm⟩
  rintro ⟨⟨m,b,s⟩, h, rfl⟩
  change InRowC m b s at h
  simp [accepted, rowC, makeC, block, List.count_replicate, cRange_iff_indices.mpr h]

theorem accepted_D : accepted rowD = D := by
  ext H
  constructor
  · intro h
    simp only [accepted, Set.mem_setOf_eq, rowD, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (h | ⟨hs,h⟩) | ⟨⟨hu,hv⟩,h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨(H.drop 5).length, hs, h.symm⟩)
    exact .inr ⟨(H.drop 4).length, ⟨hu,hv⟩, h.symm⟩
  simp only [D, Set.mem_union, Set.mem_singleton_iff]
  rintro ((rfl | ⟨s,hs,rfl⟩) | ⟨u,hu,rfl⟩)
  · exact (by decide : rowD [1,2,3,4,1] = true)
  · change 2 ≤ s at hs
    simp [accepted, rowD, tailOf, block, hs]
  simp [accepted, rowD, block, hu.1, hu.2]

theorem accepted_E : accepted rowE = E := by
  ext H
  constructor
  · intro h
    change rowE H = true at h
    have hh := h
    simp only [rowE, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
    obtain ⟨k,s,hk,rfl⟩ : ∃ k s, 3 ≤ k ∧ H = narrow k s := ⟨_,_,hh.1⟩
    exact ⟨(k,s), ⟨hk, (rowE_iff_indices hk).mp h⟩, rfl⟩
  rintro ⟨⟨k,s⟩, h, rfl⟩
  exact (rowE_iff_indices h.1).mpr h.2

theorem accepted_F : accepted rowF = F := by
  ext H
  constructor
  · intro h
    simp only [accepted, Set.mem_setOf_eq, rowF, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨((H.drop 2).count 2,(H.drop 2).count 1), h.1, h.2.symm⟩
  rintro ⟨⟨t,s⟩, h, rfl⟩
  obtain ⟨ht,hs⟩ := show 1 ≤ t ∧ (t = 1 ∨ s = 0) from h
  simp [accepted, rowF, makeF, block, List.count_replicate, ht, hs, show t ≠ 0 by omega]

theorem accepted_G : accepted rowG = G := by
  ext H
  simp only [G, Set.mem_union, Set.mem_singleton_iff, or_assoc]
  constructor
  · intro h
    simp only [accepted, Set.mem_setOf_eq, rowG, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.imp_left fun he ↦ ⟨(H.drop 3).length, Set.mem_univ _, he.symm⟩
  rintro (⟨s, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [accepted, rowG, tailOf, block]
  all_goals rfl

theorem mem_oneList (H : HF) : H ∈ oneList ↔ OneShape H := by
  rw [← oneTemplate_iff_shape, one_rows_split, oneList, ← accepted_A, ← accepted_B,
    ← accepted_C, ← accepted_D, ← accepted_E, ← accepted_F, ← accepted_G]
  simp only [Set.mem_union, accepted, Set.mem_setOf_eq, LaterOneRows, or_assoc]

theorem cardA : Counted rowTag 1 1 A numA := by
  refine Counted.param (fun p ↦ 1 + 2*p.1 + p.2) ?_ ?_ ?_ ?_
  · intro l
    apply Size.interval ((l+5)/4) ((l-3)/2) (fun k ↦ (k,l-1-2*k)) Prod.fst
    · intro k hk ht
      simp only [atLength, domA, Set.mem_setOf_eq]
      simp only [true_and, and_true]
      omega
    · rintro ⟨k,s⟩ h
      simp only [atLength, domA, Set.mem_setOf_eq, Prod.mk.injEq] at *
      simp only [true_and, and_true]
      omega
    unfold numA stair
    split <;> omega
  · rintro ⟨k,s⟩ _
    simp only [makeA, List.sum_append, sum_block, List.sum_cons, List.sum_nil, one_mul, add_zero]
  · apply inj_of_decode (fun H ↦ (H.tail.count 2, H.tail.count 1))
    rintro ⟨k,s⟩ _
    simp [makeA, block, List.count_replicate]
  rintro ⟨k,s⟩ h
  have hk : 3 ≤ k := h.1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

theorem sizeB (l : ℕ) :
    Size (atLength domB (fun p ↦ 2*p.1+2+p.2) l) (numB l) := by
  unfold numB
  refine Size.cut (fun p ↦ p.1 = 3) ?_ ?_
  · refine Size.cut (fun p ↦ p.2 = 0) ?_ ?_
    · refine Size.test _ (3,0) ?_
      rintro ⟨k,s⟩
      simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
        Prod.mk.injEq, true_and, and_true]
      omega
    · refine Size.cut (fun p ↦ p.2 = 1) ?_ ?_
      · refine Size.test _ (3,1) ?_
        rintro ⟨k,s⟩
        simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega
      · refine Size.test _ (3,3) ?_
        rintro ⟨k,s⟩
        simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega
  · refine Size.cut (fun p ↦ p.1 = 4) ?_ ?_
    · refine Size.cut (fun p ↦ p.2 = 0) ?_ ?_
      · refine Size.test _ (4,0) ?_
        rintro ⟨k,s⟩
        simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega
      · refine Size.cut (fun p ↦ p.2 = 1) ?_ ?_
        · refine Size.test _ (4,1) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
        · refine Size.test _ (4,l-10) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
    · refine Size.cut (fun p ↦ p.1 = 5) ?_ ?_
      · refine Size.cut (fun p ↦ p.2 = 0) ?_ ?_
        · refine Size.test _ (5,0) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
        · refine Size.test _ (5,l-12) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
      · refine Size.cut (fun p ↦ p.2 ≤ 2) ?_ ?_
        · refine Size.cut (fun p ↦ p.2 = 0) ?_ ?_
          · refine Size.test _ ((l-2)/2,0) ?_
            rintro ⟨k,s⟩
            simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
              Prod.mk.injEq, true_and, and_true]
            omega
          · refine Size.cut (fun p ↦ p.2 = 1) ?_ ?_
            · refine Size.test _ ((l-3)/2,1) ?_
              rintro ⟨k,s⟩
              simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
                Prod.mk.injEq, true_and, and_true]
              omega
            · refine Size.test _ ((l-4)/2,2) ?_
              rintro ⟨k,s⟩
              simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
                Prod.mk.injEq, true_and, and_true]
              omega
        · refine Size.cut (fun p ↦ p.2 = 2*p.1-7) ?_ ?_
          · refine Size.test _ ((l+5)/4,2*((l+5)/4)-7) ?_
            rintro ⟨k,s⟩
            simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
              Prod.mk.injEq, true_and, and_true]
            omega
          · apply Size.interval 6 ((l+3)/4) (fun k ↦ (k,l-2-2*k)) Prod.fst
            · intro k hk ht
              simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
                Prod.mk.injEq, true_and, and_true]
              omega
            · rintro ⟨k,s⟩ h
              simp only [atLength, domB, InRowB, Set.mem_setOf_eq, ne_eq,
                Prod.mk.injEq, true_and, and_true] at *
              omega
            unfold stair
            split <;> omega

theorem sizeC (l : ℕ) :
    Size (atLength domC (fun p ↦ 3+3*p.1+2*p.2.1+p.2.2) l) (numC l) := by
  unfold numC
  refine Size.cut (fun p ↦ 5 ≤ p.1) ?_ ?_
  · refine Size.test _ ((l-3)/3,0,0) ?_
    rintro ⟨m,b,s⟩
    simp only [atLength, domC, InRowC, Set.mem_setOf_eq, ne_eq,
      Prod.mk.injEq, true_and, and_true]
    omega
  · refine Size.cut (fun p ↦ p.2.1 = 0) ?_ ?_
    · refine Size.cut (fun p ↦ p.1 = 2) ?_ ?_
      · refine Size.test _ (2,0,l-9) ?_
        rintro ⟨m,b,s⟩
        simp only [atLength, domC, InRowC, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega
      · refine Size.test _ (3,0,l-12) ?_
        rintro ⟨m,b,s⟩
        simp only [atLength, domC, InRowC, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega
    · refine Size.cut (fun p ↦ p.2.1 = 1) ?_ ?_
      · refine Size.test _ (2,1,l-11) ?_
        rintro ⟨m,b,s⟩
        simp only [atLength, domC, InRowC, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega
      · refine Size.test _ (2,(l-9)/2,0) ?_
        rintro ⟨m,b,s⟩
        simp only [atLength, domC, InRowC, Set.mem_setOf_eq, ne_eq,
          Prod.mk.injEq, true_and, and_true]
        omega

theorem sizeE (l : ℕ) :
    Size (atLength domE (fun p ↦ 2*p.1+2+p.2) l) (numE l) := by
  unfold numE
  refine Size.cut (fun p ↦ p.2 = 0) ?_ ?_
  · refine Size.test _ ((l-2)/2,0) ?_
    rintro ⟨k,s⟩
    simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
      Prod.mk.injEq, true_and, and_true]
    omega
  · refine Size.cut (fun p ↦ p.1 = 3) ?_ ?_
    · refine Size.test _ (3,l-8) ?_
      rintro ⟨k,s⟩
      simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
        Prod.mk.injEq, true_and, and_true]
      omega
    · refine Size.cut (fun p ↦ p.1 = 4) ?_ ?_
      · refine Size.cut (fun p ↦ p.2 = 1) ?_ ?_
        · refine Size.test _ (4,1) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
        · refine Size.test _ (4,l-10) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
      · refine Size.cut (fun p ↦ p.2 ≤ 2) ?_ ?_
        · refine Size.test _ ((l-3)/2,l-2-2*((l-3)/2)) ?_
          rintro ⟨k,s⟩
          simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
            Prod.mk.injEq, true_and, and_true]
          omega
        · apply Size.interval 5 ((l+4)/4) (fun k ↦ (k,l-2-2*k)) Prod.fst
          · intro k hk ht
            simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
              Prod.mk.injEq, true_and, and_true]
            omega
          · rintro ⟨k,s⟩ h
            simp only [atLength, domE, Set.mem_setOf_eq, ne_eq,
              Prod.mk.injEq, true_and, and_true] at *
            omega
          unfold stair
          split <;> omega

theorem cardB : Counted rowTag 2 2 B numB := by
  refine Counted.param _ sizeB ?_ ?_ ?_
  · rintro ⟨k,s⟩ h
    simp only [domB, Set.mem_setOf_eq, InRowB] at h
    simp only [makeB, List.sum_append, sum_block, List.sum_cons, List.sum_nil]
    omega
  · apply inj_of_decode (fun H ↦ ((H.drop 3).count 2 + 2, (H.drop 3).count 1))
    rintro ⟨k,s⟩ h
    simp only [domB, Set.mem_setOf_eq, InRowB] at h
    have hk : 2 ≤ k := by omega
    simp [makeB, block, List.count_replicate, Nat.sub_add_cancel hk]
  rintro ⟨k,s⟩ h
  simp only [domB, Set.mem_setOf_eq, InRowB] at h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
  rfl

theorem cardC : Counted rowTag 3 3 C numC := by
  refine Counted.param _ sizeC ?_ ?_ ?_
  · rintro ⟨m,b,s⟩ _
    simp only [makeC, List.sum_append, sum_block, List.sum_cons, List.sum_nil, one_mul]
    rfl
  · apply inj_of_decode (fun H ↦
      ((H.drop 2).count 3, (H.drop 2).count 2, (H.drop 2).count 1))
    rintro ⟨m,b,s⟩ _
    simp [makeC, block, List.count_replicate]
  rintro ⟨m,b,s⟩ h
  simp only [domC, Set.mem_setOf_eq, InRowC] at h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  rfl

theorem cardE : Counted rowTag 7 7 E numE := by
  refine Counted.param _ sizeE ?_ ?_ ?_
  · rintro ⟨k,s⟩ h
    have hk : 3 ≤ k := h.1
    simp only [makeE, narrow, List.sum_append, sum_block, List.sum_cons, List.sum_nil]
    omega
  · apply inj_of_decode (fun H ↦ ((H.drop 2).count 2 + 1, (H.drop 2).count 1))
    rintro ⟨k,s⟩ h
    have hk : 3 ≤ k := h.1
    simp [makeE, narrow, block, List.count_replicate, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rintro ⟨k,s⟩ h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k from h.1)
  rfl

theorem cardF : Counted rowTag 8 8 F numF := by
  refine Counted.param (fun p ↦ 5+2*p.1+p.2) ?_ ?_ ?_ ?_
  · intro l
    unfold numF
    refine Size.cut (fun p ↦ p.1 = 1) ?_ ?_
    · refine Size.test _ (1,l-7) ?_
      rintro ⟨k,s⟩
      simp only [atLength, domF, Set.mem_setOf_eq, Prod.mk.injEq]
      omega
    refine Size.test _ ((l-5)/2,0) ?_
    rintro ⟨k,s⟩
    simp only [atLength, domF, Set.mem_setOf_eq, Prod.mk.injEq]
    omega
  · rintro ⟨t,s⟩ _
    simp only [makeF, List.sum_append, sum_block, List.sum_cons, List.sum_nil, one_mul]
    rfl
  · apply inj_of_decode (fun H ↦ ((H.drop 2).count 2, (H.drop 2).count 1))
    rintro ⟨t,s⟩ _
    simp [makeF, block, List.count_replicate]
  rintro ⟨t,s⟩ h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t from h.1)
  rfl

theorem cardD : Counted rowTag 4 6 D numD := by
  have h₁ : Counted rowTag 4 4 {([1,2,3,4,1] : HF)} (point 11) :=
    Counted.fixed _ _
  have h₂ : Counted rowTag 5 5 (tailOf [1,2,3,4,5] '' Set.Ici 2) (ray 17 1) :=
    countTail 2 (fun _ ↦ Iff.rfl) rfl (fun _ _ ↦ rfl)
  apply (h₁.join h₂).join (c := 6) (d := 6)
    (K := fun l ↦ point 14 l + (point 18 l + (point 22 l + point 26 l)))
  refine Counted.param (fun u ↦ 10 + 4*u) ?_ ?_ ?_ ?_
  · intro l
    refine Size.cut (fun u ↦ u = 1) ?_ (Size.cut (fun u ↦ u = 2) ?_
      (Size.cut (fun u ↦ u = 3) ?_ ?_))
    · refine Size.test _ 1 ?_
      simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
      omega
    · refine Size.test _ 2 ?_
      simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
      omega
    · refine Size.test _ 3 ?_
      simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
      omega
    refine Size.test _ 4 ?_
    simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
    omega
  · intro u _
    simp
    omega
  · apply inj_of_decode (fun L ↦ L.length - 4)
    intro u _
    simp [block]
  intro u h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h.1
  rfl

theorem cardG : Counted rowTag 9 15 G numG := by
  have h : Counted rowTag 9 9 (tailOf [1,3,3] '' Set.univ) (ray 7 1) :=
    countTail 0 (by simp) rfl (fun _ _ ↦ rfl)
  have h₁ : Counted rowTag 10 10 {([1,3,4,5] : HF)} (point 13) := Counted.fixed _ _
  have h₂ : Counted rowTag 11 11 {([1,3,5,7,9] : HF)} (point 25) := Counted.fixed _ _
  have h₃ : Counted rowTag 12 12 {([1,3,6,1] : HF)} (point 11) := Counted.fixed _ _
  have h₄ : Counted rowTag 13 13 {([1,3,6,9] : HF)} (point 19) := Counted.fixed _ _
  have h₅ : Counted rowTag 14 14 {([1,4,8] : HF)} (point 13) := Counted.fixed _ _
  have h₆ : Counted rowTag 15 15 {([1,4,9,16] : HF)} (point 30) := Counted.fixed _ _
  exact (((((h.join h₁).join h₂).join h₃).join h₄).join h₅).join h₆

theorem one_counted : Counted rowTag 1 15 oneList numOne :=
  (((((cardA.join cardB).join cardC).join cardD).join cardE).join cardF).join cardG

theorem one_eq : exactly 1 = oneList := by
  ext H
  rw [mem_oneList]
  exact ⟨fun h ↦ (modality_one_iff_shape h.1).mp h.2,
    fun h ↦ ⟨admissible_templates (.inr (oneTemplate_of_shape h)),
      (oneTemplate_of_shape h).modality⟩⟩

theorem size_one (l : ℕ) : Size (fiber (exactly 1) l) (numOne l) :=
  one_eq.symm ▸ one_counted.size l

theorem g_eq (l : ℕ) : g l = numOne l := (size_one l).card

end HilbertModality.Counts
