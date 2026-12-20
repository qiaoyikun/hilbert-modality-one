import HilbertModality.CountPascal
import HilbertModality.CountOneRows

/-!
# Distinct Hilbert functions of modality zero

We count the field and F1–F12, using a prefix tag to separate the families and
an inverse to each parametrization. The admissibility and modality assertions
follow from the classification.
-/
noncomputable section
namespace HilbertModality.Counts

def binaryTag : HF → ℕ
  | 1 :: _ => 5
  | 4 :: 1 :: _ => 6
  | 2 :: _ => 7
  | 3 :: _ => 8
  | _ => 1

def ternaryTag : ℕ → HF → ℕ
  | 2, 2 :: _ => 10
  | 2, _ => 9
  | 4, _ => 11
  | 5, _ => 12
  | 6, 1 :: _ => 13
  | _, _ => 1

def finiteTag : HF → ℕ
  | [1] => 0
  | 1 :: n :: z :: L =>
    if n = 1 then 1 else if z = 1 then 2 else
    if n = 2 then (if z = 2 then 4 else binaryTag L) else
    if z+1 = (n+1).choose 2 ∧ L = [] then 3 else
    if n = 3 then ternaryTag z L else 1
  | _ => 1

def F1 : Set HF := (fun p : Pair ↦ fullSequence p.1 p.2) '' fullDomain
def F2 : Set HF := (fun p : Pair ↦ tailOf [1,p.1] p.2) '' {p | 2 ≤ p.1 ∧ 1 ≤ p.2}
def F3 : Set HF := (fun n ↦ [1,n,(n+1).choose 2 - 1]) '' Set.Ici 3

def dom4 : Set Pair := {p | 1 ≤ p.1 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ 2*p.1 ≤ p.2)}
def make4 (p : Pair) : HF := [1,2] ++ block 2 p.1 ++ block 1 p.2
def F4 : Set HF := make4 '' dom4
def F5 : Set HF := tailOf [1,2,3] '' Set.Ici 1
def F6 : Set HF := tailOf [1,2,3,4] '' Set.Ici 2
def F7 : Set HF := tailOf [1,2,3,2] '' {s | s = 2 ∨ 4 ≤ s}
def F8 : Set HF := (fun u ↦ [1,2,3] ++ block 3 u) '' Set.Icc 1 3
def F9 : Set HF := tailOf [1,3,2] '' Set.univ
def F10 : Set HF := (fun t ↦ [1,3] ++ block 2 t) '' {t | 2 ≤ t ∧ t % 3 ≠ 1}
def F11 : Set HF := {([1,3,4] : HF)} ∪ {([1,3,5,7] : HF)}
def F12 : Set HF := tailOf [1,3,6] '' Set.Ici 2
def finiteList : Set HF :=
  {([1] : HF)} ∪ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 ∪ F7 ∪ F8 ∪ F9 ∪ F10 ∪ F11 ∪ F12

def num4 (l : ℕ) := bit (5 ≤ l) + (l-3)/4

def num10 (l : ℕ) := bit (8 ≤ l ∧ l%2 = 0 ∧ l%6 ≠ 0)

/-- The finite count with ordered nontrivial Pascal pairs and the square term removed. -/
def plain (l : ℕ) :=
  point 1 l + trivialCount l + (l-3) + num4 l + ray 7 1 l + ray 12 1 l +
  (point 10 l + ray 12 1 l) + (point 9 l + (point 12 l + point 15 l)) +
  ray 6 1 l + num10 l + (point 8 l + point 16 l) + ray 12 1 l

def squareCount (l : ℕ) := bit (9 ≤ l ∧ Q l = 1)
def numFinite (l : ℕ) := plain l + ordered l + squareCount l

theorem full_length (n e : ℕ) : (fullSequence n e).sum = pascal n e := by
  induction e with
  | zero => simp [fullSequence, pascal]
  | succ e ih =>
    have h : fullSequence n (e+1) = fullSequence n e ++ [(n+e).choose (e+1)] := by
      simp [fullSequence, List.range_succ]
    rw [h, List.sum_append, ih]
    simp [pascal, Nat.choose_succ_succ, ← add_assoc]

theorem full_start (n e : ℕ) :
    fullSequence n (e+1) = 1 :: n :: (List.range e).map
      (fun i ↦ (n+(i+1)).choose (i+2)) := by
  simp [fullSequence, List.range_succ_eq_map, Function.comp_def]

theorem full_tag (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) :
    finiteTag (fullSequence n e) = 1 := by
  cases e with
  | zero => omega
  | succ e =>
    rw [full_start]
    cases e with
    | zero => rfl
    | succ e =>
      simp only [List.range_succ_eq_map, List.map_cons, finiteTag]
      by_cases h1 : n = 1
      · rw [if_pos h1]
      by_cases h2 : n = 2
      · subst n
        rcases e with _ | _ | _
        · rfl
        · rfl
        simp only [List.range_succ_eq_map, List.map_cons]
        rfl
      by_cases h3 : n = 3
      · subst n
        cases e
        · rfl
        simp only [List.range_succ_eq_map, List.map_cons]
        rfl
      have hh : 6 ≤ (n+1).choose 2 :=
        Nat.choose_le_choose 2 (show 4 ≤ n+1 by omega)
      simp [h1, h2, h3, show (n+1).choose 2 ≠ 1 by omega]

theorem cardF1 : Counted finiteTag 1 1 F1 (fun l ↦ ordered l + trivialCount l) := by
  refine Counted.param _ full_size ?_ ?_ ?_
  · exact fun p _ ↦ full_length _ _
  · apply inj_of_decode (fun H ↦ (embDim H, lastDegree H))
    rintro ⟨n,e⟩ ⟨_, he⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e from he)
    simp [full_start, embDim, coeff, lastDegree]
  exact fun p h ↦ full_tag _ _ h.1 h.2

theorem cardF2 : Counted finiteTag 2 2 F2 (fun l ↦ l-3) := by
  refine Counted.param (fun p ↦ 1+p.1+p.2) ?_ ?_ ?_ ?_
  · intro l
    apply Size.interval 2 (l-2) (fun n ↦ (n,l-1-n)) Prod.fst
    · intro n hn ht
      simp only [atLength, Set.mem_setOf_eq, and_true]
      omega
    · rintro ⟨n,s⟩ h
      simp only [atLength, Set.mem_setOf_eq, Prod.mk.injEq, true_and] at *
      omega
    omega
  · intro p _
    rw [tailOf, List.sum_append, sum_block]
    simp
  · apply inj_of_decode (fun H ↦ (embDim H, H.length-2))
    rintro ⟨n,s⟩ _
    simp [tailOf, embDim, coeff, block]
  rintro ⟨n,s⟩ ⟨hn,hs⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s from hs)
  change 2 ≤ n at hn
  simp [finiteTag, tailOf, block, List.replicate_succ, show n ≠ 1 by omega]

theorem cardF3 : Counted finiteTag 3 3 F3 squareCount := by
  refine Counted.param _ missing_size ?_ ?_ ?_
  · intro n hn
    change 3 ≤ n at hn
    have hp : 6 ≤ (n+1).choose 2 :=
      Nat.choose_le_choose 2 (show 4 ≤ n+1 by omega)
    have he : (n+2).choose 2 = (n+1) + (n+1).choose 2 := by
      rw [Nat.choose_succ_succ (n+1) 1, Nat.choose_one_right]
    simp only [List.sum_cons, List.sum_nil, missing, pascal]
    omega
  · apply inj_of_decode embDim
    intro n _
    rfl
  intro n hn
  change 3 ≤ n at hn
  have hp : 6 ≤ (n+1).choose 2 :=
    Nat.choose_le_choose 2 (show 4 ≤ n+1 by omega)
  simp [finiteTag, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show (n+1).choose 2 - 1 ≠ 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ (n+1).choose 2)]

theorem cardF4 : Counted finiteTag 4 4 F4 num4 := by
  refine Counted.param (fun p ↦ 3 + 2*p.1 + p.2) ?_ ?_ ?_ ?_
  · intro l
    unfold num4
    refine Size.cut (fun p ↦ p.2 ≤ 1) ?_ ?_
    · refine Size.test _ ((l-3)/2, (l-3)%2) ?_
      rintro ⟨t,s⟩
      simp only [atLength, dom4, Set.mem_setOf_eq, Prod.mk.injEq]
      omega
    apply Size.interval 1 ((l-3)/4) (fun t ↦ (t,l-3-2*t)) Prod.fst
    · intro t ht hu
      simp only [atLength, dom4, Set.mem_setOf_eq, and_true]
      omega
    · rintro ⟨t,s⟩ h
      simp only [atLength, dom4, Set.mem_setOf_eq, Prod.mk.injEq, true_and] at *
      omega
    omega
  · intro p _
    simp only [make4, List.sum_append, sum_block, List.sum_cons, List.sum_nil, one_mul]
    rfl
  · apply inj_of_decode (fun H ↦ ((H.drop 2).count 2, (H.drop 2).count 1))
    rintro ⟨t,s⟩ _
    simp [make4, block, List.count_replicate]
  rintro ⟨t,s⟩ h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t from h.1)
  rfl

theorem cardF5 : Counted finiteTag 5 5 F5 (ray 7 1) := by
  refine countTail 1 (fun _ ↦ Iff.rfl) rfl ?_
  intro s h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s from h)
  rfl

theorem cardF6 : Counted finiteTag 6 6 F6 (ray 12 1) := by
  refine countTail 2 (fun _ ↦ Iff.rfl) rfl ?_
  intro s h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s from h)
  rfl

theorem cardF7 : Counted finiteTag 7 7 F7 (fun l ↦ point 10 l + ray 12 1 l) := by
  refine Counted.param (fun s ↦ 8+s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l
    refine Size.cut (fun s ↦ s = 2) ?_ ?_
    · refine Size.test _ 2 ?_
      simp only [atLength, Set.mem_setOf_eq]
      omega
    refine Size.test _ (l-8) ?_
    simp only [atLength, Set.mem_setOf_eq]
    omega
  · intro s _
    simp [tailOf]
    omega
  apply inj_of_decode (fun H ↦ H.length-4)
  intro s _
  simp [tailOf, block]

theorem cardF8 : Counted finiteTag 8 8 F8
    (fun l ↦ point 9 l + (point 12 l + point 15 l)) := by
  refine Counted.param (fun u ↦ 6+3*u) ?_ ?_ ?_ ?_
  · intro l
    refine Size.cut (fun u ↦ u = 1) ?_ (Size.cut (fun u ↦ u = 2) ?_ ?_)
    · refine Size.test _ 1 ?_
      simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
      omega
    · refine Size.test _ 2 ?_
      simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
      omega
    refine Size.test _ 3 ?_
    simp only [atLength, Set.mem_setOf_eq, Set.mem_Icc]
    omega
  · intro u _
    simp
    omega
  · apply inj_of_decode (fun H ↦ H.length-3)
    intro u _
    simp [block]
  intro u h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' h.1
  rfl

theorem cardF9 : Counted finiteTag 9 9 F9 (ray 6 1) := by
  refine countTail 0 (by simp) rfl ?_
  intro s _
  cases s <;> rfl

theorem cardF10 : Counted finiteTag 10 10 F10 num10 := by
  refine Counted.param (fun t ↦ 4+2*t) ?_ ?_ ?_ ?_
  · intro l
    refine Size.test _ ((l-4)/2) ?_
    simp only [atLength, Set.mem_setOf_eq]
    omega
  · intro t _
    simp
    omega
  · apply inj_of_decode (fun H ↦ H.length-2)
    intro t _
    simp [block]
  intro t h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' h.1
  rfl

theorem cardF11 : Counted finiteTag 11 12 F11 (fun l ↦ point 8 l + point 16 l) := by
  have h : Counted finiteTag 11 11 {([1,3,4] : HF)} (point 8) := Counted.fixed _ _
  exact h.join (Counted.fixed (tag := finiteTag) (i := 12) [1,3,5,7] 16)

theorem cardF12 : Counted finiteTag 13 13 F12 (ray 12 1) := by
  refine countTail 2 (fun _ ↦ Iff.rfl) rfl ?_
  intro s hs
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s from hs)
  rfl

theorem finite_counted : Counted finiteTag 0 13 finiteList numFinite := by
  have h : Counted finiteTag 0 0 {([1] : HF)} (point 1) := Counted.fixed _ _
  have h₄ := (((h.join cardF1).join cardF2).join cardF3).join cardF4
  have h₈ := (((h₄.join cardF5).join cardF6).join cardF7).join cardF8
  have h₁₂ := (((h₈.join cardF9).join cardF10).join cardF11).join cardF12
  apply h₁₂.congr
  intro l
  unfold numFinite plain
  ac_rfl

theorem mem_finiteList (H : HF) : H ∈ finiteList ↔ FiniteShape H := by
  simp only [finiteList, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12,
    Set.mem_union, Set.mem_singleton_iff, or_assoc]
  constructor
  · rintro (rfl | ⟨⟨n,e⟩, h, rfl⟩ | ⟨⟨n,s⟩, h, rfl⟩ | ⟨n, h, rfl⟩ |
      ⟨⟨t,s⟩, h, rfl⟩ | ⟨s, h, rfl⟩ | ⟨s, h, rfl⟩ | ⟨s, h, rfl⟩ |
      ⟨u, h, rfl⟩ | ⟨s, _, rfl⟩ | ⟨t, h, rfl⟩ | rfl | rfl | ⟨s, h, rfl⟩)
    · exact .field
    · exact .f1 _ _ h.1 h.2
    · exact .f2 _ _ h.1 h.2
    · exact .f3 _ h
    · exact .f4 _ _ h.1 h.2
    · exact .f5 _ h
    · exact .f6 _ h
    · exact .f7 _ h
    · exact .f8 _ h.1 h.2
    · exact .f9 _
    · exact .f10 _ h.1 h.2
    · exact .f11a
    · exact .f11b
    exact .f12 _ h
  intro h
  cases h with
  | field => exact .inl rfl
  | f1 n e hn he =>
    right; left
    exact ⟨(n,e), ⟨hn,he⟩, rfl⟩
  | f2 n s hn hs =>
    iterate 2 right
    exact .inl ⟨(n,s), ⟨hn,hs⟩, rfl⟩
  | f3 n hn =>
    iterate 3 right
    exact .inl ⟨n, hn, rfl⟩
  | f4 t s ht hs =>
    iterate 4 right
    exact .inl ⟨(t,s), ⟨ht,hs⟩, rfl⟩
  | f5 s hs =>
    iterate 5 right
    exact .inl ⟨s,hs,rfl⟩
  | f6 s hs =>
    iterate 6 right
    exact .inl ⟨s,hs,rfl⟩
  | f7 s hs =>
    iterate 7 right
    exact .inl ⟨s,hs,rfl⟩
  | f8 u hl hu =>
    iterate 8 right
    exact .inl ⟨u,⟨hl,hu⟩,rfl⟩
  | f9 s =>
    iterate 9 right
    exact .inl ⟨s, Set.mem_univ _, rfl⟩
  | f10 t ht hm =>
    iterate 10 right
    exact .inl ⟨t, ⟨ht,hm⟩, rfl⟩
  | f11a | f11b => simp
  | f12 s hs =>
    iterate 13 right
    exact ⟨s,hs,rfl⟩

theorem zero_eq : exactly 0 = finiteList := by
  ext H
  rw [mem_finiteList]
  constructor
  · exact fun h ↦ ((finiteClassification H h.1).mp h.2).shape
  intro h
  have ht := finiteTemplate_of_shape h
  have ha := admissible_templates (.inl ht)
  exact ⟨ha, (finiteClassification H ha).mpr ht⟩

theorem size_zero (l : ℕ) : Size (fiber (exactly 0) l) (numFinite l) :=
  zero_eq.symm ▸ finite_counted.size l

theorem f_eq (l : ℕ) : f l = numFinite l := (size_zero l).card

def finiteClasses : Set HF := {H | Admissible H ∧ FinitelyManyClasses H}

theorem finiteClasses_eq : finiteClasses = exactly 0 := by
  ext H
  exact and_congr_right fun h ↦ (finitenessCriterion H h).symm

theorem threshold_eq : atMostOne = exactly 0 ∪ exactly 1 := by
  rw [zero_eq, one_eq]
  ext H
  rw [Set.mem_union, mem_finiteList, mem_oneList]
  constructor
  · exact fun h ↦ (modality_at_most_one_iff_shape h.1).mp h.2
  intro h
  have ha := admissible_templates (H := H) (h.imp finiteTemplate_of_shape oneTemplate_of_shape)
  exact ⟨ha, (modality_at_most_one_iff_shape ha).mpr h⟩

theorem size_threshold (l : ℕ) : Size (fiber atMostOne l) (f l + g l) := by
  have hd : Disjoint (fiber (exactly 0) l) (fiber (exactly 1) l) :=
    Set.disjoint_left.mpr fun _ h₀ h₁ ↦ h₀.1.2.2 h₁.1.2.1
  rw [threshold_eq, f_eq, g_eq]
  apply ((size_zero l).union (size_one l) hd).change _ rfl
  intro H
  simp only [fiber, atLength, Set.mem_setOf_eq, Set.mem_union, or_and_right]

theorem a_eq (l : ℕ) : a l = f l + g l := (size_threshold l).card

end HilbertModality.Counts
