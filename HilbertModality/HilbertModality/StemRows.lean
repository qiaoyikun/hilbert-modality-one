import HilbertModality.RowTail
import HilbertModality.RowWeight

/-! Three generators, three quadratic outputs, and at most two cubic outputs. -/
noncomputable section
namespace HilbertModality.Rows.Stem
open Multiset

structure Shape (H : HF) : Prop where
  adm : Admissible H
  first : coeff H 1 = 3
  second : coeff H 2 = 3
  third : coeff H 3 ≤ 2
  len : 3 ≤ lastDegree H

def R : Row := delta {1,1} - delta {2,2}
def T (c : ℂ) : Row := delta {1,2} + c • delta {2,2}
def P (k : ℕ) : W := replicate k 0
def M (k : ℕ) : W := 1 ::ₘ P (k-1)

def stem (H : HF) (c : ℂ) (k : ℕ) : Row :=
  delta (P k) + if k = lastDegree H then T c else 0

def data (H : HF) (c : ℂ) (k : ℕ) : Set Row :=
  if lastDegree H < k then ∅ else
  if k = 1 then plain (Lex.box 3 1) else
  if k = 2 then {delta (P 2),delta (M 2),R} else
  if coeff H k = 2 then {stem H c k,delta (M k)} else {stem H c k}

section
variable {H : HF} {k : ℕ} {c : ℂ} (h : Shape H)

@[simp] theorem pc (k : ℕ) : (P k).card = k := card_replicate _ _
theorem mc (hk : 0 < k) : (M k).card = k := by rw [M,card_cons,pc];omega
theorem pm (k : ℕ) : P k ≠ M k := by
  intro he
  have h₁ : 1 ∈ P k := he ▸ mem_cons_self _ _
  simp [P,mem_replicate] at h₁

theorem sr : Supported 2 R := (delta_support {1,1}).sub (delta_support {2,2})
theorem st (c : ℂ) : Supported 2 (T c) :=
  (delta_support {1,2}).add ((delta_support {2,2}).smul c)
theorem sp (k : ℕ) : Supported k (delta (P k)) := by
  simpa only [pc] using delta_support (P k)
theorem sm (hk : 0 < k) : Supported k (delta (M k)) := by
  simpa only [mc hk] using delta_support (M k)

theorem stem_at {a : W} (ha : a.card ≠ 2) :
    stem H c k a = delta (P k) a := by
  unfold stem
  split <;> simp [(st c) a ha]

theorem two_eq (i j k l : ℕ) : (i ::ₘ {j} : W) = k ::ₘ {l} ↔
    i = k ∧ j = l ∨ i = l ∧ j = k := by
  constructor
  · intro he
    have h₁ := congrArg (Multiset.count i) he
    have h₂ := congrArg (Multiset.count j) he
    simp only [count_cons,count_singleton] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    exact cons_swap _ _ _

include h
theorem low (c : ℂ) : data H c 1 = plain (Lex.box 3 1) := by
  simp [data,show ¬lastDegree H < 1 by have := h.len;omega]
theorem quad (c : ℂ) : data H c 2 = {delta (P 2),delta (M 2),R} := by
  simp [data,show ¬lastDegree H < 2 by have := h.len;omega]
theorem width (hk : 3 ≤ k) : coeff H k ≤ 2 :=
  (tail h.adm (k := 3) (by omega) (by have := h.third;omega) hk).trans h.third
omit h in
theorem rows (c : ℂ) (hk : 3 ≤ k) (he : k ≤ lastDegree H) :
    data H c k = if coeff H k = 2 then {stem H c k,delta (M k)} else {stem H c k} := by
  simp [data,not_lt.mpr he,show k ≠ 1 by omega,show k ≠ 2 by omega]
omit h in
theorem stem_mem (c : ℂ) (hk : 3 ≤ k) (he : k ≤ lastDegree H) :
    stem H c k ∈ data H c k := by
  rw [rows c hk he];split <;> simp

theorem size (c : ℂ) (hk : 0 < k) (he : k ≤ lastDegree H) :
    Sized k (coeff H k) (data H c k) := by
  by_cases h₁ : k = 1
  · subst k; rw [low h,h.first];exact box_size 3 1
  by_cases h₂ : k = 2
  · subst k
    rw [quad h,h.second]
    refine three_size (a := P 2) (b := M 2) (c := {1,1}) (pc 2) (mc (by decide)) rfl
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [P,M,R,delta,two_eq]
  have hk' : 3 ≤ k := by omega
  have hb := mc hk
  have hp : stem H c k (P k) = 1 := by
    rw [stem_at (by rw [pc];omega),delta,if_pos rfl]
  rw [rows c hk' he]
  split
  · rename_i ht
    rw [ht]
    exact two_size (pc _) hb hp
      (by rw [stem_at (by omega),delta,if_neg (Ne.symm (pm _))]) (if_neg (pm _)) (if_pos rfl)
  · rename_i ht
    rw [show coeff H k = 1 by have := pos h.adm.wellFormed hk he;have := width h hk';omega]
    exact sized_one ⟨P k,pc _,hp ▸ one_ne_zero⟩

end

variable {H : HF} {k : ℕ} {c : ℂ}

theorem shift_delta {i : ℕ} {a : W} (ha : 0 < a.card) :
    shift i (delta (i ::ₘ a)) = delta a := by
  funext b
  rw [shift_eval]
  by_cases hb : b = 0
  · simp [hb,delta,Ne.symm (card_pos.mp ha)]
  simp [hb,delta,cons_inj_right]

theorem shift_zero {i : ℕ} {a : W} (ha : i ∉ a) : shift i (delta a) = 0 := by
  funext b
  have hh : i ::ₘ b ≠ a := fun he ↦ ha (he ▸ mem_cons_self _ _)
  simp [shift_eval,delta,hh]

theorem left_p (hk : 0 < k) (i : ℕ) :
    shift i (delta (P (k+1))) = if i = 0 then delta (P k) else 0 := by
  split
  · rename_i h
    subst i; rw [P,replicate_succ,shift_delta (by simp;omega)]; rfl
  · rename_i h
    exact shift_zero (by simp [P,mem_replicate,h])

theorem left_m (hk : 0 < k) (i : ℕ) :
    shift i (delta (M (k+1))) =
      if i = 1 then delta (P k) else if i = 0 then delta (M k) else 0 := by
  rw [M,Nat.add_sub_cancel]
  split
  · rename_i h
    subst i; exact shift_delta (by simp [hk])
  split
  · rename_i h
    subst i
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [P,replicate_succ,cons_swap,shift_delta (by simp)]
    simp [M,P]
  · rename_i hu hv
    exact shift_zero (by simp [P,mem_replicate,hu,hv])

theorem shift_small {f : Row} (ht : Supported 2 f) (hb : Bounded 3 f)
    (h : Shape H) (c : ℂ) (i : ℕ) : shift i f ∈ reads (data H c) :=
  read_box (k := 1) (by omega) (low h c).symm.subset (ht.shifted i) (hb.shifted i)

theorem bd (i j : ℕ) (hi : i < 3) (hj : j < 3) : Bounded 3 (delta {i,j}) :=
  (box_mem (delta_box (k := 2) rfl (by simp [fits,hi,hj]))).2

theorem t_bound (c : ℂ) : Bounded 3 (T c) := by
  intro a ha
  rw [T,Pi.add_apply,Pi.smul_apply,bd 1 2 (by decide) (by decide) a ha,
    bd 2 2 (by decide) (by decide) a ha]
  simp

variable (h : Shape H)
include h

theorem read_p (hk : 2 ≤ k) (he : k < lastDegree H) (c : ℂ) :
    delta (P k) ∈ reads (data H c) := by
  apply read (k := k) (by omega)
  rcases hk.eq_or_lt with rfl|hk
  · rw [quad h];simp
  simpa [stem,he.ne] using stem_mem c hk he.le

theorem read_m (hk : 2 ≤ k) (he : k < lastDegree H) (ht : coeff H (k+1) = 2) (c : ℂ) :
    delta (M k) ∈ reads (data H c) := by
  apply read (k := k) (by omega)
  rcases hk.eq_or_lt with rfl|hk
  · rw [quad h];simp
  have hd := width h hk
  have hm := down h.adm (k := k) (by omega) (by omega)
  rw [rows c hk he.le,if_pos (show coeff H k = 2 by omega)];simp

theorem step (c : ℂ) (k : ℕ) (hk : 0 < k) (f : Row) (hf : f ∈ data H c k) (i : ℕ) :
    shift i f ∈ reads (data H c) := by
  by_cases he : lastDegree H < k
  · simp [data,he] at hf
  by_cases hl : k = 1
  · subst k;rw [low h] at hf
    rw [(box_mem hf).1.first];simp
  by_cases hl : k = 2
  · subst k;rw [quad h,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact shift_small (sp 2) (bd 0 0 (by decide) (by decide)) h c i
    · exact shift_small (sm (by decide : 0 < 2)) (bd 1 0 (by decide) (by decide)) h c i
    apply shift_small sr _ h c i
    intro a ha
    rw [R,Pi.sub_apply,bd 1 1 (by decide) (by decide) a ha,bd 2 2 (by decide) (by decide) a ha]
    simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := read_p h (k := k) (by omega) (by omega) c
  have hs : shift i (stem H c (k+1)) ∈ reads (data H c) := by
    rw [stem,_root_.map_add,left_p (by omega)]
    apply Submodule.add_mem
    · split
      · exact hp
      · simp
    split
    · exact shift_small (st c) (t_bound c) h c i
    · simp
  rw [rows c (by omega) (by omega)] at hf
  split at hf
  · rename_i htt
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact hs
    rw [left_m (by omega)]
    split
    · exact hp
    split
    · exact read_m h (by omega) (by omega) htt c
    simp
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact hs
end HilbertModality.Rows.Stem
