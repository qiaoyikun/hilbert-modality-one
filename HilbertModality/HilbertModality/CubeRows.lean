import HilbertModality.JetPack
import HilbertModality.FanScale

/-! The relation y³ = s x⁴y + x⁶ through arbitrary cutoff at least six.
The sequence of coordinates of T^m modulo T³ - sT - 1 gives the dual rows. -/
noncomputable section
namespace HilbertModality.Rows.Cube
open Jets TopLayer Lex
open scoped Classical
variable {H : HF} {m n k i j a b : ℕ}

structure Shape (H : HF) : Prop where
  adm : Admissible H
  dim : embDim H = 2
  len : 6 ≤ lastDegree H
  tail : ∀ k, 2 ≤ k → k ≤ lastDegree H → coeff H k = 3

def rem (s : ℕ) : ℕ → ℕ → ℂ
  | 0,j => if j = 0 then 1 else 0
  | m+1,j => if j = 0 then rem s m 2
    else if j = 1 then rem s m 0 + s * rem s m 2 else rem s m 1

def part (s n j : ℕ) : Row := fun w ↦
  if fits 2 w ∧ 0 < w.card ∧ wt 1 2 w = n then rem s (yd w) j else 0

def data (s : ℕ) : Pack := fun k j ↦ part s (k+j) j

theorem small (s) (hm : m < 3) (hj : j < 3) :
    rem s m j = if j = m then 1 else 0 := by
  interval_cases m <;> interval_cases j <;> norm_num [rem]

theorem zero (s) (hm : m < j) (hj : j < 3) : rem s m j = 0 := by
  rw [small s (by omega) hj,if_neg (by omega)]

theorem term (s n j) (ha : 0 < a+b) :
    part s n j (xy a b) = if a+2*b = n then rem s b j else 0 := by
  simp [part,fits_xy,ha]

theorem cap (s j l n) : Cap 1 2 l n (part s n j) := by
  intro w _ hw
  rw [part,if_neg (by omega)]

theorem pivot (s) (hj : j < 3) (hk : 0 < k) (ht : k ≤ a+b) :
    data s k j (xy a b) = if k = a+b ∧ j = b then 1 else 0 := by
  rw [data,term s _ _ (by omega)]
  split_ifs with h h'
  · rw [small s (by omega) hj,if_pos (by omega)]
  · exact zero s (by omega) hj
  · omega
  rfl

theorem low (s n j) (hn : n < 2*j) (hj : j < 3) : part s n j = 0 := by
  funext w
  rw [part]
  split
  · rename_i he
    have h := he.2.2
    unfold wt at h
    exact zero s (by omega) hj
  rfl

theorem wt_zero (s j) : part s 0 j = 0 := by
  funext w
  rw [part,if_neg]
  · rfl
  have := deg w
  unfold wt
  omega

theorem fits_cons {w : W} (hi : i < 2) : fits 2 (i ::ₘ w) ↔ fits 2 w := by
  simp [fits,hi]

@[simp] theorem atZero (s n j) : part s n j 0 = 0 := by simp [part]

theorem shiftX (s n j) : shift 0 (part s (n+1) j) = part s n j := by
  funext w
  rw [shift_eval]
  by_cases hw : w = 0
  · simp [hw]
  have hp := Multiset.card_pos.mpr hw
  have hy : yd (0 ::ₘ w) = yd w := by rw [← Multiset.singleton_add,← x_word,yd_add,xy_y,zero_add]
  have ht : wt 1 2 (0 ::ₘ w) = wt 1 2 w + 1 := by
    rw [← Multiset.singleton_add,← x_word,wt_add,xy_wt,add_comm]
  simp [hw,part,fits_cons,hp,hy,ht]

theorem shiftY (s n j) : shift 1 (part s (n+2) j) =
    if j = 0 then part s n 2 else if j = 1 then part s n 0 + (s:ℂ) • part s n 2
      else part s n 1 := by
  funext w
  rw [shift_eval]
  by_cases hw : w = 0
  · split_ifs <;> simp [hw]
  have hp := Multiset.card_pos.mpr hw
  have hy : yd (1 ::ₘ w) = yd w + 1 := by
    rw [← Multiset.singleton_add,← y_word,yd_add,xy_y,add_comm]
  have ht : wt 1 2 (1 ::ₘ w) = wt 1 2 w + 2 := by
    rw [← Multiset.singleton_add,← y_word,wt_add,xy_wt,add_comm]
  rw [if_neg hw,part,hy,ht,rem]
  simp only [fits_cons (by decide : 1 < 2),Multiset.card_cons,Nat.succ_pos,true_and,
    Nat.add_right_cancel_iff]
  split_ifs <;> simp only [part,hp,true_and,Pi.add_apply,Pi.smul_apply]
    <;> split_ifs <;> simp_all

theorem lowest (s j) : shift 1 (part s 1 j) = 0 := by
  funext w
  have hz : wt 1 2 (1 ::ₘ w) ≠ 1 := by
    rw [← Multiset.singleton_add,← y_word,wt_add,xy_wt]
    omega
  simp [shift_eval,part,hz]

variable (h : Shape H)
include h
theorem count (hk : 0 < k) (he : k ≤ lastDegree H) :
    coeff H k = min 3 (k+1) := by
  by_cases ht : k = 1
  · subst k;exact h.dim
  rw [h.tail _ (by omega) he,min_eq_left (by omega)]

theorem listedPart (s) (hj : j < 3) (hn : n ≤ lastDegree H+j) :
    part s n j ∈ reads (system H (data s)) := by
  by_cases h0 : n = 0
  · subst n;rw [wt_zero];exact Submodule.zero_mem _
  by_cases hh : n < 2*j
  · rw [low _ _ _ hh hj];exact Submodule.zero_mem _
  have hk : 0 < n-j := by omega
  have he : j < coeff H (n-j) := by rw [count h hk (by omega)];omega
  simpa only [data,Nat.sub_add_cancel (by omega : j ≤ n)] using listed (P := data s) hk he

theorem step (s) (hk : 0 < k) (hj : j < coeff H k) (hi : i < 2) :
    shift i (data s k j) ∈ reads (system H (data s)) := by
  have he : k ≤ lastDegree H := by by_contra! he;rw [beyond he] at hj;omega
  rw [count h hk he] at hj
  unfold data
  interval_cases i
  · rw [show k+j = (k+j-1)+1 by omega,shiftX]
    exact listedPart h s (by omega) (by omega)
  by_cases h1 : k+j = 1
  · rw [h1,lowest];exact Submodule.zero_mem _
  rw [show k+j = (k+j-2)+2 by omega,shiftY]
  split
  · exact listedPart h _ (by decide) (by omega)
  split
  · exact Submodule.add_mem _ (listedPart h _ (by decide) (by omega))
      (Submodule.smul_mem _ _ (listedPart h _ (by decide) (by omega)))
  exact listedPart h _ (by decide) (by omega)

theorem pack (s) : PackOK H (data s) := by
  refine ⟨h.adm,h.dim,?_,?_,?_,?_,?_,fun _ hk _ hj _ hi ↦ step h s hk hj hi⟩
  · intro k hk
    by_cases he : k ≤ lastDegree H
    · rw [count h hk he];omega
    rw [beyond (by omega)];omega
  · intro k _ j _ w hw
    simp [data,part,hw]
  · intro k hk j hj a b ht
    have he : k ≤ lastDegree H := by by_contra! he;rw [beyond he] at hj;omega
    rw [count h hk he] at hj
    exact pivot _ (by omega) hk ht
  · intro k _ j _
    exact atZero _ _ _
  intro k hk j _ i
  rw [data,part]
  split
  · rename_i hx
    have h' := hx.2.2
    have hh := deg {i}
    rw [Multiset.card_singleton] at hh
    unfold wt at h'
    rw [small s (by omega) (by omega),if_neg (by omega)]
  rfl
end HilbertModality.Rows.Cube
