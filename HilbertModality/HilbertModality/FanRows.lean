import HilbertModality.RowGraph
import HilbertModality.RowVeronese
import HilbertModality.MixedRows

/-! A tail supported on distinct points. Each point can have its own final
degree. A row at that degree can be adjusted by a lower-order term. -/
noncomputable section
namespace HilbertModality.Rows
open Lex TopLayer
variable {H : HF} {R : System} {r d b k i n : ℕ} {p : ℕ → Point} {f g : ℕ → Row}

def height (H : HF) (i : ℕ) := Nat.findGreatest (fun k ↦ i < coeff H k) (lastDegree H)

theorem le_height (hi : i < coeff H k) : k ≤ height H i :=
  Nat.le_findGreatest (by by_contra! hx;rw [beyond hx] at hi;omega) hi

def tip (H : HF) (p : ℕ → Point) (f : ℕ → Row) (k i : ℕ) : Row :=
  point (p i) k + if k = height H i then f i else 0

def rays (H : HF) (R : System) (r : ℕ) (p : ℕ → Point) (f : ℕ → Row) (k : ℕ) : Set Row :=
  if k ≤ r then R k else Set.range fun i : Fin (coeff H k) ↦ tip H p f k i.val

structure Fan (H : HF) (R : System) (r d b : ℕ) (p : ℕ → Point) : Prop where
  adm : Admissible H
  depth : 2 ≤ d
  low : r ≤ d
  high : d ≤ r + 1
  count : coeff H (r+1) = b
  size : b ≤ r+1
  long : b ≤ coeff H (d+1)
  base : Layered H r R
  lines : ∀ i, i < b → point (p i) r ∈ hull R r
  diff : ∀ q, q ≤ b → Distinct (fun i : Fin q ↦ p i.val)

structure Edit (R : System) (d b : ℕ) (f : ℕ → Row) : Prop where
  supp : ∀ i, i < b → Supported d (f i)
  step : ∀ i, i < b → ∀ j, shift j (f i) ∈ hull R (d-1)

namespace Fan
variable (h : Fan H R r d b p)

section
include h

theorem level (hi : i < b) : d < height H i := le_height (hi.trans_le h.long)

theorem index (hi : i < b) : i < coeff H (height H i) := by
  have hv := hi.trans_le h.long
  exact Nat.findGreatest_spec (P := fun k ↦ i < coeff H k) (m := d+1)
    (by by_contra! hx;rw [beyond hx] at hv;omega) hv

theorem bound (hk : r < k) : coeff H k ≤ b :=
  (tail h.adm (Nat.succ_pos r) (h.count.trans_le h.size) hk).trans h.count.le

theorem prev (hk : r < k) : coeff H (k+1) ≤ coeff H k :=
  down h.adm (by omega) ((h.bound hk).trans (h.size.trans hk))

theorem full (hk : r ≤ k) (hi : i ≤ b) :
    Full k (fun j : Fin i ↦ point (p j.val) k) :=
  (h.diff _ hi).full (by rw [Fintype.card_fin];exact hi.trans (h.size.trans (by omega)))

theorem first {n} (ha : R 1 = plain (box n 1)) (f) : rays H R r p f 1 = plain (box n 1) := by
  have := h.high;have := h.depth
  rw [rays,if_pos (by omega),ha]

omit h in
theorem outside (hf : Edit R d b f) (hi : i < b) {a : W} (ha : a.card ≠ d) :
    tip H p f k i a = point (p i) k a := by
  rw [tip,Pi.add_apply]
  split <;> simp [hf.supp _ hi a ha]

theorem lead (hf : Edit R d b f) (hi : i < b) {a : W} (ha : a.card = k) :
    tip H p f k i a = point (p i) k a := by
  by_cases he : k = height H i
  · have := h.level hi
    exact outside hf hi (by omega)
  simp [tip,he]

end

section
variable (hf : Edit R d b f)
include h hf

omit h hf in
theorem earlier (hk : 0 < k) (hr : k ≤ r) : hull R k ≤ reads (rays H R r p f) := by
  apply Submodule.span_le.mpr
  intro x hx
  exact read hk (by simpa only [rays,if_pos hr] using hx)

omit hf in
theorem plainPoint (hk : r < k) (hi : i < coeff H (k+1)) :
    point (p i) k ∈ reads (rays H R r p f) := by
  apply read (k := k) (by omega)
  rw [rays,if_neg hk.not_ge]
  refine ⟨⟨i,hi.trans_le (h.prev hk)⟩,?_⟩
  change tip H p f k i = _
  simp [tip,show k ≠ height H i by have := le_height hi;omega]

theorem support (hk : r < k) (hi : i < b) {a : W} (ha : k < a.card) :
    tip H p f k i a = 0 := by
  have := h.high
  rw [outside hf hi (by omega),point_support _ _ _ ha.ne']

theorem valid : Valid H (rays H R r p f) := by
  have := h.depth;have := h.low;have := h.high
  refine ⟨h.adm.wellFormed,?_,?_,?_,?_⟩
  · intro k hk _
    rw [rays]
    split
    · exact h.base.size k hk (by assumption)
    have hr : r < k := by omega
    refine ⟨_,rfl,(h.full hr.le (h.bound hr)).congr ?_⟩
    exact fun i _ ha ↦ h.lead hf (i.isLt.trans_le (h.bound hr)) ha
  · intro k _ he
    by_cases hr : k ≤ r
    · rw [rays,if_pos hr]
      obtain ⟨u,hu,_⟩ := h.base.size k (by omega) hr
      rw [← hu]
      exact Set.range_eq_empty_iff.mpr (by rw [beyond he];infer_instance)
    rw [rays,if_neg hr]
    exact Set.range_eq_empty_iff.mpr (by rw [beyond he];infer_instance)
  · intro k hk x hx a ha
    rw [rays] at hx
    split at hx
    · exact h.base.homogeneous _ hk (by assumption) _ hx _ ha.ne'
    obtain ⟨i,rfl⟩ := hx
    exact h.support hf (by omega) (i.isLt.trans_le (h.bound (by omega))) ha
  intro k hk x hx j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [rays] at hx
  split at hx
  · rename_i hr
    by_cases h0 : k = 0
    · subst k;rw [(h.base.homogeneous _ hk hr _ hx).first];simp
    exact earlier (by omega) (by omega) (h.base.step _ (by omega) hr _ hx j)
  obtain ⟨i,rfl⟩ := hx
  have hi := i.isLt.trans_le (h.bound (by omega))
  change shift j (tip H p f (k+1) i.val) ∈ _
  rw [tip,map_add,point_shift _ (by omega)]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    by_cases hr : r < k
    · exact h.plainPoint hr i.isLt
    have he : k = r := by omega
    subst k
    exact earlier (by omega) le_rfl (h.lines _ hi)
  split
  · exact earlier (by omega) (by omega) (hf.step _ hi j)
  simp

end

variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)

variable (hf : Edit R d b f)
include h

theorem member (f) (hi : i < b) : tip H p f (height H i) i ∈ rays H R r p f (height H i) := by
  rw [rays,if_neg ((h.low.trans_lt (h.level hi)).not_ge)]
  exact ⟨⟨i,h.index hi⟩,rfl⟩

theorem reader (B : Model H (rays H R r p f)) (hi : i < b) :
    ∃ L, B.Records L (tip H p f (height H i) i) := B.pick
  (lt_of_le_of_lt (Nat.zero_le _) (h.level hi)) (h.member _ hi)

include hf
theorem letters (ha : R 1 = plain (box n 1)) (B : Model H (rays H R r p f)) :
    B.letters n := by
  apply letters_box B (h.first ha f)
  intro k hk x hx a _
  rw [rays] at hx
  split at hx
  · exact h.base.homogeneous _ (by omega) (by assumption) _ hx _ (by simp;omega)
  obtain ⟨i,rfl⟩ := hx
  have hi := i.isLt.trans_le (h.bound (by omega))
  have := h.depth
  exact (outside (k := k) hf hi (a := {a}) (by simp;omega)).trans
    (point_support _ _ _ (by simp;omega))

include hg
theorem mark (ha : R 1 = plain (box n 1)) (hu : u.Has A) (hi : i < b)
    (hp : Active n (p i)) :
    ∃ j : Fin b, ∃ c : ℂ, c ≠ 0 ∧ act A (p i) = c • p j.val := by
  let k := r+1
  have hr : r < k := Nat.lt_succ_self _
  have he : coeff H k = b := h.count
  have it : i < coeff H k := hi.trans_eq he.symm
  have ht : tip H p g k i ∈ rays H R r p g k := by
    rw [rays,if_neg hr.not_ge]
    exact ⟨⟨i,it⟩,rfl⟩
  obtain ⟨v,hv,hh⟩ := u.transport hu (h.valid hf) (Nat.succ_pos r)
    (read (Nat.succ_pos r) ht) (fun _ h' ↦ h.support hg hr hi h')
  rw [rays,if_neg hr.not_ge,h.count,Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c,rfl⟩ := hv
  have hn := (h.diff b le_rfl).nonzero
  refine point_locus (h.full le_rfl le_rfl) hn
    (Arrow.act_ne hu (h.letters hf ha B) (h.letters hg ha C) (h.first ha _) hp (hn ⟨i,hi⟩))
    (Submodule.mem_span_range_iff_exists_fun ℂ |>.mpr ⟨c,rfl⟩) ?_
  intro a hs
  rw [← pull_point A _ hs,← pull_congr A (tip H p g k i)
    (fun _ hc _ ↦ h.lead hg hi (hc.trans hs)),hh _ hs,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply,Pi.smul_apply,h.lead hf j.isLt hs]
end Fan
end HilbertModality.Rows
