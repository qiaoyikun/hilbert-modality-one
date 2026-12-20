import HilbertModality.RowGraph
import HilbertModality.RowWeight
import HilbertModality.RowCount

/-! Coordinate axes persist from degree d onwards. One top coefficient may
receive an arbitrary correction in degree d whose contractions are allowed. -/
noncomputable section
namespace HilbertModality.Rows.AxisPatch
structure Seed (H : HF) (d : ℕ) (R : System) : Prop where
  adm : Admissible H
  depth : 2 ≤ d
  len : d < lastDegree H
  width : coeff H d ≤ embDim H
  cap : coeff H d ≤ d
  base : Layered H (d-1) R
  low : R 1 = plain (Lex.box (embDim H) 1)
  inputs : ∀ i, i < coeff H d → point (axis i) (d-1) ∈ hull R (d-1)

structure Allowed (d : ℕ) (R : System) (f : Row) : Prop where
  supp : Supported d f
  step : ∀ i, shift i f ∈ hull R (d-1)

abbrev Top (H : HF) := Fin (coeff H (lastDegree H))

def atTop (H : HF) (f : Row) (i : Top H) : Row :=
  point (axis i.val) (lastDegree H) + if i.val = 0 then f else 0

def system (H : HF) (d : ℕ) (R : System) (f : Row) :=
  stop H (place (join H R (d-1) axis) (lastDegree H) (Set.range (atTop H f)))

section
variable {H : HF} {R : System} {d k : ℕ} {f : Row}
variable (h : Seed H d R)
include h

theorem layered : Layered H (lastDegree H) (join H R (d-1) axis) := by
  have ht := h.depth
  apply join_layered h.adm (by omega) _ h.base _ _ (fun _ _ hk _ ↦ axes_size (by omega) _)
  · rw [Nat.sub_add_cancel (by omega)]; exact h.cap
  rw [Nat.sub_add_cancel (by omega)]; exact h.inputs

theorem valid (hf : Allowed d R f) : Valid H (system H d R f) := by
  have ht := h.depth
  have he := h.len
  refine patch_valid (f := fun i : Top H ↦ point (axis i.val) (lastDegree H))
    (g := fun i ↦ if i.val = 0 then f else 0) (layered h) h.adm.wellFormed ht he ?_
      (Fintype.card_fin _) ?_ ?_ ?_
  · rw [join,if_neg (by omega)];rfl
  · refine full_pivots (fun i ↦ pure i.val (lastDegree H)) (by simp) ?_
    intro i j
    rw [point_axis,delta]
    by_cases hh : i = j
    · simp [hh]
    rw [if_neg (pure_ne (by omega) fun e ↦ hh (Fin.ext e)),if_neg hh]
  · intro i
    dsimp only
    split
    · exact hf.supp
    exact fun _ _ ↦ rfl
  intro i j
  rw [hull,join,if_pos le_rfl]
  dsimp only
  split
  · exact hf.step _
  simp

theorem lower_rows (f : Row) (hk : k < d) : system H d R f k = R k := by
  have he := h.len
  simp [system,stop,place,join,show k ≤ lastDegree H by omega,
    show k ≠ lastDegree H by omega,show k ≤ d-1 by omega]

theorem upper_rows (f : Row) (hk : d ≤ k) (he : k < lastDegree H) :
    system H d R f k = points axis k (coeff H k) := by
  have := h.depth
  simp [system,stop,place,join,he.le,he.ne,show ¬ k ≤ d-1 by omega]

theorem top_index : 0 < coeff H (lastDegree H) :=
  pos h.adm.wellFormed (by have := h.len;omega) le_rfl

omit h in
theorem top_rows (H : HF) (d : ℕ) (R : System) (f : Row) :
    system H d R f (lastDegree H) = Set.range (atTop H f) := by
  simp [system,stop,place]

theorem low (f : Row) : system H d R f 1 = plain (Lex.box (embDim H) 1) :=
  (lower_rows h f (by have := h.depth;omega)).trans h.low

theorem mid (f : Row) : system H d R f d = points axis d (coeff H d) :=
  upper_rows h f le_rfl h.len

theorem original (hk : 0 < k) (he : k < lastDegree H) {p : Row}
    (hp : p ∈ system H d R f k) : Supported k p := by
  rw [system,stop,if_pos he.le,place,if_neg he.ne] at hp
  exact (layered h).homogeneous _ hk he.le _ hp

theorem letters (hf : Allowed d R f) (B : Model H (system H d R f)) :
    B.letters (embDim H) := by
  apply letters_box B (low h f)
  intro k hk p hp i _
  rcases lt_trichotomy k (lastDegree H) with he|rfl|he
  · exact original h (by omega) he hp _ (by simp;omega)
  · rw [top_rows] at hp
    obtain ⟨j,rfl⟩ := hp
    rw [atTop,Pi.add_apply,point_support _ _ _ (by simp;omega)]
    split
    · rw [hf.supp _ (by simp;have := h.depth;omega),zero_add]
    simp
  rw [(valid h hf).cut _ (by omega) he] at hp
  contradiction

end

open TopLayer

variable {H : HF} {R : System} {d k : ℕ} {f g : Row}
variable (h : Seed H d R)
include h

theorem top_lo (_hf : Allowed d R f) (i : Top H) {a : W} (ha : a.card = d) :
    atTop H f i a = if i.val = 0 then f a else 0 := by
  have he := h.len
  rw [atTop,Pi.add_apply,point_support _ _ _ (by omega),zero_add]
  split <;> rfl

omit h in
theorem top_hi (hf : Allowed d R f) (i : Top H) {a : W} (ha : a.card ≠ d) :
    atTop H f i a = point (axis i.val) (lastDegree H) a := by
  rw [atTop,Pi.add_apply]
  split <;> simp [hf.supp a ha]

theorem top_pure (hf : Allowed d R f) (i : Top H) :
    atTop H f i (pure 0 (lastDegree H)) = if i.val = 0 then 1 else 0 := by
  have he := h.len
  rw [top_hi hf _ (by rw [pure_card];omega),point_axis,delta]
  by_cases hi : i.val = 0
  · simp [hi]
  rw [if_neg (pure_ne (by omega) (Ne.symm hi)),if_neg hi]

def correction (B : Model H (system H d R f)) (a : W) : Space H :=
  (((lastDegree H:ℂ)-d) * f a) • B.val (pure 0 (lastDegree H))

theorem change (hf : Allowed d R f) (B : Model H (system H d R f)) :
    Change B d (lastDegree H) (correction B) := by
  have he := h.len
  have hp := B.positive (a := pure 0 (lastDegree H))
    (show lastDegree H-1 < (pure 0 (lastDegree H)).card by rw [pure_card];omega)
  refine ⟨he,?_,fun _ ↦ Submodule.smul_mem _ _ hp,?_,?_⟩
  · intro a ha
    simp [correction,hf.supp _ ha]
  · intro a y
    have hv := law_mul_mem y (Submodule.smul_mem _ (((lastDegree H:ℂ)-d)*f a) hp)
    rw [Nat.sub_add_cancel (by omega),B.mem.2.2.2.1,Submodule.mem_bot] at hv
    exact (B.mem.2.1 _ y).trans hv
  intro k hk p hp L hL a ha
  rw [correction,map_smul,hL _ (by rw [pure_card];omega),smul_eq_mul]
  rcases lt_trichotomy k (lastDegree H) with hl|rfl|hl
  · have hs := original h hk hl hp
    rw [hs _ (by rw [pure_card];omega)]
    by_cases h' : a.card = k
    · simp [h']
    simp [hs _ h']
  · rw [top_rows] at hp
    obtain ⟨i,rfl⟩ := hp
    rw [top_pure h hf]
    by_cases h' : a.card = d
    · rw [top_lo h hf i h',h'];split <;> simp
    rw [hf.supp _ h',top_hi hf _ h']
    by_cases h'' : a.card = lastDegree H
    · simp [h'']
    simp [point_support _ _ _ h'']
  rw [(valid h hf).cut k hk hl] at hp
  contradiction
end HilbertModality.Rows.AxisPatch
