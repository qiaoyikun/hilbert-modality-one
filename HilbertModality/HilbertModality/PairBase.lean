import HilbertModality.PairNormal
import HilbertModality.LineLower

noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {k d : ℕ} {f : Row}

def rows : System := fun k ↦ if k = 1 then plain (box 3 1) else base k

theorem low : rows 1 = plain (box 3 1) := if_pos rfl

theorem base_normal (hk : 1 < k) (hf : f ∈ rows k) : Normal k f := by
  rw [rows,if_neg hk.ne'] at hf
  obtain ⟨i,rfl⟩ := hf
  exact elem_normal (by omega) _

theorem Normal.mem (hk : 0 < k) (hf : Normal k f) : f ∈ hull rows k := by
  by_cases h : k = 1
  · subst k;exact in_box low.ge hf.supp hf.bound
  let g (i : Slot k) := elem k (fun j ↦ if j = i then 1 else 0)
  have he : f = ∑ i : Slot k, f i.val • g i := by
    funext a
    rw [Finset.sum_apply]
    by_cases ha : a ∈ box 3 k
    · let l : Slot k := ⟨norm a,normalized hk ha⟩
      have hm (i) : g i a = if l = i then 1 else 0 := dif_pos ha
      simp only [Pi.smul_apply,smul_eq_mul,hm,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true]
      exact hf.normed a ha
    have hz : f a = 0 := by
      by_cases hc : a.card = k
      · exact hf.bound a (fun hh ↦ ha (mem_box.mpr ⟨hc,hh⟩))
      exact hf.supp _ hc
    simp [hz,g,elem,ha]
  rw [he,hull,rows,if_neg h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (show g i ∈ base k from ⟨i,rfl⟩))

theorem normal_axis {i : ℕ} (hi : i < 3) (k : ℕ) : Normal k (point (axis i) k) := by
  apply Normal.axis (axis_active hi)
  interval_cases i <;> simp [axis]

theorem size (hk : 1 < k) : Sized k (2*k+1) (rows k) := by
  rw [rows,if_neg hk.ne',base]
  apply sized
  · rw [Fintype.card_coe,count (by omega)]
  apply full_pivots (fun i : Slot k ↦ i.val)
  · exact fun i ↦ (mem_box.mp (info (by omega) i.property).1).1
  intro i j
  exact elem_at (by omega) _ _

structure Shape (H : HF) (d : ℕ) : Prop where
  adm : Admissible H
  depth : 3 ≤ d
  len : d ≤ lastDegree H
  first : embDim H = 3
  prev : ∀ k, 2 ≤ k → k < d → coeff H k = 2*k+1

variable (h : Shape H d)
include h
theorem layered : Layered H (d-1) rows := by
  have hd := h.depth
  constructor
  · intro k hk he
    by_cases hh : k = 1
    · subst k
      rw [low,show coeff H 1 = 3 from h.first]
      exact box_size 3 1
    rw [h.prev _ (by omega) (by omega)]
    exact size (by omega)
  · intro k hk _ f hf
    by_cases hh : k = 1
    · subst k;rw [low] at hf;exact (box_mem hf).1
    exact (base_normal (by omega) hf).supp
  intro k hk _ f hf i
  exact ((base_normal (by omega) hf).step hk i).mem hk

end HilbertModality.Rows.Pair
