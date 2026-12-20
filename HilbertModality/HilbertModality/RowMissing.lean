import HilbertModality.BendCompare
import HilbertModality.LineLower
import HilbertModality.LexOrder

noncomputable section
namespace HilbertModality.Rows
open Lex
variable {H : HF} {d r n i : ℕ}

theorem missing (hn : 0 < n) (hd : 0 < d) (ht : coeff H d < monomialCount n d) :
    pure (n-1) d ∉ seg d (coeff H d) := by
  intro hp
  have hc : (seg d (coeff H d)).card < (box n d).card := by
    rw [seg_card _ _ (by omega),box_card,Nat.multichoose_eq]
    exact ht
  obtain ⟨a,ha,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨he,hb⟩ := mem_box.mp ha
  apply hx
  apply seg_lex a _ (by simp only [he,pure_card]) _ hp
  refine ⟨n-1,?_,?_⟩
  · rw [pure,Multiset.count_replicate,if_pos rfl]
    apply lt_of_le_of_ne ((Multiset.count_le_card _ a).trans_eq he)
    intro hh
    have ht := Multiset.count_eq_card.mp (hh.trans he.symm)
    have hm : a = pure (n-1) d :=
      Multiset.eq_replicate.mpr ⟨he,fun j hj ↦ (ht _ hj).symm⟩
    exact hx (hm.symm ▸ hp)
  intro j hj
  rw [Multiset.count_eq_zero_of_notMem (show j ∉ a from fun ha ↦ by have := hb _ ha;omega),
    pure,Multiset.count_replicate,if_neg (by omega)]

theorem pure_down (h : Admissible H) (hd : d ≤ r) (hp : pure i r ∈ standard H) :
    pure i d ∈ standard H := by
  induction r, hd using Nat.le_induction with
  | base => exact hp
  | succ k _ ih =>
    apply ih
    exact erase_letter h i _ (by rw [pure,← Multiset.replicate_succ];exact hp)

theorem pure_seg (h : Admissible H) (hr : 0 < r)
    (hm : monomialCount n r ≤ coeff H r) (hd : d ≤ r) (hi : i < n) :
    pure i d ∈ seg d (coeff H d) := by
  have hx : pure i r ∈ standard H := by
    rw [mem_standard,pure_card]
    apply seg_mono _ hm
    rw [seg_full hr]
    exact axis_box _ hi
  simpa only [mem_standard,pure_card] using pure_down h hd hx

theorem lex_miss {p : Row} (hp : p ∈ lex H d) {a : W} (ha : a ∉ seg d (coeff H d)) :
    p a = 0 := by
  obtain ⟨b,hb,rfl⟩ := plain_mem hp
  exact if_neg (fun he : a = b ↦ ha (he.symm ▸ hb))

theorem point_in {p : Point} (hp : Active n p) (hd : 0 < d)
    (hm : monomialCount n d ≤ coeff H d) :
    point p d ∈ hull (lex H) d :=
  in_box (lex_cover hd hm) (point_support _ _) (hp.bound _)

theorem Layered.hom {R : System} (hr : Layered H (lastDegree H) R) (k) (hk : 0 < k)
    (p) (hp : p ∈ stop H R k) : Supported k p := by
  rw [stop] at hp
  split at hp
  · exact hr.homogeneous _ hk (by assumption) _ hp
  contradiction

end HilbertModality.Rows
