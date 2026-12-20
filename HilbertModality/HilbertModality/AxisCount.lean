import HilbertModality.AxisInvariant
import HilbertModality.RowSparse
import HilbertModality.VaryLower

noncomputable section
namespace HilbertModality.Rows
open Lex TopLayer

variable {H : HF} {R : System} {n q d t : ℕ} {ι : Type} [Fintype ι]

def mix (w : ι → W) (x : ι → ℂ) : Row := ∑ i, x i • delta (w i)

theorem mix_at {w : ι → W} (hw : Function.Injective w) (x : ι → ℂ) (i : ι) :
    mix w x (w i) = x i := by
  classical
  simp [mix,Finset.sum_apply,delta,hw.eq_iff]

theorem mix_zero {w : ι → W} {a : W} (x : ι → ℂ) (hz : ∀ i, a ≠ w i) : mix w x a = 0 := by
  simp [mix,Finset.sum_apply,delta,hz]

theorem mix_box {w : ι → W} (x : ι → ℂ) (hw : ∀ i, w i ∈ box n d) :
    Supported d (mix w x) ∧ Bounded n (mix w x) :=
  ⟨fun _ h ↦ mix_zero x (fun i he ↦ h (he ▸ (mem_box.mp (hw i)).1)),
    fun _ h ↦ mix_zero x (fun i he ↦ h (he ▸ (mem_box.mp (hw i)).2))⟩

namespace AxisPatch
theorem lower (h : Seed H d R)
    (hu : n ≤ embDim H) (hq : coeff H d ≤ n)
    (w : Fin t → W) (hi : Function.Injective w)
    (hw : ∀ i, w i ∈ box n d) (he : ∀ i, Good (coeff H d) d (w i))
    (ha : ∀ x, Allowed d R (mix w x))
    (hg : coeff H d + n*(n-coeff H d) < t) : ModalityAtLeast H 1 := by
  have hd := h.depth
  have hp := pos h.adm.wellFormed (show 0 < d by omega) h.len.le
  refine Rows.count Set.univ (fun x ↦ system H d R (mix w x))
    (fun x _ ↦ valid h (ha x)) (k := coeff H d + n*(n-coeff H d)) ?_ ?_
  · rwa [Extra.univ_dim,Fintype.card_fin,natDim_le_natDim]
  intro y _ C
  refine ⟨Sparse.image n (coeff H d) w (fun _ : Unit ↦ mix w y) (fun _ ↦ ()),?_,?_⟩
  · simpa using Sparse.dimension (by omega : 0 < n) hq (by omega : 0 < d) w
      (fun i ↦ (he i).1) (fun _ : Unit ↦ mix w y) (fun _ ↦ ())
  intro x _ B u
  obtain ⟨A,hA⟩ := u.matrix (letters h (ha _) B) (letters h (ha _) C)
  obtain ⟨c,hc⟩ := invariant h (ha x) (ha y) hA
  refine ⟨part hu A,fun _ ↦ c^d,Arrow.sparse hA (valid h (ha _)) hd (mid h _) (mid h _) hu,?_⟩
  intro i
  simp only [Fintype.sum_unique]
  rw [← mix_at hi x i,hc _ (he i),
    restrict_pull A hu _ (mem_box.mp (hw i)).2 _ (mix_box y hw).2]
  rfl

end AxisPatch
end HilbertModality.Rows

namespace HilbertModality.Rows.AxisPatch
open Lex
variable {H : HF} {n q d t : ℕ}

theorem choose_words (hq : 0 < q) (hn : 0 < n)
    (hg : q + (n-1) + t ≤ monomialCount n d) :
    ∃ w : Fin t → W, Function.Injective w ∧ ∀ i, w i ∈ box n d ∧ Good q d (w i) := by
  let S := (Finset.range (n-1)).image fun i ↦ (i+1) ::ₘ pure 0 (d-1)
  have hs : S.card ≤ n-1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have h := (Finset.card_union_le (pureSet q d) S).trans (Nat.add_le_add pure_bound hs)
  obtain ⟨w,hw,he⟩ := outside _ ((Nat.add_le_add_right h t).trans hg)
  refine ⟨w,hw,fun i ↦ ⟨(he i).1,?_⟩⟩
  have hm := mem_box.mp (he i).1
  have hh := mt Finset.mem_union.mpr (he i).2
  refine ⟨hm.1,fun h ↦ hh (.inl h),?_⟩
  have hx : ∃ a ∈ w i, a ≠ 0 := by
    by_contra! hz
    have heq : w i = pure 0 d := Multiset.eq_replicate.mpr ⟨hm.1,hz⟩
    exact hh (.inl (heq.symm ▸ pure_mem hq))
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb⟩ := Multiset.exists_cons_of_mem ha
  refine ⟨a,b,hb,ha',?_⟩
  by_contra! hz
  have ha'' := hm.2 a ha
  apply hh
  right
  refine Finset.mem_image.mpr ⟨a-1,Finset.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel (by omega),hb]
  have hc := hm.1
  rw [hb,Multiset.card_cons] at hc
  exact congrArg (a ::ₘ ·) (Multiset.eq_replicate.mpr ⟨by omega,hz⟩).symm

theorem of_box (ha : Admissible H) (hd : 2 ≤ d) (he : d < lastDegree H)
    (hu : n ≤ embDim H) (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : coeff H d ≤ n) (ht : coeff H d ≤ d)
    (hg : coeff H d + (n-1) + (coeff H d + n*(n-coeff H d)) < monomialCount n d) :
    ModalityAtLeast H 1 := by
  have hp := pos ha.wellFormed (by omega : 0 < d) he.le
  have hc := lex_cover (by omega : 0 < d-1) hm
  have h : Seed H d (lex H) :=
    ⟨ha,hd,he,hq.trans hu,ht,lex_layered ha _,lex_first H,by
      intro i hi
      rw [point_axis]
      exact Submodule.subset_span (hc (delta_mem (axis_box _ (hi.trans_le hq))))⟩
  obtain ⟨w,hw,hw'⟩ := choose_words hp (by omega : 0 < n)
    (show coeff H d + (n-1) + (coeff H d + n*(n-coeff H d) + 1) ≤ monomialCount n d by omega)
  have hw'' := fun i ↦ (hw' i).1
  refine lower h hu hq w hw hw'' (fun i ↦ (hw' i).2) ?_ (by omega)
  intro x
  obtain ⟨hs,hb⟩ := mix_box x hw''
  refine ⟨hs,fun i ↦ in_box hc ?_ (hb.shifted _)⟩
  have hs' : Supported (d-1+1) (mix w x) := by rwa [Nat.sub_add_cancel (by omega)]
  exact hs'.shifted _

end HilbertModality.Rows.AxisPatch

namespace HilbertModality.Rows
variable {n d q : ℕ} {H : HF}

theorem monomial_step (hn : 2 ≤ n) (d : ℕ) :
    monomialCount n d < monomialCount n (d+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [monomialCount,monomialCount,← Nat.multichoose_eq,← Nat.multichoose_eq,
    Nat.multichoose_succ_succ,Nat.lt_add_left_iff_pos,Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

theorem plateau_ineq (hn : 2 ≤ n) (hd : 3 ≤ d) (hp : 0 < q) (hq : q ≤ n)
    (hc : 3 ≤ n ∨ 5 ≤ d) (he : 4 ≤ d ∨ 2 ≤ q ∨ n = 4) :
    q + (n-1) + (q + n*(n-q)) < monomialCount n d := by
  by_cases hb : n = 2
  · subst n;rw [binary_monomials];omega
  have hh : n*(n-q) + n*q = n*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hq]
  have hm := higher_count (by omega : 3 ≤ n) hd
  by_cases h : 2 ≤ q
  · have ht : 2*n + 2*q ≤ n*q + 4 := by
      nlinarith only [show 3 ≤ n by omega,h]
    omega
  have h1 : q = 1 := by omega
  subst q
  rw [mul_one] at hh
  by_cases h : d = 3
  · have hn' : n = 4 := by omega
    subst d n;decide
  have h' := (higher_count (by omega : 3 ≤ n) (by omega : 3 ≤ d-1))
  have hl := monomial_step hn (d-1)
  rw [Nat.sub_add_cancel (by omega)] at hl
  omega

theorem plateau (ha : Admissible H) (hd : 3 ≤ d) (he : d < lastDegree H)
    (hn : 2 ≤ n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : coeff H d ≤ n) (ht : coeff H d ≤ d)
    (hc : 3 ≤ n ∨ 5 ≤ d) (hx : 4 ≤ d ∨ 2 ≤ coeff H d ∨ n = 4) :
    ModalityAtLeast H 1 :=
  AxisPatch.of_box ha (by omega) he hu hm hq ht
    (plateau_ineq hn hd (pos ha.wellFormed (by omega) he.le) hq hc hx)

end HilbertModality.Rows
