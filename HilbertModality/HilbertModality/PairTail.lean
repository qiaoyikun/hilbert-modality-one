import HilbertModality.PairCompress
import HilbertModality.AxisInvariant

noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {d n q t : ℕ} {f : Row}

theorem select (s t : Finset W) {m} (h : t.card + m ≤ s.card) :
    ∃ w : Fin m → W, Function.Injective w ∧ ∀ j, w j ∈ s ∧ w j ∉ t := by
  have ht : Fintype.card (Fin m) ≤ Fintype.card ↥(s \ t) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact le_trans (by omega) (Finset.le_card_sdiff t s)
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le ht
  exact ⟨fun i ↦ (w i).val,fun _ _ he ↦ w.injective (Subtype.ext he),
    fun i ↦ Finset.mem_sdiff.mp (w i).property⟩

namespace Tail
open AxisPatch

theorem choose (hd : 3 ≤ d) (hq : 0 < q) (hu : q ≤ 3) :
    ∃ w : Fin (4-q+1) → W, Function.Injective w ∧
      ∀ i, w i ∈ window 2 d ∧ Good q d (w i) := by
  let s := (Finset.range (q-1)).image fun i ↦ pure (i+1) d
  have hh : s.card ≤ q-1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have ht : s.card + (4-q+1) ≤ (window 2 d).card := by
    rw [win_card,binary_monomials]
    omega
  obtain ⟨w,hw,he⟩ := select _ _ ht
  refine ⟨w,hw,fun i ↦ ⟨(he i).1,?_⟩⟩
  obtain ⟨hc,hf⟩ := win_mem.mp (he i).1
  obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (w i).card by omega)
  have hj' := hf _ hj
  obtain ⟨a,ha⟩ := Multiset.exists_cons_of_mem hj
  refine ⟨hc,?_,j,a,ha,by omega,?_⟩
  · intro hp
    obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp hp
    have := Finset.mem_range.mp hl
    have heq := (Multiset.eq_replicate.mp hl'.symm).2 j hj
    apply (he i).2
    exact Finset.mem_image.mpr ⟨l-1,Finset.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel (by omega)];exact hl'⟩
  rw [ha,Multiset.card_cons] at hc
  obtain ⟨l,hl⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < a.card)
  rw [ha] at hf
  have := hf l (Multiset.mem_cons_of_mem hl)
  exact ⟨l,hl,by omega⟩

section
variable {w : Fin t → W} (hw : ∀ i, w i ∈ window 2 d)
include hw
theorem scope (x : Vec t) (a) (ha : ¬ Inside Scope a) : mix w x a = 0 :=
  mix_zero _ fun i he ↦ ha (he.symm ▸ (win_mem.mp (hw i)).2)

theorem normal (x : Vec t) : Normal d (mix w x) := by
  have hh (i) : w i ∈ box 3 d := by
    obtain ⟨hc,hf⟩ := win_mem.mp (hw i)
    exact mem_box.mpr ⟨hc,fun j hj ↦ by have := hf _ hj;omega⟩
  obtain ⟨hs,hb⟩ := mix_box x hh
  refine ⟨hs,hb,?_⟩
  intro a _
  by_cases ha : 0 ∈ a
  · rw [norm,if_pos ha,scope hw x a (by intro ht;have := ht 0 ha;unfold Scope at *;omega),
      scope hw x (a.map cut)]
    intro h
    have := h 0 (Multiset.mem_map.mpr ⟨0,ha,rfl⟩)
    unfold Scope at *
    omega
  rw [norm,if_neg ha]

theorem allowed (hd : 3 ≤ d) (x : Vec t) : Allowed d rows (mix w x) := by
  have ht : Normal (d-1+1) (mix w x) := by
    rw [Nat.sub_add_cancel (by omega)];exact normal hw x
  exact ⟨(normal hw x).supp,fun i ↦ (ht.step (by omega) i).mem (by omega)⟩

end

variable {w : Fin t → W} (h : Shape H d) (he : d < lastDegree H) (hq : coeff H d ≤ 3)

include h he hq
theorem seed : Seed H d rows := by
  have hd := h.depth
  exact ⟨h.adm,by omega,he,by rw [h.first];exact hq,by omega,layered h,
    by rw [h.first];exact Pair.low,fun i hi ↦
      (normal_axis (hi.trans_le hq) (d-1)).mem (by omega)⟩

theorem transfer {n : ℕ} (hn : embDim H = n) {f g : Row} (hf : Allowed d rows f)
    (hg : Allowed d rows g) {B : Model H (system H d rows f)}
    {C : Model H (system H d rows g)} {u : Arrow B C} {A : Subst n} (hu : u.Has A) :
    ∃ c : ℂ, ∀ a, Good (coeff H d) d a → f a = c^d * pull A a g := by
  subst n
  exact invariant (seed h he hq) hf hg hu

theorem lower : ModalityAtLeast H 1 := by
  have hd := h.depth
  have hp := pos h.adm.wellFormed (show 0 < d by omega) he.le
  obtain ⟨w,hi,hw⟩ := choose hd hp hq
  have hx := fun i ↦ (hw i).1
  let q := coeff H d
  let S := fun x ↦ system H d rows (mix w x)
  have hs := seed h he hq
  have ha (x) := allowed hx hd x
  have hv (x) : Valid H (S x) := AxisPatch.valid hs (ha x)
  have hl (x) (B : Model H (S x)) : B.letters 3 :=
    h.first ▸ AxisPatch.letters hs (ha x) B
  refine Rows.count Set.univ S (fun x _ ↦ hv x) (k := 4-q) ?_ ?_
  · rw [Extra.univ_dim,Fintype.card_fin]
  intro y _ C
  let f := fun σ (z : Vec (4-q)) i ↦ pull (mat σ z) (w i) (mix w y)
  refine ⟨⋃ σ, f σ '' Set.univ,affineDim_iUnion_le ?_,?_⟩
  · intro σ
    have hg (i) : PolyOn id (fun z ↦ f σ z i) := pull_poly (poly σ) _ _
    exact (affineDim_polynomial_image _ hg).trans_eq (by rw [Extra.univ_dim,Fintype.card_fin])
  intro x _ B u
  obtain ⟨A,hA⟩ := u.matrix (hl _ B) (hl _ C)
  have h1 : S x 1 = plain (box 3 1) := (lower_rows hs _ (by omega)).trans Pair.low
  have h2 (x) : S x 2 = rows 2 := lower_rows hs _ (by omega)
  have ht : Action u (sub A) := ⟨hA,hv x,h1,h2 x,h2 y,hl _ B,hl _ C⟩
  have hm := mark ht (by omega : 2 ≤ d) (mid hs _) (mid hs _)
  obtain ⟨c,hc⟩ := transfer h he hq h.first (ha x) (ha y) hA
  obtain ⟨σ,z,hz⟩ := pack ht hm hq c
  refine Set.mem_iUnion.mpr ⟨σ,z,Set.mem_univ _,?_⟩
  funext i
  change pull (mat σ z) (w i) (mix w y) = x i
  rw [← mix_at hi x i,hc _ (hw i).2,← smul_eq_mul,
    ← show _ = c^d • pull (sub A) (w i) (mix w y) by
      simpa only [(hw i).2.1] using pull_smul (sub A) (mix w y) (w i) c]
  exact pull_window (win_mem.mp (hx i)).2 (scope hx y) hz
end Tail
end HilbertModality.Rows.Pair
