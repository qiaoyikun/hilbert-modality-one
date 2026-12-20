import HilbertModality.GapFamily
import HilbertModality.RowDiagonal

noncomputable section
namespace HilbertModality.Rows.Gap
open TopLayer Lex
variable {H : HF} {R : System} {d r n i : ℕ}

def words (r : ℕ) (j : Fin 3) := binaryWord r (j.val+1)
def param (s : ℕ) : Vec 3 := ![1,(s:ℂ),-1-s]

theorem words_in (hr : 4 ≤ r) (i : Fin 3) : words r i ∈ box 2 r :=
  mem_box.mpr ⟨binary_card (by omega),binary_fits _ _⟩

theorem words_inj (r : ℕ) : Function.Injective (words r) := by
  intro i j he
  have hh := congrArg (Multiset.count 1) he
  rw [words,words,binary_count,binary_count] at hh
  exact Fin.ext (by omega)

theorem roots (hr : 4 ≤ r) (s i) (hi : i < 3) :
    ∑ j, param s j * ev (Line.pt 0 i) (words r j) = 0 := by
  have h₁ : r-1 ≠ 0 := by omega
  have h₂ : r-2 ≠ 0 := by omega
  have h₃ : r-3 ≠ 0 := by omega
  interval_cases i <;>
    norm_num [Fin.sum_univ_succ,param,words,binary_ev,Line.pt,Line.t,axis,h₁,h₂,h₃]

theorem rigid {A : Subst n}
    (he : ∀ i : Fin 3, ∃ c : ℂ, c ≠ 0 ∧ act A (Line.pt 0 i.val) = c • Line.pt 0 i.val) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i < 2, act A (axis i) = c • axis i := by
  obtain ⟨a,ha,h0⟩ := he 0
  obtain ⟨b,_,h1⟩ := he 1
  obtain ⟨c,_,h2⟩ := he 2
  change act A (axis 1) = a • axis 1 at h0
  norm_num [Line.pt,Line.t] at h1 h2
  rw [act_add,h1,h0] at h2
  have hf : b = c := by simpa [axis] using congrFun h2 0
  have hg : a = c := by simpa [axis] using congrFun h2 1
  rw [hf,← hg] at h1
  refine ⟨a,ha,fun i hi ↦ ?_⟩
  interval_cases i
  · exact h1
  exact h0

theorem same {s u : ℕ} {A : Subst (embDim H)} {c b : ℂ} (hr : 4 ≤ r) (hn : 2 ≤ embDim H)
    (hs : plain (box 2 r) ⊆ R r) (ha : ∀ i < 2, act A (axis i) = b • axis i)
    (he : ∀ p ∈ R r, Bounded 2 p → ∑ i, param u i * p (words r i) =
      c * ∑ i, param s i * pull A (words r i) p) : s = u := by
  have ht (j : Fin 3) : param u j = c * (b^r * param s j) := by
    have hd := delta_mem (words_in hr j)
    have hp := (box_mem hd).2
    have hv (i) : pull A (words r i) (delta (words r j)) = b^r * delta (words r j) (words r i) :=
      (scalar_pull hn ha (mem_box.mp (words_in hr i)).2 hp).trans
        (by rw [(mem_box.mp (words_in hr i)).1])
    simpa [hv,delta,(words_inj r).eq_iff,mul_assoc,mul_comm] using he _ (hs hd) hp
  have hh : c * b^r = 1 := by simpa [param] using (ht 0).symm
  have hu := ht 1
  rw [← mul_assoc,hh,one_mul] at hu
  exact Nat.cast_injective (R := ℂ) hu.symm

theorem binary_three (h : Setup H d r 2) (hr : 4 ≤ r) (hq : coeff H (r+1) = 3) :
    ModalityAtLeast H 1 := by
  let p := Line.pt 0
  let R := extend H (lex H) r p
  have sh : Shape H R d r 2 (last H) :=
    shape h (fun i _ ↦ Line.active _ i) (fun k q hk hq' ↦
      ⟨_,rfl,(Line.distinct _ q).full (by rw [Fintype.card_fin];omega)⟩)
  have hb (s : ℕ) : Bend H R d r (words r) (factors d (last H) (param s)) :=
    bend h sh (words_in hr) (fun i hi ↦ roots hr s i (by omega))
  let S := fun s ↦ data R d (last H) (words r) (param s)
  have hl (s) : S s 1 = plain (box (embDim H) 1) :=
    ((hb s).same (by decide) (by omega)).trans sh.low
  have hu (s) (B : Model H (S s)) := (hb s).letters sh.low B
  have hf (s) : S s (r+1) = points p (r+1) 3 := by
    exact ((hb s).same (by omega) (by omega)).trans (by unfold R;rw [after h,hq])
  let f := fun (_ : ℕ) (i : Fin 3) ↦ p i.val
  have ha (s i) : Active (embDim H) (f s i) := (Line.active _ _).mono h.upper
  refine labeled S (fun s ↦ (hb s).valid) hl hu f ha f ?_ ?_
  · intro s t B C u A hA i
    have hp := Line.distinct 0 3
    apply Arrow.match_point hA (hb s).valid (hl t) (hu _ B) (hu _ C) (hf s)
      (hp.full (by rw [Fintype.card_fin];omega)) hp.nonzero (ha t i) (hp.nonzero i)
    rw [hf]
    exact ⟨i,rfl⟩
  intro s t B C u A hA hpt
  obtain ⟨b,_,he⟩ := rigid hpt
  obtain ⟨c,hc⟩ := project_pair sh (hb s) (hb t) hA
  exact same hr h.upper sh.room he hc

theorem binary (h : Setup H d r 2) (hr : 4 ≤ r) (hq : coeff H (r+1) ≤ 3) :
    ModalityAtLeast H 1 := by
  rcases hq.eq_or_lt with he|he
  · exact binary_three h hr he
  exact axes_lower h (by omega) (by rw [binary_monomials];omega)

theorem ternary (h : Setup H d 3 3) (hq : coeff H 4 ≤ 3) : ModalityAtLeast H 1 := by
  apply axes_lower h hq
  change coeff H 4 + 3*(3-coeff H 4) + coeff H 4 < 10
  omega
end HilbertModality.Rows.Gap
