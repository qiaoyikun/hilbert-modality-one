import HilbertModality.PairStrict
import HilbertModality.Defect

noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {d q t : ℕ}

namespace Strict

theorem estimate (hd : 3 ≤ d) (hq : q ≤ 3) (ht : 0 < t) (hb : q+t < 2*d+1) :
    dim q + t*(q+t) ≤ t*(2*d+1) := by
  have hm : dim q ≤ 2*d-q := by unfold dim;split <;> omega
  have hv : 1 ≤ 2*d+1-(q+t) := by omega
  have he : dim q ≤ t*(2*d+1-(q+t)) := by
    nlinarith only [show dim q + 1 ≤ t + (2*d+1-(q+t)) by omega,
      show 1 ≤ t from ht,hv]
  rw [Nat.mul_sub] at he
  have := Nat.mul_le_mul_left t hb.le
  omega

theorem lower (h : Info H d q t) (ht : 0 < t) (hu : q+t < 2*d+1) :
    ModalityAtLeast H 1 := by
  have hd := h.depth
  let w := fun i : Fin t × Slot d ↦ i.2.val
  have hw (i) : (w i).card = d := (mem_box.mp (info (by omega) i.2.property).1).1
  let b := dim q + t*(q+t) - 1
  have hb : natDim (b+1) ≤ affineDim (good d q t) := by
    rw [dimension (by omega) h.width h.bound,natDim_le_natDim]
    have he := estimate hd h.width ht hu
    have hp : 0 < dim q := by unfold dim;split <;> decide
    unfold b;omega
  refine Rows.count _ (data H q) (fun x ↦ valid h) hb ?_
  intro y hy C
  refine ⟨Orbit.cover (mat q) w (family q y) Prod.fst,?_,?_⟩
  · have hp (s i j) : PolyOn id (fun z : Orbit.Params (dim q) (Fin t) (Fin q ⊕ Fin t) ↦
        mat q s (z ∘ Sum.inl) i j) :=
      poly (v := fun z : Orbit.Params (dim q) (Fin t) (Fin q ⊕ Fin t) ↦ z ∘ Sum.inl)
        (fun _ ↦ PolyOn.coord id _) s i j
    simpa [b] using Orbit.dimension (mat q) hp scale w hw (family q y) Prod.fst
  intro x hx B u
  obtain ⟨A,hA⟩ := u.matrix (letters h hx B) (letters h hy C)
  have ha : Action u (sub A) := ⟨hA,valid h hx,first h _,second h _,second h _,
    letters h hx B,letters h hy C⟩
  obtain ⟨s,z,hz,he⟩ := pack ha h.width (marked h ha)
  have hmem (i) : elem d (fun j ↦ x (i,j)) ∈ reads (data H q x) := by
    apply read (k := d) (by omega)
    rw [here h];exact ⟨.inr i,rfl⟩
  choose c hc using fun i ↦ Arrow.coefficients hA (valid h hy)
    (by omega : 0 < d) (here h y) (hmem i) (elem_normal (by omega) _).supp
  refine Set.mem_iUnion.mpr ⟨s,Sum.elim z (fun p ↦ c p.1 p.2),hz,?_⟩
  funext i
  symm
  rw [← elem_at (by omega : 0 < d) (fun j ↦ x (i.1,j)) i.2,hc _ _ (hw i)]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (c i.1 j * ·) (pull_window (P := fun i ↦ i < 3) (Q := fun i ↦ i < 3)
    (mem_box.mp (info (by omega) i.2.property).1).2 (normal (by omega) h.width y j).bound
    (fun k hk l _ ↦ he k hk l))

end Strict

end HilbertModality.Rows.Pair

/-! All ternary sequences with five quadratic outputs, excluding F11 and
assuming the fourth coefficient is at most three. -/
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {d q t : ℕ}

theorem proper (h : Shape H d) (hb : coeff H d < 2*d+1) (ht : coeff H (d+1) ≤ 3) :
    ModalityAtLeast H 1 := by
  have hd := h.depth
  by_cases he : coeff H (d+1) < coeff H d
  · have hi := Nat.add_sub_of_le he.le
    apply Strict.lower (t := coeff H d - coeff H (d+1))
      ⟨h,ht,hi.symm,rfl,hi.trans_le hb.le⟩ (by omega)
    rwa [hi]
  have hl := pos h.adm.wellFormed (by omega : 0 < d) h.len
  have he' : d < lastDegree H := by
    by_contra! hs
    rw [beyond (by omega)] at he
    omega
  exact Tail.lower h he' (by omega)

theorem lower (ha : Admissible H) (hf : ¬ FiniteTemplate H) (hn : embDim H = 3)
    (he : 3 ≤ lastDegree H) (h₂ : coeff H 2 = 5) (h₃ : coeff H 3 ≤ 7)
    (h₄ : coeff H 4 ≤ 3) : ModalityAtLeast H 1 := by
  rcases h₃.eq_or_lt with h₃|h₃
  · have hl : 4 ≤ lastDegree H := by
      by_contra! ht
      have hh : H = [1,3,5,7] := by
        have hx := take_four ha he
        rw [hn,h₂,h₃,List.take_of_length_le (by unfold lastDegree at ht;omega)] at hx
        exact hx
      exact hf (hh.symm ▸ (by unfold FiniteTemplate;decide : FiniteTemplate [1,3,5,7]))
    have h₅ : coeff H 5 ≤ coeff H 4 := down ha (by decide : 0 < 4) (by omega)
    refine proper (d := 4) ⟨ha,by decide,hl,hn,?_⟩ (by omega) (h₅.trans h₄)
    intro k hk hu
    interval_cases k
    · exact h₂
    exact h₃
  refine proper (d := 3) ⟨ha,le_rfl,he,hn,?_⟩ h₃ h₄
  intro k hk hu
  rw [show k = 2 by omega];exact h₂

end HilbertModality.Rows.Pair
