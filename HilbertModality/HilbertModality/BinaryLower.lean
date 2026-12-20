import HilbertModality.WeightRanks
import HilbertModality.WeightInvariant
import HilbertModality.TemplateAdmissible
import HilbertModality.Finiteness

/-! Infinitely many orbits on every function in row A. -/
noncomputable section
namespace HilbertModality.Binary
open Module Wt

theorem lower (t s : ℕ) (hs : 2 ≤ s) (ht : s+3 ≤ 2*(t+2))
    (hf : wellFormed (H t s) = true) : ModalityAtLeast (H t s) 1 := by
  let e := t+2+s
  let b := t+2
  let r := s/2+1
  have h : Fits e b r := by
    unfold e b r
    constructor <;> omega
  have hd : Fintype.card (Fin (radicalDim (H t s))) = Fintype.card (Words e b) := by
    simp [Words,e,b,radicalDim,H,block,List.sum_replicate]
    omega
  let B : Frame e b (radicalDim (H t s)) :=
    (Pi.basisFun ℂ (Fin (radicalDim (H t s)))).reindex (Fintype.equivOfCardEq hd)
  by_contra hn
  obtain ⟨S,hS,_,hc⟩ := (finitelyManyClasses_iff_finiteLawOrbits _).mp
    ((finitelyManyClasses_iff_not_one _).mpr hn)
  have hfam (n : ℕ) : ∃ y : S, law B r ((n:ℂ)+1) ∈ lawOrbit y.val := by
    obtain ⟨y,hy,hy'⟩ := hc _ (Wt.mem_X ((n:ℂ)+1) hf B h)
    exact ⟨⟨y,hy⟩,hy'⟩
  choose f hrep using hfam
  have hi : Function.Injective f := by
    intro n m he
    have hn := hrep n
    rw [he] at hn
    have hne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hm := invariant h hne (lawOrbit_trans (lawOrbit_symm hn) (hrep m))
    exact_mod_cast add_right_cancel hm
  exact Set.infinite_univ (α := ℕ) (Set.finite_univ_iff.mpr
    (by haveI := hS.to_subtype; exact Finite.of_injective f hi))

end HilbertModality.Binary

namespace HilbertModality

theorem rowA_lower {F : HF} (h : rowA F = true) : ModalityAtLeast F 1 := by
  have ho : OneTemplate F := by simp [OneTemplate,oneTests,h]
  have hf := (admissible_templates (.inr ho)).wellFormed
  unfold rowA at h
  generalize F.tail.count 2 = k at h
  generalize F.tail.count 1 = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hs⟩,ht⟩,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  exact Binary.lower t s hs ht hf

end HilbertModality
