import HilbertModality.ResonanceLaw
import HilbertModality.ResonanceInvariant
import HilbertModality.Finiteness
import HilbertModality.PlateauUpper
import HilbertModality.FiniteRows

/-! The resonant plateaux have infinitely many orbits. -/
noncomputable section
namespace HilbertModality.Resonance
open Module

theorem lower (t : ℕ) (ht : 2 ≤ t) (hm : t%3 = 1) : ModalityAtLeast (H t) 1 := by
  let r := (t+2)/3
  have h : Fits (t+1) r := by unfold r;constructor <;> omega
  have hf : wellFormed (H t) = true := by simp [wellFormed,H,block]
  have hd : Fintype.card (Fin (radicalDim (H t))) = Fintype.card (Words (t+1)) := by
    simp [Words,radicalDim,H,block,List.sum_replicate]
    omega
  let B : Frame (t+1) (radicalDim (H t)) :=
    (Pi.basisFun ℂ (Fin (radicalDim (H t)))).reindex (Fintype.equivOfCardEq hd)
  by_contra hn
  obtain ⟨S,hS,_,hc⟩ := (finitelyManyClasses_iff_finiteLawOrbits _).mp
    ((finitelyManyClasses_iff_not_one _).mpr hn)
  have hfam (n : ℕ) : ∃ y : S, law B r (n:ℂ) ∈ lawOrbit y.val := by
    obtain ⟨y,hy,hy'⟩ := hc _ (mem_X (n:ℂ) hf B h)
    exact ⟨⟨y,hy⟩,hy'⟩
  choose f hrep using hfam
  have hi : Function.Injective f := by
    intro n m he
    have hn := hrep n
    rw [he] at hn
    have he' := invariant h (lawOrbit_trans (lawOrbit_symm hn) (hrep m))
    have heq : n^2 = m^2 := by exact_mod_cast he'
    nlinarith
  exact Set.infinite_univ (α := ℕ) (Set.finite_univ_iff.mpr
    (by haveI := hS.to_subtype; exact Finite.of_injective f hi))

end HilbertModality.Resonance

/-! The full dichotomy in embedding dimension three for a plateau without a tail. -/
namespace HilbertModality

theorem modality_13_resonant (t : ℕ) (ht : 2 ≤ t) (hm : t%3 = 1) :
    ModalityExactly ([1,3] ++ block 2 t) 1 := by
  refine ⟨Resonance.lower t ht hm,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact Ternary.Ten.upper n

theorem modality_13_twos (t : ℕ) (ht : 1 ≤ t) :
    ModalityExactly ([1,3] ++ block 2 t) (if 2 ≤ t ∧ t%3 = 1 then 1 else 0) := by
  split
  · rename_i h
    exact modality_13_resonant t h.1 h.2
  by_cases hl : 2 ≤ t
  · exact modality_13_plateau t hl (by omega)
  have he : t = 1 := by omega
  subst t
  exact modality_132_tail 0

theorem finite_13_twos_iff (t : ℕ) (ht : 1 ≤ t) :
    FinitelyManyClasses ([1,3] ++ block 2 t) ↔ t = 1 ∨ t%3 ≠ 1 := by
  rw [finitelyManyClasses_iff_not_one]
  have he := modality_13_twos t ht
  split at he
  · exact iff_of_false (fun h ↦ h he.1) (by omega)
  · exact iff_of_true he.2 (by omega)

end HilbertModality
