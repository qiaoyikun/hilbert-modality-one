import HilbertModality.ChainNormal
import HilbertModality.StretchData
import HilbertModality.Criterion

/-! Finiteness of the entire stretched family F2. -/
namespace HilbertModality

theorem stretched_finite {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    FinitelyManyClasses ([1,n] ++ block 1 s) := by
  apply (finitelyManyClasses_iff_finiteLawOrbits _).mpr
  apply stretched_X hn hs (fun d S ↦
    ∃ R : Set (Law d), R.Finite ∧ R ⊆ S ∧ ∀ β ∈ S, ∃ γ ∈ R, β ∈ lawOrbit γ)
  intro S hS
  have h (β : S) : ∃ w : Fin (n-1) → Bool, Chain.Normal β.val s w := by
    obtain ⟨hc,ha,hz,hd⟩ := hS _ β.property
    exact Chain.normal hn hs hc ha hz hd
  exact law_representatives (fun β ↦ Chain.Normal β s) h fun hb hc ↦
    Chain.normal_orbit (hS _ hb).1 (hS _ hc).1

theorem stretched_modality {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ModalityExactly ([1,n] ++ block 1 s) 0 :=
  (finitenessCriterion _ (stretched_admissible hn hs)).mpr (stretched_finite hn hs)

theorem f2_modality {H : HF} (hf : f2 H = true) : ModalityExactly H 0 := by
  have he := Bool.and_eq_true_iff.mp hf
  have hh := Bool.and_eq_true_iff.mp he.1
  have hn : 2 ≤ embDim H := of_decide_eq_true hh.1
  have hs : 1 ≤ (H.drop 2).length := of_decide_eq_true hh.2
  rw [beq_iff_eq.mp he.2]
  exact stretched_modality (by omega) hs

end HilbertModality
