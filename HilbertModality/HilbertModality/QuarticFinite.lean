import HilbertModality.QuarticSocle
import HilbertModality.QuarticModel
import HilbertModality.QuarticScale
import HilbertModality.TemplateAdmissible

/-! Finite template F6. Here the tail begins in degree four
and has at least two layers. -/
noncomputable section
namespace HilbertModality.Binary.Quartic
open Module

def F (s : ℕ) : HF := 1 :: 2 :: 3 :: 4 :: 1 :: 1 :: block 1 s

theorem deg (s : ℕ) : lastDegree (F s) = s+5 := by
  simp [F,block,lastDegree]

theorem normal {s : ℕ} {A : LocalModel} (ha : HasHilbert A (F s)) :
    ∃ i j k, Form A (s+5) (val i) (val j) (val k) := by
  have hr : layerRank A 4 = 1 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [deg] at hn he
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hx⟩ := fourth h hn he (by omega)
  have hp := Scalar.principal (d := 3) h.left hn hr hx
  obtain ⟨z,hg,hm⟩ := Scalar.shear (d := 3) h hp
  have ht : finrank ℂ (powerSpace A (s+5)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+5) ([1,2,3,4] ++ List.replicate (s+2) 1)).sum = 1
    rw [show s+5 = ([1,2,3,4] : HF).length+(s+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨a,b,c,hf⟩ := socle hg hp hm (by omega : 4 ≤ s+5) he ht
  exact normalize hf hn (by omega)

theorem finite (s : ℕ) : FinitelyManyClasses (F s) := by
  apply cover (fun i : Bool × Bool × Bool ↦ Alg (s+5) (val i.1) (val i.2.1) (val i.2.2))
  intro A ha
  obtain ⟨i,j,k,x,y,h,hm,h1,h2,h3⟩ := normal ha
  have hn := ha.2.2.1
  rw [deg] at hn
  refine ⟨(i,j,k),presentation h ⟨_,hn⟩ (h.vanish hn).1 hm h1 h2 h3 ?_⟩
  rw [ha.finrank_sum]
  simp [F,block,List.sum_replicate]
  omega

end HilbertModality.Binary.Quartic

namespace HilbertModality

theorem f6_finite {F : HF} (h : f6 F = true) : FinitelyManyClasses F := by
  unfold f6 at h
  generalize (F.drop 4).length = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hs,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact Binary.Quartic.finite t

theorem f6_modality {F : HF} (hf : f6 F = true) : ModalityExactly F 0 := by
  have ht : FiniteTemplate F := by simp [FiniteTemplate,finiteTests,hf]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f6_finite hf)

end HilbertModality
