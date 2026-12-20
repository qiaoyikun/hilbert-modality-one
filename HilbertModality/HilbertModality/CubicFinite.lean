import HilbertModality.CubicShort
import HilbertModality.CubicModel
import HilbertModality.CubicSocle
import HilbertModality.TemplateAdmissible

/-! Finite template F5, including the one-layer cubic endpoint. -/
noncomputable section
namespace HilbertModality.Binary.Cubic
open Module

def F (s : ℕ) : HF := 1 :: 2 :: 3 :: 1 :: block 1 s

theorem deg (s : ℕ) : lastDegree (F s) = s+3 := by
  simp [F,block,lastDegree]

theorem normal {s : ℕ} {A : LocalModel} (ha : HasHilbert A (F s)) : Normal A (s+3) := by
  have hr : layerRank A 3 = 1 := by rw [ha.2.2.2];rfl
  have hd : 3 ≤ lastDegree (F s) := by rw [deg];omega
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [deg] at hn he
  obtain ⟨x,y,h,hp⟩ := generators_cube ha hr hd
  obtain ⟨z,hg,hm⟩ := cube_form h hp
  obtain ⟨hx,hb,hc⟩ := socle hg hp hm (by omega : 3 ≤ s+3) he
  have ht : finrank ℂ (powerSpace A (s+3)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+3) ([1,2,3] ++ List.replicate (s+1) 1)).sum = 1
    rw [show s+3 = ([1,2,3] : HF).length+s by simp [Nat.add_comm],List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨b,hb'⟩ := proportional ht (Ideal.pow_mem_pow hg.left _) hx hb
  obtain ⟨c,hc'⟩ := proportional ht (Ideal.pow_mem_pow hg.left _) hx hc
  rw [← Algebra.smul_def] at hb' hc'
  cases s with
  | zero => exact scale_short hg ht hn hx hm hb'.symm hc'.symm
  | succ s => exact scale_long hg hn (by omega) hm hb'.symm hc'.symm

theorem finite (s : ℕ) : FinitelyManyClasses (F s) := by
  apply cover (fun i : Fin 4 × Fin 4 × Fin 4 ↦ Alg (s+3) (val i.1) (val i.2.1) (val i.2.2))
  intro A ha
  obtain ⟨x,y,i,j,k,h,h1,h2,h3⟩ := normal ha
  have hn := ha.2.2.1
  rw [deg] at hn
  refine ⟨(i,j,k),presentation h ⟨_,hn⟩ (h.vanish hn).1 h1 h2 h3 ?_⟩
  rw [ha.finrank_sum]
  simp [F,block,List.sum_replicate]
  omega

end HilbertModality.Binary.Cubic

namespace HilbertModality

theorem f5_finite {F : HF} (h : f5 F = true) : FinitelyManyClasses F := by
  unfold f5 at h
  generalize (F.drop 3).length = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hs,rfl⟩ := h
  cases s with
  | zero => omega
  | succ s => exact Binary.Cubic.finite s

theorem f5_modality {F : HF} (hf : f5 F = true) : ModalityExactly F 0 := by
  have ht : FiniteTemplate F := by simp [FiniteTemplate,finiteTests,hf]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f5_finite hf)

end HilbertModality
