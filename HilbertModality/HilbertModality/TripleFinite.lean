import HilbertModality.TripleModel
import HilbertModality.TripleNormal
import HilbertModality.TripleStart
import HilbertModality.TemplateAdmissible

/-! The full ternary quadratic layer followed by at least two ones (F12). -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {x y : A.carrier}

def F (s : ℕ) : HF := 1 :: 3 :: 6 :: 1 :: 1 :: block 1 s

theorem degree (s : ℕ) : lastDegree (F s) = s+4 := by
  simp [F,block,lastDegree]

theorem normal {s : ℕ} (ha : HasHilbert A (F s)) : Normal A (s+4) := by
  have hr : layerRank A 3 = 1 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [degree] at hn he
  have hd : 4 ≤ s+4 := by omega
  have ht : finrank ℂ (powerSpace A (s+4)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+4) ([1,3,6] ++ List.replicate (s+2) 1)).sum = 1
    rw [show s+4 = ([1,3,6] : HF).length+(s+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,hg,hp⟩ := choose_cube h hr hn he hd
  obtain ⟨y,z,hg,hy,hz⟩ := adapt hg hp
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := start hg hp hy hz (by omega : 3 ≤ s+4) he ht
  exact normalize hn hd hh.reduce

def value (i : Bool) : ℂ := if i then 1 else 0

theorem Bit.code {v : ℂ} (hv : Bit v) : ∃ i, v = value i := by
  rcases hv with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem finite (s : ℕ) : FinitelyManyClasses (F s) := by
  apply Binary.cover (fun i : Bool × Bool × Bool × Bool × Bool ↦
    Alg (s+4) (value i.1) (value i.2.1) (value i.2.2.1) (value i.2.2.2.1) (value i.2.2.2.2))
  intro A ha
  obtain ⟨a,c,u,v,w,ha',hc,hu,hv,hw,h⟩ := normal ha
  obtain ⟨i,rfl⟩ := ha'.code
  obtain ⟨j,rfl⟩ := hc.code
  obtain ⟨k,rfl⟩ := hu.code
  obtain ⟨l,rfl⟩ := hv.code
  obtain ⟨m,rfl⟩ := hw.code
  have hn := ha.2.2.1
  rw [degree] at hn
  refine ⟨(i,j,k,l,m),presentation h hn ?_⟩
  rw [ha.finrank_sum]
  simp [F,block,List.sum_replicate]
  omega

end HilbertModality.Ternary

namespace HilbertModality

theorem f12_finite {F : HF} (h : f12 F = true) : FinitelyManyClasses F := by
  unfold f12 at h
  generalize (F.drop 3).length = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hs,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact Ternary.finite t

theorem f12_modality {F : HF} (hf : f12 F = true) : ModalityExactly F 0 := by
  have ht : FiniteTemplate F := by simp [FiniteTemplate,finiteTests,hf]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f12_finite hf)

end HilbertModality
