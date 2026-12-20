import HilbertModality.NineShort
import HilbertModality.NineModel
import HilbertModality.QuadraticFinite

/-! F9. One quadratic layer of dimension two, with any scalar tail. -/
noncomputable section
namespace HilbertModality.Ternary.Nine
open Module Middle
variable {A : LocalModel} {x y z w : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

def F (s : ℕ) : HF := 1 :: 3 :: 2 :: 1 :: block 1 s

def code (e : ℕ) (i : Fin 11 → Bool) :=
  Table e (value (i 0)) (value (i 1)) (value (i 2)) (value (i 3)) (value (i 4))
    (value (i 5)) (value (i 6)) (value (i 7)) (value (i 8)) (value (i 9)) (value (i 10))

theorem normal (h : Stem A e x y z w) (ht : finrank ℂ (powerSpace A e) = 1) :
    Labelled A e := by
  rcases cases h with ⟨a,b,c,d,l,f,g,j,H⟩|⟨a,c,j,H⟩
  · exact H.normal.label
  have hl := h.len
  by_cases he : e = 3
  · subst e
    exact H.short h.cut ht
  exact H.long (by omega)

set_option maxHeartbeats 500000 in
theorem finite (s : ℕ) : FinitelyManyClasses (F s) := by
  apply Binary.cover (fun i ↦ Middle.Model (code (s+3) i))
  intro A ha
  have h2 : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have h3 : layerRank A 3 = 1 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  have hd : lastDegree (F s) = s+3 := by simp [F,block,lastDegree]
  rw [hd] at hn he
  have ht : finrank ℂ (powerSpace A (s+3)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+3) ([1,3,2] ++ List.replicate (s+1) 1)).sum = 1
    rw [show s+3 = ([1,3,2] : HF).length+s by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,w,h⟩ := stem h hn he (by omega) h2 h3 ht
  obtain ⟨a,b,c,d,l,f,g,j,u,v,p,ha',hb,hc,hd',hl,hf,hg,hj,hu,hv,hp,
    x,y,z,w,h,hw,hxw,hyw,hzw,hxy,hxz,hy,hyz,hz⟩ := normal h ht
  obtain ⟨i0,rfl⟩ := ha'.code
  obtain ⟨i1,rfl⟩ := hb.code
  obtain ⟨i2,rfl⟩ := hc.code
  obtain ⟨i3,rfl⟩ := hd'.code
  obtain ⟨i4,rfl⟩ := hl.code
  obtain ⟨i5,rfl⟩ := hf.code
  obtain ⟨i6,rfl⟩ := hg.code
  obtain ⟨i7,rfl⟩ := hj.code
  obtain ⟨i8,rfl⟩ := hu.code
  obtain ⟨i9,rfl⟩ := hv.code
  obtain ⟨i10,rfl⟩ := hp.code
  let I : Fin 11 → Bool := ![i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10]
  have hx : x^(s+3+1) = 0 := by
    have hh := Ideal.pow_mem_pow h.left (s+3+1)
    rw [hn] at hh
    exact hh
  have hh : code (s+3) I A ![x,y,z,w] :=
    ⟨hx,hw,hxw,hyw,hzw,hxy,hxz,hy,hyz,hz⟩
  refine ⟨I,realize hh (dimension _ _ _ _ _ _ _ _ _ _ _ _) ?_
    (fun f hf ↦ h.onto hn f (hf 0) (hf 1) (hf 2))⟩
  rw [ha.finrank_sum]
  simp [F,block,List.sum_replicate]
  omega

end HilbertModality.Ternary.Nine

namespace HilbertModality

theorem f9_finite {H : HF} (h : f9 H = true) : FinitelyManyClasses H := by
  unfold f9 at h
  generalize (H.drop 3).length = s at h
  rw [beq_iff_eq] at h
  subst H
  cases s with
  | zero => exact finite_132
  | succ t => exact Ternary.Nine.finite t

theorem f9_modality {H : HF} (h : f9 H = true) : ModalityExactly H 0 := by
  have ht : FiniteTemplate H := by simp [FiniteTemplate,finiteTests,h]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f9_finite h)

end HilbertModality
