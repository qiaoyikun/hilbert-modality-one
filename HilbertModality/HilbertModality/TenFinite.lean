import HilbertModality.TenScale
import HilbertModality.TenSplitScale
import HilbertModality.TenModel
import HilbertModality.TripleFinite

/-! F10, all nonresonant two-dimensional plateaux in embedding dimension three. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {x y : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier

def F (n : ℕ) : HF := 1 :: 3 :: 2 :: 2 :: block 2 n

def code (n : ℕ) : Option (Fin (n+5)) × Bool × Bool × Bool × Bool →
    ∀ A : LocalModel, (Fin 3 → A.carrier) → Prop
  | (none,i,j,k,l) => Fork n (value i) (value j) (value k) (value l)
  | (some p,i,j,k,l) => Table n p.val (value i) (value j) (value k) (value l)

theorem finite (n : ℕ) (hmod : (n+2)%3 ≠ 1) : FinitelyManyClasses (F n) := by
  apply Binary.cover (fun i ↦ Middle.Model (code n i))
  intro A ha
  have hr : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^(n+3+1) = ⊥ := by
    rw [show n+3 = lastDegree (F n) by simp [F,block,lastDegree]]
    exact ha.2.2.1
  have ht : finrank ℂ (powerSpace A (n+3)) = 2 := by
    rw [ha.power_rank]
    change (List.drop (n+3) ([1,3] ++ List.replicate (n+2) 2)).sum = 2
    rw [show n+3 = ([1,3] : HF).length+(n+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  have hd : finrank ℂ A.carrier = n+4+(n+4) := by
    rw [ha.finrank_sum]
    simp [F,block,List.sum_replicate]
    omega
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,h,dir,hx⟩ := direction h hn hr
  obtain ⟨y,h,hy⟩ := square_cases hn h hx dir
  have hm : y*z ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir h.left
      (by rw [pow_two];exact Ideal.mul_mem_mul h.mid h.right) (by linear_combination y*hx)
  have hw : z^2 ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir h.left (Ideal.pow_mem_pow h.right _)
      (by linear_combination z*hx)
  have vanish {v} (hv : v ∈ maximal A) : v^(n+4) = 0 := by
    have h0 := Ideal.pow_mem_pow hv (n+4)
    rw [hn] at h0
    exact h0
  rcases hy with hy|hy
  · obtain ⟨b,c,l,m,hs⟩ := start_split hn h dir hx hy hm hw
    obtain ⟨b,c,l,m,hb,hc,hl,hm,x,y,z,h,h0,h1,h2,h3⟩ := hs.normal hn
    obtain ⟨i,rfl⟩ := hb.code
    obtain ⟨j,rfl⟩ := hc.code
    obtain ⟨k,rfl⟩ := hl.code
    obtain ⟨l,rfl⟩ := hm.code
    have hv : code n (none,i,j,k,l) A ![x,y,z] :=
      ⟨vanish h.left,vanish h.mid,h0,h1,h2,h3⟩
    exact ⟨(none,i,j,k,l),realize hv (fork_bound _ _ _ _ _) hd
      (fun f hf ↦ h.onto hn f (hf 0) (hf 1) (hf 2))⟩
  obtain ⟨d,c,hc⟩ := top_write hn h dir hx hm
  obtain ⟨m,l,hl⟩ := top_write hn h dir hx hw
  have hs : Raw A n c d l m := ⟨x,y,z,⟨h,hn,hx,hy,hm,hw⟩,hc,hl⟩
  obtain ⟨p,c,d,l,m,_,hu,hc,hd',hl,hm,x,y,z,h,h0,h1,h2,h3⟩ := hs.normal hmod
  obtain ⟨i,rfl⟩ := hc.code
  obtain ⟨j,rfl⟩ := hd'.code
  obtain ⟨k,rfl⟩ := hl.code
  obtain ⟨l,rfl⟩ := hm.code
  let q : Fin (n+5) := ⟨p,by omega⟩
  have hv : code n (some q,i,j,k,l) A ![x,y,z] :=
    ⟨vanish h.left,top_zero hn (Ideal.pow_mem_pow h.left _) h.mid,h0,h1,h2,h3⟩
  exact ⟨(some q,i,j,k,l),realize hv (sq_bound _ _ _ _ _ _) hd
    (fun f hf ↦ h.onto hn f (hf 0) (hf 1) (hf 2))⟩

end HilbertModality.Ternary.Ten

namespace HilbertModality

theorem f10_finite {H : HF} (h : f10 H = true) : FinitelyManyClasses H := by
  unfold f10 at h
  generalize (H.drop 2).length = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨hl,hu⟩,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hl
  exact Ternary.Ten.finite t hu

theorem f10_modality {H : HF} (h : f10 H = true) : ModalityExactly H 0 := by
  have ht : FiniteTemplate H := by simp [FiniteTemplate,finiteTests,h]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f10_finite h)

end HilbertModality
