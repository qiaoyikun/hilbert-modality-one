import HilbertModality.EightModel
import HilbertModality.EightNormal
import HilbertModality.EightDouble
import HilbertModality.TripleFinite

/-! F8, a plateau of threes ending in degrees three through five. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {a b : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def F (s : ℕ) : HF := 1 :: 2 :: 3 :: 3 :: block 3 s

def code (e : ℕ) : (Bool × Bool × Bool × Bool) ⊕ Fin (e+1) →
    ∀ A : LocalModel, (Fin 2 → A.carrier) → Prop
  | .inl (i,j,k,l) => Table e (value i) (value j) (value k) (value l)
  | .inr k => Simple e k.val

theorem finite (s : ℕ) (hs : s ≤ 2) : FinitelyManyClasses (F s) := by
  let e := s+3
  apply cover (fun i ↦ Middle.Model (code e i))
  intro A ha
  have hr : layerRank A 3 = 3 := by rw [ha.2.2.2];rfl
  have hn : maximal A^(e+1) = ⊥ := by
    rw [show e = lastDegree (F s) by simp [F,e,block,lastDegree]]
    exact ha.2.2.1
  have hl : 3 ≤ e := by unfold e;omega
  have h6 : maximal A^6 = ⊥ :=
    bot_unique ((Ideal.pow_le_pow_right (by unfold e;omega : e+1 ≤ 6)).trans hn.le)
  have hd : finrank ℂ A.carrier = e+1+(e+(e-1)) := by
    rw [ha.finrank_sum]
    simp [F,e,block,List.sum_replicate]
    omega
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hy⟩ := pivot h hr
  rcases hy with hy|⟨r,hr⟩
  · obtain ⟨a,b,c,d,hc⟩ := triple h6 h hy
    obtain ⟨a,b,c,d,ha,hb,hc,hd',x,y,hg,he⟩ := hc.normal h6
    obtain ⟨i,rfl⟩ := ha.code
    obtain ⟨j,rfl⟩ := hb.code
    obtain ⟨k,rfl⟩ := hc.code
    obtain ⟨l,rfl⟩ := hd'.code
    obtain ⟨hx,hy⟩ := hg.vanish hn
    have hz : x^(e-1)*y^2 ∈ maximal A^(e+1) := by
      rw [show maximal A^(e+1) = maximal A^(e-1)*maximal A^2 by
        rw [← pow_add,show e-1+2 = e+1 by omega]]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hg.left _) (Ideal.pow_mem_pow hg.right _)
    rw [hn] at hz
    have hp : code e (.inl (i,j,k,l)) A ![x,y] := ⟨hx,hy,hz,he⟩
    exact ⟨.inl (i,j,k,l),realize hp (triple_bound _ _ _ _ _) hd
      (fun f hf ↦ hg.onto hn f (hf 0) (hf 1))⟩
  obtain ⟨x,y,p,hg,hp⟩ := simple h hn hr
  obtain ⟨y,k,hg,hk,he⟩ := double hn hg hp
  cases k with
  | zero =>
    rw [pow_zero] at he
    exact (hg.left (isUnit_of_mul_eq_one x _ he)).elim
  | succ k =>
    obtain ⟨hx,hy⟩ := hg.vanish hn
    have hi : code e (.inr ⟨k,by omega⟩) A ![x,y] := ⟨hx,hy,(hg.swap.vanish hn).1,he⟩
    exact ⟨.inr ⟨k,by omega⟩,realize hi (simple_bound _ _) hd
      (fun f hf ↦ hg.onto hn f (hf 0) (hf 1))⟩

end HilbertModality.Binary.Eight

namespace HilbertModality

theorem f8_finite {H : HF} (h : f8 H = true) : FinitelyManyClasses H := by
  unfold f8 at h
  generalize (H.drop 3).length = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hl,hu⟩,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hl
  exact Binary.Eight.finite t (by omega)

theorem f8_modality {H : HF} (h : f8 H = true) : ModalityExactly H 0 := by
  have ht : FiniteTemplate H := by simp [FiniteTemplate,finiteTests,h]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f8_finite h)

end HilbertModality
