import HilbertModality.SevenNormal
import HilbertModality.SevenModel
import HilbertModality.TripleFinite

/-! F7, a pair of cubics followed by scalar layers. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def code (e : ℕ) (i : Fin 9 → Bool) :=
  Table e (value (i 0)) (value (i 1)) (value (i 2)) (value (i 3))
    (value (i 4)) (value (i 5)) (value (i 6)) (value (i 7)) (value (i 8))

theorem times (hg : Gen A x y) (hn : maximal A^(e+1) = ⊥) (hl : 5 ≤ e)
    {v : A.carrier} (hv : v = φ b*x^(e-1)+φ c*x^e) : x*v = φ b*x^e := by
  rw [hv,mul_add,mul_left_comm x (φ b),← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ e),mul_left_comm x (φ c),← pow_succ',
    (hg.vanish hn).1,mul_zero,add_zero]

set_option maxHeartbeats 700000 in
theorem coded (h : Normal A e) (hn : maximal A^(e+1) = ⊥) (hl : 5 ≤ e) :
    ∃ i x y w, Gen A x y ∧ code e i A ![x,y,w] := by
  rcases h with ⟨b,c,hb,hc,x,y,h,h1,h2⟩|⟨d,b,c,hd,hb,hc,x,y,h,h1,h2,h3⟩|
    ⟨a,q,b,c,ha,hq,hb,hc,x,y,h,h1,h2,h3,h4⟩
  · obtain ⟨i,rfl⟩ := hb.code
    obtain ⟨j,rfl⟩ := hc.code
    refine ⟨![false,true,false,false,false,i,j,false,i],x,y,x*y^2,h,?_⟩
    have hh := times h hn hl h2
    simp only [code,Table,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,
      show value false = 0 from rfl,show value true = 1 from rfl,map_zero,map_one,zero_mul,
      one_mul,zero_add,add_zero]
    refine ⟨(h.vanish hn).1,?_,h1,trivial,h2,?_,?_,?_⟩
    · linear_combination x*h1
    · linear_combination y*h1
    · linear_combination hh
    · linear_combination y^3*h1
  · obtain ⟨i,rfl⟩ := hd.code
    obtain ⟨j,rfl⟩ := hb.code
    obtain ⟨k,rfl⟩ := hc.code
    refine ⟨![true,false,j,k,false,false,i,false,j],x,y,x^2*y,h,?_⟩
    have hh := times h hn hl h3
    simp only [code,Table,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,
      show value false = 0 from rfl,show value true = 1 from rfl,map_zero,map_one,zero_mul,
      one_mul,zero_add,add_zero]
    refine ⟨(h.vanish hn).1,h1,trivial,h3,h2,?_,?_,?_⟩
    · linear_combination h1
    · linear_combination hh
    · linear_combination x*y*h1
  obtain ⟨i,rfl⟩ := ha.code
  obtain ⟨j,rfl⟩ := hq.code
  obtain ⟨k,rfl⟩ := hb.code
  obtain ⟨l,rfl⟩ := hc.code
  refine ⟨![i,false,k,l,true,false,false,false,j],x,y,y^3,h,?_⟩
  have hm := (h.vanish hn).2
  simp only [code,Table,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,
      show value false = 0 from rfl,show value true = 1 from rfl,map_zero,map_one,zero_mul,
      one_mul,zero_add,add_zero]
  refine ⟨(h.vanish hn).1,?_,h1,h4,trivial,?_,?_,?_⟩
  · linear_combination x*h1 + φ (value i)*h2
  · linear_combination h2
  · linear_combination h3
  · linear_combination y^2*h3 + φ (value j)*y*hm

def F (s : ℕ) : HF := 1 :: 2 :: 3 :: 2 :: 1 :: 1 :: block 1 s

theorem finite (s : ℕ) (hs : s+5 ≠ 6) : FinitelyManyClasses (F s) := by
  apply cover (fun i : Fin 9 → Bool ↦ Middle.Model (code (s+5) i))
  intro A ha
  have hr : layerRank A 4 = 1 := by rw [ha.2.2.2];rfl
  have h3 : layerRank A 3 = 2 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  have hd : lastDegree (F s) = s+5 := by simp [F,block,lastDegree]
  rw [hd] at hn he
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hx⟩ := Quartic.fourth h hn he (by omega)
  have hp := Scalar.principal (d := 3) h.left hn hr hx
  obtain ⟨y,hg,hm⟩ := Scalar.shear (d := 3) h hp
  have ht : finrank ℂ (powerSpace A (s+5)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+5) ([1,2,3,2] ++ List.replicate (s+2) 1)).sum = 1
    rw [show s+5 = ([1,2,3,2] : HF).length+(s+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  have h0 : Frame A (s+5) x y := ⟨hg,hn,by omega,h3,hr,ht,hp,hm,hx,he⟩
  obtain ⟨i,x,y,w,hg,hv⟩ := coded (normal h0 hs) hn (by omega)
  refine ⟨i,realize hv (dimension _ _ _ _ _ _ _ _ _ _ (by omega)) ?_ ?_⟩
  · rw [ha.finrank_sum]
    simp [F,block,List.sum_replicate]
    omega
  · intro f hf
    exact hg.onto hn f (hf 0) (hf 1)

end HilbertModality.Binary.Seven

namespace HilbertModality

theorem f7_finite {H : HF} (h : f7 H = true) : FinitelyManyClasses H := by
  unfold f7 at h
  generalize (H.drop 4).length = s at h
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hs,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ s)
  exact Binary.Seven.finite t (by omega)

theorem f7_modality {H : HF} (h : f7 H = true) : ModalityExactly H 0 := by
  have ht : FiniteTemplate H := by simp [FiniteTemplate,finiteTests,h]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f7_finite h)

end HilbertModality
