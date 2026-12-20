import HilbertModality.TenFinite
import HilbertModality.PlateauTables

/-! Uniform normal forms allowing the coefficient of x^(e−1)y in z² to vary. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ} {c d l m : ℂ}

theorem Raw.line (h : Raw A n c d l m) :
    ∃ p c d l m, 3 ≤ p ∧ p ≤ n+4 ∧ Bit c ∧ Bit d ∧ Bit m ∧ Square A n p c d l m := by
  rcases h.reduce with ⟨c,m,h⟩|⟨d,l,h⟩
  · obtain ⟨p,a,hp,hu,hf⟩ := h.complete
    rw [mul_zero,zero_div] at hf
    obtain ⟨s,t,C,M,hs,ht,hC,hM,h1,h2⟩ := weights c m
      (show 1*(2*(n+3)) ≠ 2*(n+2)*2 by omega)
    simp only [pow_one] at h1
    exact ⟨p,C,0,0,M,hp,hu,hC,.inl rfl,hM,
      hf.scale hu hs ht h1 (by simp) (by simp) h2⟩
  obtain ⟨p,a,hp,hu,hf⟩ := h.complete
  obtain ⟨t,D,ht,hD,h1⟩ := one_weight (a*d) (show 1 ≠ 0 by decide)
  rw [pow_one,pow_zero,one_mul] at h1
  exact ⟨p,0,D,t^2*(l/a),0,hp,hu,.inl rfl,hD,.inl rfl,
    hf.scale hu one_ne_zero ht (by simp) (by simpa using h1) (by simp) (by simp)⟩

theorem forms (ha : HasHilbert A (F n)) :
    (∃ b c l m, Bit b ∧ Bit c ∧ Bit l ∧ Bit m ∧ Split A n b c l m) ∨
    (∃ p c d l m, 3 ≤ p ∧ p ≤ n+4 ∧ Bit c ∧ Bit d ∧ Bit m ∧ Square A n p c d l m) := by
  have hr : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^(n+3+1) = ⊥ := by
    rw [show n+3 = lastDegree (F n) by simp [F,block,lastDegree]]
    exact ha.2.2.1
  have ht : finrank ℂ (powerSpace A (n+3)) = 2 := by
    rw [ha.power_rank]
    change (List.drop (n+3) ([1,3] ++ List.replicate (n+2) 2)).sum = 2
    rw [show n+3 = ([1,3] : HF).length+(n+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,h,dir,hx⟩ := direction h hn hr
  obtain ⟨y,h,hy⟩ := square_cases hn h hx dir
  have hm : y*z ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir h.left
      (by rw [pow_two];exact Ideal.mul_mem_mul h.mid h.right) (by linear_combination y*hx)
  have hw : z^2 ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir h.left (Ideal.pow_mem_pow h.right _)
      (by linear_combination z*hx)
  rcases hy with hy|hy
  · obtain ⟨b,c,l,m,hs⟩ := start_split hn h dir hx hy hm hw
    exact .inl (hs.normal hn)
  obtain ⟨d,c,hc⟩ := top_write hn h dir hx hm
  obtain ⟨m,l,hl⟩ := top_write hn h dir hx hw
  have hs : Raw A n c d l m := ⟨x,y,z,⟨h,hn,hx,hy,hm,hw⟩,hc,hl⟩
  exact .inr hs.line

end HilbertModality.Ternary.Ten

/-! A finite collection of affine lines covers the plateaux of twos. -/
namespace HilbertModality.Ternary.Ten
open Module Middle

abbrev Label (n : ℕ) := (Bool × Bool × Bool × Bool) ⊕ (Fin (n+5) × Bool × Bool × Bool)

variable {n d : ℕ} (I : Index n ≃ Fin d)

def base : Label n → Index n → Index n → Vec d
  | .inl (b,c,l,m) => forkBase I (value b) (value c) (value l) (value m)
  | .inr (p,c,b,m) => squareBase I p.val (value c) (value b) (value m)

def slope : Label n → Index n → Index n → Vec d
  | .inl _ => fun _ _ ↦ 0
  | .inr _ => squareSlope I

variable {A : LocalModel} {x y z : A.carrier}

theorem realizeLine (h : Gen A x y z) (hn : maximal A^(n+4) = ⊥)
    (v : ℕ → A.carrier) (hy : v 0 = y) (hv : ∀ i, v i ∈ maximal A) (k : Label n) (l : ℂ)
    (hp : ∀ i j, readWords (A := A) I x z v (base I k i j + l • slope I k i j) =
      words (A := A) x z v i * words (A := A) x z v j) :
    ∃ f : Vec d →ₗ[ℂ] A.carrier, LinearMap.range f = powerSpace A 1 ∧
      ∀ i j, f (base I k (I.symm i) (I.symm j) + l • slope I k (I.symm i) (I.symm j)) =
        f (basisVector i)*f (basisVector j) := by
  refine ⟨_,read_range I x z v h hn hy hv (fun i j ↦ ⟨_,hp i j⟩),?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := I.surjective i
  obtain ⟨j,rfl⟩ := I.surjective j
  rw [I.symm_apply_apply,I.symm_apply_apply,read_basis,read_basis,hp]

theorem upper (n : ℕ) : ModalityAtMost (F n) 1 := by
  have hd : Fintype.card (Index n) = Fintype.card (Fin (radicalDim (F n))) := by
    simp [Index,Resonance.Words,F,radicalDim,block,List.sum_replicate]
    omega
  let I := Fintype.equivOfCardEq hd
  apply modalityAtMost_of_affine_tables
    (fun k i j ↦ base I k (I.symm i) (I.symm j))
    (fun k i j ↦ slope I k (I.symm i) (I.symm j))
  intro A ha
  have hn : maximal A^(n+4) = ⊥ := by
    rw [show n+4 = lastDegree (F n)+1 by simp [F,block,lastDegree]]
    exact ha.2.2.1
  have vanish {v} (hv : v ∈ maximal A) : v^(n+4) = 0 := by
    have h0 := Ideal.pow_mem_pow hv (n+4)
    rw [hn] at h0
    exact h0
  rcases forms ha with ⟨b,c,l,m,hb,hc,hl,hm,x,y,z,h,h0,h1,h2,h3⟩ |
    ⟨p,c,b,l,m,hp,hu,hc,hb,hm,x,y,z,h,h0,h1,h2,h3⟩
  · obtain ⟨i,rfl⟩ := hb.code
    obtain ⟨j,rfl⟩ := hc.code
    obtain ⟨k,rfl⟩ := hl.code
    obtain ⟨s,rfl⟩ := hm.code
    refine ⟨.inl (i,j,k,s),0,realizeLine I h hn (fun a ↦ y^(a+1)) (by simp) ?_ _ _ ?_⟩
    · intro a
      change y^(a+1) ∈ maximal A
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ h.mid
    · intro u v
      rw [zero_smul,add_zero]
      exact forkProduct I (vanish h.left) (vanish h.mid) h0 h1 h2 h3 u v
  obtain ⟨i,rfl⟩ := hc.code
  obtain ⟨j,rfl⟩ := hb.code
  obtain ⟨s,rfl⟩ := hm.code
  let q : Fin (n+5) := ⟨p,by omega⟩
  refine ⟨.inr (q,i,j,s),l,realizeLine I h hn (fun a ↦ x^a*y) (by simp)
    (fun _ ↦ Ideal.mul_mem_left _ _ h.mid) _ _ ?_⟩
  exact squareProduct I hp (vanish h.left) (top_zero hn (Ideal.pow_mem_pow h.left _) h.mid)
    h0 h1 h2 h3

end HilbertModality.Ternary.Ten
