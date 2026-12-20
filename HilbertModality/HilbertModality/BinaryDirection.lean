import HilbertModality.BinaryPowersChoice
import HilbertModality.BinaryQuarticTop

/-! A general binary direction generates successive powers after the first defect. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y z : A.carrier} {n k e s : ℕ} {a b : ℂ}
local notation (name := phiUDReady) "φ" => algebraMap ℂ A.carrier

def Ready (A : LocalModel) (x : A.carrier) (n : ℕ) :=
  maximal A^(n+1) = Ideal.span {x} * maximal A^n

theorem Ready.step (h : Ready A x n) (k : ℕ) :
    maximal A^(k+n) = Ideal.span {x^k} * maximal A^n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,pow_succ,ih,mul_assoc,← pow_succ,
      show maximal A^(n+1) = _ from h,← mul_assoc,Ideal.span_singleton_mul_span_singleton,
      ← pow_succ]

theorem Ready.later (h : Ready A x n) (hk : n ≤ k) : Ready A x k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold Ready
  rw [show k+n+1 = k+1+n by omega,h.step,h.step,
    ← mul_assoc,Ideal.span_singleton_mul_span_singleton,← pow_succ']

theorem Ready.factor (h : Ready A x n) (hz : z ∈ maximal A^(k+n)) :
    ∃ v ∈ maximal A^n, x^k*v = z := by
  rw [h.step] at hz
  exact Ideal.mem_span_singleton_mul.mp hz

theorem Ready.of_last (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    (hy : y^(n+1) ∈ Ideal.span {x} * maximal A^n ⊔ maximal A^(n+2)) : Ready A x n := by
  refine le_antisymm (Scalar.lift_le hn _ _ ?_) ?_
  · apply powers h
    intro i j hij
    cases i with
    | zero => simpa using (show y^j ∈ _ from by rw [show j = n+1 by omega];exact hy)
    | succ i =>
      apply Submodule.mem_sup_left
      have hi : i+j = n := by omega
      exact Ideal.mem_span_singleton_mul.mpr ⟨x^i*y^j,hi ▸ mixed h i j,
        by rw [pow_succ',mul_assoc]⟩
  rw [pow_succ']
  exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h.left)) le_rfl

theorem reduce (h : Gen A x y) (t : ℂ) {i j : ℕ} (hi : i+j = n+1) :
    x^i*y^j - φ ((-t)^i)*y^(n+1) ∈ Ideal.span {x+φ t*y} * maximal A^n := by
  induction i generalizing j with
  | zero => simp [show j = n+1 by omega]
  | succ i ih =>
    have he : i+j = n := by omega
    have hu : (x+φ t*y)*(x^i*y^j) ∈ Ideal.span {x+φ t*y} * maximal A^n :=
      Ideal.mem_span_singleton_mul.mpr ⟨_,he ▸ mixed h i j,rfl⟩
    convert Submodule.sub_mem _ hu (Ideal.mul_mem_left _ (φ t) (ih (j := j+1) (by omega)))
      using 1
    rw [pow_succ x,pow_succ y j,pow_succ (-t),map_mul,map_neg]
    ring

theorem relation (h : Gen A x y) (hr : layerRank A (n+1) ≤ n+1) :
    ∃ t : Fin (n+2) → ℂ, (∃ i, t i ≠ 0) ∧
      ∑ i, φ (t i)*(x^i.val*y^(n+1-i.val)) ∈ maximal A^(n+2) := by
  let U := powerSpace A (n+1)
  let K := (powerSpace A (n+2)).comap U.subtype
  let v : Fin (n+2) → U := fun i ↦ ⟨x^i.val*y^(n+1-i.val),
    by simpa only [Nat.add_sub_of_le (show i.val ≤ n+1 from Nat.le_of_lt_succ i.isLt)]
      using mixed h i.val (n+1-i.val)⟩
  have hi : ¬ LinearIndependent ℂ (fun i ↦ K.mkQ (v i)) := by
    intro hi
    have he := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at he
    exact Nat.not_succ_le_self _ (le_trans he hr)
  obtain ⟨t,ht,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hi
  have hh : ∑ i, t i • v i ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ _ = _
    rw [map_sum]
    simp only [map_smul]
    exact ht
  refine ⟨t,⟨i,hi⟩,?_⟩
  change (∑ i, t i • v i).val ∈ maximal A^(n+2) at hh
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Algebra.smul_def,v] using hh

open Polynomial in
theorem select (h : Gen A x y) (he : maximal A^e ≠ ⊥) (hn : maximal A^(e+1) = ⊥)
    (hr : layerRank A (n+1) ≤ n+1) :
    ∃ x y, Gen A x y ∧ Ready A x n ∧ x^e ≠ 0 := by
  obtain ⟨t,⟨j,hj⟩,hf⟩ := relation h hr
  let P : Polynomial ℂ := ∑ i, C (t i * (-1)^i.val) * Polynomial.X^i.val
  have hp : P ≠ 0 := by
    intro he
    have hh := congrArg (fun f : Polynomial ℂ ↦ f.coeff j.val) he
    simp only [P,Polynomial.finset_sum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] at hh
    simp [hj] at hh
  obtain ⟨u,hu,hx⟩ := choosePower h.swap he P hp
  refine ⟨_,_,genAdd h _,Ready.of_last (genAdd h _) hn ?_,hx⟩
  let J := Ideal.span {x+φ u*y}*maximal A^n
  have hw : ∑ i, φ (t i)*(x^i.val*y^(n+1-i.val)-φ ((-u)^i.val)*y^(n+1)) ∈ J := by
    exact J.sum_mem fun i _ ↦ J.mul_mem_left _ (reduce h u (by omega))
  have hv : φ (P.eval u)*y^(n+1) ∈ J ⊔ maximal A^(n+2) := by
    convert Submodule.sub_mem _ (Submodule.mem_sup_right hf) (Submodule.mem_sup_left hw) using 1
    simp only [P,Polynomial.eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,map_sum,
      Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -u = -1*u by ring,mul_pow]
    simp only [map_mul]
    ring
  have ht := Ideal.mul_mem_left _ (φ ((P.eval u)⁻¹)) hv
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul] at ht

theorem words (h : Gen A x y) (P : A.carrier → Prop)
    (add : ∀ a b, P a → P b → P (a+b)) (k : ℕ) (r : A.carrier)
    (hm : ∀ i j : ℕ, i+j = k → ∀ a, P (a*(x^i*y^j)*r)) :
    ∀ u ∈ maximal A^k, P (u*r) := by
  induction k generalizing r with
  | zero => exact fun u _ ↦ by simpa using hm 0 0 rfl u
  | succ k ih =>
    intro u hu
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on (C := fun v ↦ P (v*r)) hu ?_
      (fun _ _ ha hb ↦ by dsimp only;rw [add_mul];exact add _ _ ha hb)
    intro a ha b hb
    obtain ⟨p,q,rfl⟩ := h.write b hb
    rw [show a*(p*x+q*y)*r = a*(x*p*r)+a*(y*q*r) by ring]
    refine add _ _ (ih (x*p*r) ?_ _ ha) (ih (y*q*r) ?_ _ ha)
    · intro i j hij t
      convert hm (i+1) j (by omega) (t*p) using 1
      rw [pow_succ];ring
    intro i j hij t
    convert hm i (j+1) (by omega) (t*q) using 1
    rw [pow_succ];ring

theorem Ready.expand (hr : Ready A x n) (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    (P : A.carrier → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (base : ∀ i j : ℕ, i+j = n → ∀ a ∈ series A x, P (a*x^i*y^j)) :
    ∀ u ∈ maximal A^n, P u := by
  have hp : P 0 := by simpa using base n 0 rfl 0 (zero_mem _)
  have hx := (h.vanish hn).1
  have aux (l k : ℕ) (hl : e+1 ≤ l+k) : ∀ u ∈ maximal A^n, P (u*x^k) := by
    induction l generalizing k with
    | zero =>
      rw [zero_add] at hl
      intro u _
      rwa [pow_eq_zero_of_le hl hx,mul_zero]
    | succ l ih =>
      apply words h _ add
      intro i j hij a
      obtain ⟨b,hb⟩ := A.sub_scalar_mem a
      have hw : (a-φ b)*(x^i*y^j) ∈ maximal A^(n+1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul hb (hij ▸ mixed h i j)
      rw [show maximal A^(n+1) = _ from hr] at hw
      obtain ⟨w,hw,he⟩ := Ideal.mem_span_singleton_mul.mp hw
      have hu := base i j hij (φ b*x^k)
        (mul_mem ((series A x).algebraMap_mem b) (pow_mem (series_x _ _) k))
      convert add _ _ hu (ih (k+1) (by omega) _ hw) using 1
      rw [pow_succ]
      linear_combination -x^k*he
  simpa using aux (e+1) 0 le_rfl

theorem Ready.two (hr : Ready A x 1) (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    {u : A.carrier} (hu : u ∈ maximal A^1) :
    ∃ a ∈ series A x, ∃ b ∈ series A x,
      u = a*x+b*y := by
  revert u
  apply hr.expand h hn
  · rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨A,hA,B,hB,rfl⟩
    refine ⟨_,add_mem ha hA,_,add_mem hb hB,?_⟩
    ring
  intro i j hij t ht
  have hj : j ≤ 1 := by omega
  interval_cases j
  · rw [show i = 1 by omega]
    exact ⟨t,ht,0,zero_mem _,by ring⟩
  · rw [show i = 0 by omega]
    exact ⟨0,zero_mem _,t,ht,by ring⟩

theorem Ready.three (hr : Ready A x 2) (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    {u : A.carrier} (hu : u ∈ maximal A^2) :
    ∃ a ∈ series A x, ∃ b ∈ series A x, ∃ c ∈ series A x,
      u = a*x^2+b*x*y+c*y^2 := by
  revert u
  apply hr.expand h hn
  · rintro _ _ ⟨a,ha,b,hb,c,hc,rfl⟩ ⟨A,hA,B,hB,C,hC,rfl⟩
    refine ⟨_,add_mem ha hA,_,add_mem hb hB,_,add_mem hc hC,?_⟩
    ring
  intro i j hij t ht
  have hj : j ≤ 2 := by omega
  interval_cases j
  · rw [show i = 2 by omega]
    exact ⟨t,ht,0,zero_mem _,0,zero_mem _,by ring⟩
  · rw [show i = 1 by omega]
    exact ⟨0,zero_mem _,t,ht,0,zero_mem _,by ring⟩
  · rw [show i = 0 by omega]
    exact ⟨0,zero_mem _,0,zero_mem _,t,ht,by ring⟩

theorem Ready.four (hr : Ready A x 3) (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    {u : A.carrier} (hu : u ∈ maximal A^3) :
    ∃ a ∈ series A x, ∃ b ∈ series A x, ∃ c ∈ series A x, ∃ f ∈ series A x,
      u = a*x^3+b*x^2*y+c*x*y^2+f*y^3 := by
  revert u
  apply hr.expand h hn
  · rintro _ _ ⟨a,ha,b,hb,c,hc,f,hf,rfl⟩ ⟨A,hA,B,hB,C,hC,F,hF,rfl⟩
    refine ⟨_,add_mem ha hA,_,add_mem hb hB,_,add_mem hc hC,_,add_mem hf hF,?_⟩
    ring
  intro i j hij t ht
  have hj : j ≤ 3 := by omega
  interval_cases j
  · rw [show i = 3 by omega]
    exact ⟨t,ht,0,zero_mem _,0,zero_mem _,0,zero_mem _,by ring⟩
  · rw [show i = 2 by omega]
    exact ⟨0,zero_mem _,t,ht,0,zero_mem _,0,zero_mem _,by ring⟩
  · rw [show i = 1 by omega]
    exact ⟨0,zero_mem _,0,zero_mem _,t,ht,0,zero_mem _,by ring⟩
  · rw [show i = 0 by omega]
    exact ⟨0,zero_mem _,0,zero_mem _,0,zero_mem _,t,ht,by ring⟩
end HilbertModality.Binary.Lifting
