import HilbertModality.HigherModalityBounds

/-! A maximal-power direction and the kernel on the square ideal. -/
noncomputable section
namespace HilbertModality.Narrow
open Module Ternary
variable {A : LocalModel} {x y z : A.carrier} {e k : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

open Polynomial in
theorem select {p : Polynomial ℂ} (hp : p.eval 0 ≠ 0)
    (he : x^e*y ≠ 0) : ∃ a : ℂ, p.eval a ≠ 0 ∧ (x+φ a*y)^(e+1) ≠ 0 := by
  let B := Free.chooseBasis ℂ A.carrier
  obtain ⟨i,hi⟩ : ∃ i, B.coord i (x^e*y) ≠ 0 := by
    by_contra! h
    apply he
    apply B.ext_elem
    intro i
    simpa using h i
  let f := B.coord i
  let g (j : ℕ) := ((e+1).choose j : ℂ) * f (x^(e+1-j)*y^j)
  let q : Polynomial ℂ := ∑ j ∈ Finset.range (e+2), monomial j (g j)
  have hq : q ≠ 0 := by
    intro h
    have h1 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 1) h
    simp [q,finset_sum_coeff,coeff_monomial,g,show 1 < e+2 by omega] at h1
    exact hi (h1.resolve_left (by exact_mod_cast Nat.succ_ne_zero e))
  have hz : p*q ≠ 0 := mul_ne_zero (fun h ↦ hp (by rw [h,eval_zero])) hq
  by_contra! h
  apply hz
  apply Polynomial.funext
  intro a
  rw [eval_mul,eval_zero]
  by_cases ha : p.eval a = 0
  · rw [ha,zero_mul]
  have ht := congrArg f (h a ha)
  rw [map_zero,add_comm,add_pow,map_sum] at ht
  suffices q.eval a = _ from mul_eq_zero.mpr (.inr (this.trans ht))
  change (evalRingHom a) (∑ j ∈ Finset.range (e+2), monomial j (g j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coe_evalRingHom,eval_monomial,mul_pow,← map_pow]
  rw [show φ (a^j)*y^j*x^(e+1-j)*↑((e+1).choose j) =
      (a^j*((e+1).choose j : ℂ)) • (x^(e+1-j)*y^j) by
    rw [Algebra.smul_def,map_mul,map_natCast];ring,map_smul]
  simp only [g,smul_eq_mul]
  ring

theorem pairWrite (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    {v} (hv : v ∈ maximal A^2) : ∃ b c : A.carrier, v = b*(x*x)+c*(x*y) := by
  rw [show maximal A^2 = _ from d] at hv
  obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  obtain ⟨a,b,c,rfl⟩ := h.write _ hw
  exact ⟨a,b,by linear_combination c*hz⟩

theorem shear (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    {a b c : A.carrier} (hy : y^2 = b*(x*x)+c*(x*y)) (hu : IsUnit (1+a*c-a^2*b)) :
    ∃ z', Gen A (x+a*y) y z' ∧ Binary.Direction A (x+a*y) ∧ (x+a*y)*z' = 0 := by
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  let X := x+a*y
  let P := q*y - q*a*b*x
  have hp : X*P = x*y := by
    unfold X P
    linear_combination q*a*hy + x*y*hq
  have write {v} (hv : v ∈ maximal A^2) : ∃ i j : A.carrier, v = X*(i*x+j*y) := by
    obtain ⟨r,s,hr⟩ := pairWrite h d hz hv
    refine ⟨r-(s-r*a)*q*a*b,(s-r*a)*q,?_⟩
    unfold P X at hp
    unfold X
    linear_combination hr - (s-r*a)*hp
  have hx : X ∈ maximal A := (h.add a).left
  obtain ⟨i,j,hij⟩ := write (show X*z ∈ maximal A^2 by
    rw [pow_two];exact Ideal.mul_mem_mul hx h.right)
  have hg := ((h.add a).flip.swap.add (-i)).flip.add (i*a-j)
  refine ⟨_,hg.flip.swap.flip,?_,?_⟩
  · apply le_antisymm
    · intro v hv
      obtain ⟨r,s,hr⟩ := write hv
      exact Ideal.mem_span_singleton_mul.mpr ⟨_,(maximal A).add_mem
        (Ideal.mul_mem_left _ _ h.left) (Ideal.mul_mem_left _ _ h.mid),hr.symm⟩
    rw [pow_two]
    exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)) le_rfl
  · change X*(z+-i*X+(i*a-j)*y) = 0
    unfold X at *
    linear_combination hij

open Polynomial in
theorem point (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (ht : maximal A^(e+2) ≠ ⊥) :
    ∃ x y z, Gen A x y z ∧ Binary.Direction A x ∧ x*z = 0 ∧ x^(e+2) ≠ 0 := by
  by_cases hx : x^(e+2) = 0
  · have h1 : x^(e+1)*y ≠ 0 := by
      intro he
      apply ht
      apply eq_bot_iff.mpr
      rw [d.powers (e+1)]
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
      obtain ⟨a,b,c,rfl⟩ := h.write _ hw
      change _ = (0 : A.carrier)
      simp only [pow_succ] at he hx ⊢
      linear_combination a*hx+b*he+c*x^e*hz
    obtain ⟨b,c,hy⟩ := pairWrite h d hz (Ideal.pow_mem_pow h.mid 2)
    obtain ⟨u,hu⟩ := A.sub_scalar_mem b
    obtain ⟨v,hv⟩ := A.sub_scalar_mem c
    let p : Polynomial ℂ := 1 + Polynomial.X*C v-Polynomial.X^2*C u
    obtain ⟨a,ha,hx'⟩ := select (p := p) (by simp [p]) h1
    have hw := Binary.unit_of_close ((isUnit_iff_ne_zero.mpr ha).map φ)
      (y := 1+φ a*c-(φ a)^2*b) (by
        simp only [p,eval_sub,eval_add,eval_one,eval_mul,eval_pow,eval_X,eval_C,map_sub,
          map_add,map_one,map_mul,map_pow]
        convert (maximal A).sub_mem (Ideal.mul_mem_left _ ((φ a)^2) hu)
          (Ideal.mul_mem_left _ (φ a) hv) using 1
        ring)
    obtain ⟨z',hg,hd,hs⟩ := shear h d hz hy hw
    exact ⟨_,_,_,hg,hd,hs,hx'⟩
  exact ⟨_,_,_,h,d,hz,hx⟩

theorem adapted (h : Gen A x y z)
    (hn : maximal A^(e+1) = ⊥) (he : x^e ≠ 0) (hk : k+1 ≤ e)
    (hr : layerRank A (k+1) = 1) :
    ∃ y, Gen A x y z ∧ x^k*y = 0 := by
  have hh : maximal A^(k+1) = Ideal.span {x^(k+1)} := by
    apply Binary.Scalar.principal h.left hn hr
    intro hp
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
    apply he
    have hb := Ideal.mul_mem_mul hp (Ideal.pow_mem_pow h.left j)
    rw [← pow_add,← pow_add,show k+2+j=e+1 by omega,hn,← hj] at hb
    exact hb
  have hp : x^k*y ∈ maximal A^(k+1) := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) h.mid
  rw [hh] at hp
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hp
  refine ⟨_,(h.swap.add (-u)).swap,?_⟩
  rw [pow_succ] at hu
  linear_combination hu

theorem notLine (hr : layerRank A k = 2) {u : A.carrier} (hu : u ∈ maximal A^k) :
    ¬ maximal A^k ≤ Ideal.span {u} ⊔ maximal A^(k+1) := by
  intro hl
  let U := powerSpace A k
  let K := (powerSpace A (k+1)).comap U.subtype
  let p : U := ⟨u,hu⟩
  have he : finrank ℂ (U ⧸ K) ≤ 1 := by
    apply finrank_le_one_iff.mpr
    refine ⟨K.mkQ p,?_⟩
    intro w
    obtain ⟨v,rfl⟩ := K.mkQ_surjective w
    obtain ⟨a,ha,b,hb,hh⟩ := Submodule.mem_sup.mp (hl v.property)
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨c,hc⟩ := A.sub_scalar_mem t
    refine ⟨c,?_⟩
    rw [← map_smul,eq_comm]
    apply (Submodule.Quotient.eq K).mpr
    change v.val - c • u ∈ maximal A^(k+1)
    rw [Algebra.smul_def,← hh,show u*t+b-φ c*u = u*(t-φ c)+b by ring]
    rw [pow_succ]
    exact Submodule.add_mem _ (Ideal.mul_mem_mul hu hc) hb
  rw [show finrank ℂ (U ⧸ K) = 2 from hr] at he
  omega

theorem mixed_free (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (hr : layerRank A (k+2) = 2) : x^(k+1)*y ∉ maximal A^(k+3) := by
  intro hm
  apply notLine hr (Ideal.pow_mem_pow h.left _)
  intro v hv
  rw [d.powers (k+1)] at hv
  obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  obtain ⟨a,b,c,rfl⟩ := h.write _ hw
  apply Submodule.mem_sup.mpr
  refine ⟨x^(k+2)*a,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,
    b*(x^(k+1)*y),Ideal.mul_mem_left _ _ hm,?_⟩
  simp only [pow_succ]
  linear_combination -c*x^k*hz

theorem planeWrite {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p q r : V) (h : finrank ℂ V = 2) (hp : p ≠ 0) (hi : ∀ a : ℂ, a • p ≠ q) :
    ∃ a b : ℂ, a • q + b • p = r := by
  have hi : LinearIndependent ℂ ![q,p] := linearIndependent_fin2.mpr ⟨hp,hi⟩
  have hv := hi.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin];exact h.symm)
  have he : Set.range ![q,p] = {q,p} := by
    ext u
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [he] at hv
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (hv.ge (Submodule.mem_top (x := r)))
  exact ⟨a,b,hab⟩

set_option maxHeartbeats 450000 in
theorem endpoints (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (hn : maximal A^(e+1) = ⊥) (he : x^e ≠ 0) (hk : k+3 ≤ e)
    (hr : layerRank A 2 = 2) (ht : layerRank A (k+2) = 2) (hy : x^(k+2)*y = 0)
    {v} (hm : v ∈ maximal A^2) (hh : x*v = 0) :
    ∃ a b : ℂ, v = φ a*(x^(k+1)*y)+φ b*x^e := by
  have hx := h.left
  let U := powerSpace A 2
  let W := powerSpace A 3
  have mul (p : U) : x*p.val ∈ W := by
    change x*p.val ∈ maximal A^3
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul hx p.property
  let f : U →ₗ[ℂ] W := ((LinearMap.mulLeft ℂ x).comp U.subtype).codRestrict W mul
  have hf : Function.Surjective f := by
    rintro ⟨z,hz⟩
    change z ∈ maximal A^3 at hz
    rw [d.step 1] at hz
    obtain ⟨p,hp,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    exact ⟨⟨p,hp⟩,rfl⟩
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at hdim
  have hk2 : finrank ℂ (LinearMap.ker f) = 2 := by
    have hd := layerRank_add A 2
    rw [hr] at hd
    change 2 + finrank ℂ W = finrank ℂ U at hd
    omega
  have hp := Ideal.pow_mem_pow hx e
  have hq : x^(k+1)*y ∈ maximal A^(k+2) :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (k+1)) h.mid
  let p : LinearMap.ker f :=
    ⟨⟨x^e,Ideal.pow_le_pow_right (by omega : 2 ≤ e) hp⟩,
      LinearMap.mem_ker.mpr (Subtype.ext (by
        change x*x^e = 0
        rw [mul_comm];exact Ten.top_zero hn hp hx))⟩
  let q : LinearMap.ker f :=
    ⟨⟨x^(k+1)*y,Ideal.pow_le_pow_right (by omega : 2 ≤ k+2) hq⟩,
      LinearMap.mem_ker.mpr (Subtype.ext (by
        change x*(x^(k+1)*y) = 0
        rw [← mul_assoc,← pow_succ',hy]))⟩
  let r : LinearMap.ker f := ⟨⟨v,hm⟩,LinearMap.mem_ker.mpr (Subtype.ext hh)⟩
  have hp0 : p ≠ 0 := fun h0 ↦ he (congrArg (fun u : LinearMap.ker f ↦ u.val.val) h0)
  have hi : ∀ a : ℂ, a • p ≠ q := by
    intro a ha
    have ha' : a • x^e = x^(k+1)*y :=
      congrArg (fun u : LinearMap.ker f ↦ u.val.val) ha
    apply mixed_free h d hz ht
    rw [← ha',Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hk hp)
  obtain ⟨a,b,hab⟩ := planeWrite p q r hk2 hp0 hi
  have eq : a • (x^(k+1)*y) + b • x^e = v :=
    congrArg (fun u : LinearMap.ker f ↦ u.val.val) hab
  exact ⟨a,b,by simpa only [Algebra.smul_def] using eq.symm⟩
end HilbertModality.Narrow
