import HilbertModality.Triple

/-! The first principal layer and its generator. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}

/-- If x acts nontrivially from degree three to degree four, every generator
of the third layer still survives when multiplied by x. -/
private theorem survives (hr : layerRank A 3 = 1)
    (h : ∃ t ∈ maximal A^3, x*t ∉ maximal A^5)
    (hx : x ∈ maximal A) {u : A.carrier} (hu : u ∈ maximal A^3)
    (hne : u ∉ maximal A^4) : x*u ∉ maximal A^5 := by
  let U := powerSpace A 3
  let K := (powerSpace A 4).comap U.subtype
  let v : U := ⟨u,hu⟩
  have hv : K.mkQ v ≠ 0 := fun hz ↦ hne ((Submodule.Quotient.mk_eq_zero K).mp hz)
  obtain ⟨t,ht,ht'⟩ := h
  let w : U := ⟨t,ht⟩
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one
    (show finrank ℂ (U ⧸ K) = 1 from hr) hv (K.mkQ w)
  have hw : w - a • v ∈ K := by
    apply (Submodule.Quotient.eq K).mp
    change K.mkQ w = K.mkQ (a • v)
    rw [map_smul,ha]
  change t - a • u ∈ maximal A ^ 4 at hw
  intro hz
  apply ht'
  have hm : x*(t - a • u) ∈ maximal A ^ 5 := by
    rw [pow_succ' _ 4]
    exact Ideal.mul_mem_mul hx hw
  rw [mul_sub,Algebra.smul_def,mul_left_comm] at hm
  simpa using (maximal A^5).add_mem hm (Ideal.mul_mem_left _ (algebraMap ℂ A.carrier a) hz)

private theorem pure (hr : layerRank A 3 = 1) (hx : x ∈ maximal A)
    (h : ∃ t ∈ maximal A^3, x*t ∉ maximal A^5) : x^3 ∉ maximal A^4 := by
  intro h3
  have step {p : A.carrier} (hp : p ∈ maximal A^3)
      (hh : x*p ∈ maximal A^5) : p ∈ maximal A^4 :=
    Classical.byContradiction fun hne ↦ survives hr h hx hp hne hh
  have h2 (a) (ha : a ∈ maximal A) : x^2*a ∈ maximal A^4 := by
    apply step (Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) ha)
    rw [← mul_assoc,← pow_succ',pow_succ _ 4]
    exact Ideal.mul_mem_mul h3 ha
  have h1 (a) (ha : a ∈ maximal A^2) : x*a ∈ maximal A^4 := by
    apply step (by rw [pow_succ' _ 2];exact Ideal.mul_mem_mul hx ha)
    rw [pow_two] at ha
    refine Submodule.mul_induction_on (C := fun b ↦ x*(x*b) ∈ maximal A^5) ha ?_ ?_
    · intro b hb c hc
      rw [← mul_assoc,← mul_assoc,← pow_two,pow_succ _ 4]
      exact Ideal.mul_mem_mul (h2 b hb) hc
    · intro b c hb hc
      rw [mul_add,mul_add]
      exact Submodule.add_mem _ hb hc
  obtain ⟨t,ht,ht'⟩ := h
  apply ht'
  rw [pow_succ _ 2] at ht
  refine Submodule.mul_induction_on (C := fun b ↦ x*b ∈ maximal A^5) ht ?_ ?_
  · intro b hb c hc
    rw [← mul_assoc,pow_succ _ 4]
    exact Ideal.mul_mem_mul (h1 b hb) hc
  · intro b c hb hc
    rw [mul_add]
    exact Submodule.add_mem _ hb hc

theorem choose_cube (h : Gen A x y z) (hr : layerRank A 3 = 1)
    (hn : maximal A^(e+1) = ⊥) (he : maximal A^e ≠ ⊥) (hd : 4 ≤ e) :
    ∃ x y z, Gen A x y z ∧ maximal A^3 = Ideal.span {x^3} := by
  by_contra! h0
  have kill {a b c} (hg : Gen A a b c) (t) (ht : t ∈ maximal A^3) :
      a*t ∈ maximal A^5 := by
    by_contra hne
    exact h0 _ _ _ hg (Binary.Scalar.principal (d := 2) hg.left hn hr
      (pure hr hg.left ⟨t,ht,hne⟩))
  have hm : maximal A^4 ≤ maximal A^5 := by
    rw [pow_succ' _ 3]
    apply Ideal.mul_le.mpr
    intro u hu t ht
    obtain ⟨a,b,c,rfl⟩ := h.write _ hu
    rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (kill h t ht))
      (Ideal.mul_mem_left _ _ (kill h.swap t ht))) (Ideal.mul_mem_left _ _ (kill h.flip.swap t ht))
  have hb := Binary.Scalar.lift_le hn 4 ⊥ (by rw [bot_sup_eq];exact hm)
  exact he (bot_unique ((Ideal.pow_le_pow_right hd).trans hb))

end HilbertModality.Ternary
