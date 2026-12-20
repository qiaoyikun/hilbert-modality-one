import HilbertModality.BinaryPair

/-! In the nilpotent radical a multiplicatively closed linear space
containing a generating pair is already the whole radical. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel} {x z : A.carrier} {e d : ℕ}

theorem Gen.span (h : Gen A x z) (hn : maximal A ^ (e+1) = ⊥)
    (S : Submodule ℂ A.carrier) (hx : x ∈ S) (hz : z ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) : powerSpace A 1 ≤ S := by
  have approx (n : ℕ) (a : A.carrier) (ha : a ∈ maximal A) :
      ∃ b ∈ S, a-b ∈ maximal A ^ (n+1) := by
    induction n generalizing a with
    | zero => exact ⟨0,S.zero_mem,by simpa using ha⟩
    | succ n ih =>
      obtain ⟨p,q,rfl⟩ := h.write a ha
      obtain ⟨c,hc⟩ := A.sub_scalar_mem p
      obtain ⟨l,hl⟩ := A.sub_scalar_mem q
      obtain ⟨u,hu,hu'⟩ := ih _ hc
      obtain ⟨v,hv,hv'⟩ := ih _ hl
      refine ⟨c • x + u*x + (l • z + v*z),
        S.add_mem (S.add_mem (S.smul_mem _ hx) (hm _ hu _ hx))
          (S.add_mem (S.smul_mem _ hz) (hm _ hv _ hz)),?_⟩
      rw [pow_succ _ (n+1),Algebra.smul_def,Algebra.smul_def]
      convert Submodule.add_mem _ (Ideal.mul_mem_mul hu' h.left) (Ideal.mul_mem_mul hv' h.right)
        using 1
      ring
  intro a ha
  rw [powerSpace,pow_one] at ha
  obtain ⟨b,hb,hb'⟩ := approx e a ha
  rw [hn,Ideal.mem_bot,sub_eq_zero] at hb'
  exact hb'.symm ▸ hb

theorem Gen.range (h : Gen A x z) (hn : maximal A ^ (e+1) = ⊥)
    (f : Vec d →ₗ[ℂ] A.carrier) (hx : x ∈ LinearMap.range f) (hz : z ∈ LinearMap.range f)
    (hb : ∀ i, f (basisVector i) ∈ maximal A)
    (hp : ∀ i j, f (basisVector i)*f (basisVector j) ∈ LinearMap.range f) :
    LinearMap.range f = powerSpace A 1 := by
  let B := Pi.basisFun ℂ (Fin d)
  have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
  have hv (i : Fin d) : B i = basisVector i := Pi.basisFun_apply ℂ (Fin d) i
  apply le_antisymm
  · rw [he, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [powerSpace, pow_one, Function.comp_apply, hv]
    exact hb i
  · apply h.span hn _ hx hz
    apply Submodule.mul_le.mp
    conv_lhs => rw [he, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    simpa only [Function.comp_apply, hv] using hp i j

end HilbertModality.Binary
