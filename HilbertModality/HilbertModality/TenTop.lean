import HilbertModality.TwoSquare

/-! The terminal plane is the kernel of multiplication by x on the square ideal. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

variable {n : ℕ}

theorem top_zero (hn : maximal A^(e+1) = ⊥) {u v : A.carrier}
    (hu : u ∈ maximal A^e) (hv : v ∈ maximal A) : u*v = 0 := by
  have hh : u*v ∈ maximal A^(e+1) := by rw [pow_succ];exact Ideal.mul_mem_mul hu hv
  rw [hn] at hh
  exact hh

theorem top_kernel (hn : maximal A^(e+1) = ⊥) (he : 2 ≤ e)
    (hr : layerRank A 2 = 2) (ht : finrank ℂ (powerSpace A e) = 2)
    (h : Binary.Direction A x) (hx : x ∈ maximal A)
    {v : A.carrier} (hv : v ∈ maximal A^2) (hz : x*v = 0) : v ∈ maximal A^e := by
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
    rw [h.step 1] at hz
    obtain ⟨p,hp,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    exact ⟨⟨p,hp⟩,rfl⟩
  have hk := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at hk
  have hh : powerSpace A e ≤ U := fun _ h ↦ Ideal.pow_le_pow_right he h
  have hK : (powerSpace A e).comap U.subtype = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro p hp
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change x*p.val = 0
      rw [mul_comm]
      exact top_zero hn hp hx
    rw [(Submodule.comapSubtypeEquivOfLe hh).finrank_eq,ht]
    have hd := layerRank_add A 2
    rw [hr] at hd
    change 2 + finrank ℂ W = finrank ℂ U at hd
    omega
  have hm : (⟨v,hv⟩ : U) ∈ LinearMap.ker f :=
    LinearMap.mem_ker.mpr (Subtype.ext hz)
  rw [← hK] at hm
  exact hm

theorem top_write (hn : maximal A^(n+3+1) = ⊥) (h : Gen A x y z)
    (dir : Binary.Direction A x) (hz : x*z = 0)
    {v : A.carrier} (hv : v ∈ maximal A^(n+3)) :
    ∃ a b : ℂ, v = φ a*x^(n+3)+φ b*x^(n+2)*y := by
  rw [dir.powers (n+2)] at hv
  obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  obtain ⟨a,b,c,rfl⟩ := h.write _ hu
  obtain ⟨s,hs⟩ := A.sub_scalar_mem a
  obtain ⟨t,ht⟩ := A.sub_scalar_mem b
  have he := top_zero hn (Ideal.pow_mem_pow h.left _) hs
  have hp := top_zero hn (show x^(n+2)*y ∈ maximal A^(n+3) from
    Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left (n+2)) h.mid) ht
  refine ⟨s,t,?_⟩
  simp only [pow_succ] at he hp ⊢
  linear_combination he + hp + c*x^n*x*hz

theorem dir_of_cubic (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z) (hz : x*z = 0)
    (hy : y^2 ∈ maximal A^3) (hm : y*z ∈ maximal A^3) (hw : z^2 ∈ maximal A^3) :
    Binary.Direction A x := by
  let J := Ideal.span {x} * maximal A
  have hl : maximal A^2 ≤ J ⊔ maximal A^3 := by
    apply squares_le h
    intro a b c g
    obtain ⟨i,j,k,rfl⟩ := h.write _ g.left
    refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton_mul.mpr
      ⟨i^2*x+2*i*j*y,Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.left)
        (Ideal.mul_mem_left _ _ h.mid),rfl⟩,
      _,Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ (j^2) hy)
        (Ideal.mul_mem_left _ (2*j*k) hm)) (Ideal.mul_mem_left _ (k^2) hw),?_⟩
    linear_combination -2*i*k*hz
  refine le_antisymm (Binary.Scalar.lift_le hn 2 J hl) ?_
  rw [pow_two]
  exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h.left)) le_rfl

end HilbertModality.Ternary.Ten
