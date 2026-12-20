import HilbertModality.LawToIdeal
import HilbertModality.Graded

/-!
# Associated graded realization

A polynomial presentation yields a homogeneous ideal by killing a form of degree
`i` precisely when its value lies in the next power of the maximal ideal.
The degree-`i` quotient and the ordinary layer are images with the same kernel.
-/

noncomputable section
namespace HilbertModality

open MvPolynomial Module

variable {n : ℕ} {A : LocalModel} {H : HF}

private theorem eval_forms {φ : Poly n →ₐ[ℂ] A.carrier}
    (he : Ideal.map φ (variableIdeal n) = maximal A) {i : ℕ} {p : Poly n}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℂ i) : φ p ∈ maximal A ^ i := by
  rw [← he, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (homogeneous_mem_variable_power hp)

/-- The ideal defining the associated graded quotient of a filtered presentation. -/
def initialIdeal (φ : Poly n →ₐ[ℂ] A.carrier)
    (he : Ideal.map φ (variableIdeal n) = maximal A) : Ideal (Poly n) where
  carrier := {p | ∀ i, φ (homogeneousComponent i p) ∈ maximal A ^ (i + 1)}
  zero_mem' := by
    intro i
    rw [map_zero, map_zero]
    exact Ideal.zero_mem _
  add_mem' := by
    intro p q hp hq i
    rw [map_add, map_add]
    exact Ideal.add_mem _ (hp i) (hq i)
  smul_mem' := by
    intro r p hp i
    rw [smul_eq_mul, ← sum_homogeneousComponent r, ← sum_homogeneousComponent p,
      Finset.sum_mul, map_sum, map_sum]
    apply Ideal.sum_mem
    intro j _
    rw [Finset.mul_sum, map_sum, map_sum]
    apply Ideal.sum_mem
    intro k _
    have hhom := (homogeneousComponent_isHomogeneous j r).mul
      (homogeneousComponent_isHomogeneous k p)
    rw [homogeneousComponent_of_mem hhom]
    by_cases h : i = j + k
    · rw [if_pos h, map_mul, h, Nat.add_assoc, pow_add]
      exact Ideal.mul_mem_mul (eval_forms he (homogeneousComponent_mem _ _)) (hp k)
    · rw [if_neg h, map_zero]
      exact Ideal.zero_mem _

theorem mem_initialIdeal_iff {φ : Poly n →ₐ[ℂ] A.carrier}
    (he : Ideal.map φ (variableIdeal n) = maximal A) {p : Poly n} {i : ℕ}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℂ i) :
    p ∈ initialIdeal φ he ↔ φ p ∈ maximal A ^ (i + 1) := by
  constructor
  · intro h
    have h' : φ (homogeneousComponent i p) ∈ maximal A ^ (i + 1) := h i
    rwa [homogeneousComponent_of_mem hp, if_pos rfl] at h'
  · intro h j
    rw [homogeneousComponent_of_mem hp]
    by_cases hji : j = i
    · rw [if_pos hji, hji]
      exact h
    · rw [if_neg hji, map_zero]
      exact Ideal.zero_mem _

private theorem layer_projection {φ : Poly n →ₐ[ℂ] A.carrier} (hs : Function.Surjective φ)
    (he : Ideal.map φ (variableIdeal n) = maximal A) (i : ℕ) :
    let E := homogeneousSubmodule (Fin n) ℂ i
    let U := powerSpace A i
    let Q := (powerSpace A (i + 1)).comap U.subtype
    ∃ g : E →ₗ[ℂ] U ⧸ Q, Function.Surjective g ∧
      ∀ p, g p = 0 ↔ φ p.val ∈ maximal A ^ (i + 1) := by
  intro E U Q
  let l : E →ₗ[ℂ] U := (φ.toLinearMap.comp E.subtype).codRestrict U
    (fun p ↦ eval_forms he p.property)
  refine ⟨Q.mkQ.comp l, ?_, fun p ↦ Submodule.Quotient.mk_eq_zero Q⟩
  intro z
  obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
  have hx : x.val ∈ Ideal.map φ (variableIdeal n ^ i) := by
    rw [Ideal.map_pow, he]
    exact x.property
  obtain ⟨p, hp, hp'⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp hx
  let q : E := ⟨_, homogeneousComponent_mem i p⟩
  refine ⟨q, ?_⟩
  rw [LinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero Q).mpr
  change x.val - φ (homogeneousComponent i p) ∈ maximal A ^ (i + 1)
  rw [← hp', ← map_sub, ← he, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (remainder_mem_variable_power hp)

theorem initialIdeal_finrank {φ : Poly n →ₐ[ℂ] A.carrier} (hs : Function.Surjective φ)
    (he : Ideal.map φ (variableIdeal n) = maximal A) (i : ℕ) :
    finrank ℂ ((homogeneousSubmodule (Fin n) ℂ i).map
      (Ideal.Quotient.mkₐ ℂ (initialIdeal φ he)).toLinearMap) = layerRank A i := by
  let E := homogeneousSubmodule (Fin n) ℂ i
  let I := initialIdeal φ he
  let f := (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp E.subtype
  obtain ⟨g, hg, hzero⟩ := layer_projection hs he i
  have hker : LinearMap.ker f = LinearMap.ker g := by
    apply Submodule.ext
    intro p
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hzero]
    change Ideal.Quotient.mk I p.val = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mem_initialIdeal_iff he p.property
  have hf : FiniteDimensional ℂ E := finiteDimensional_forms n i
  have h := f.finrank_range_add_finrank_ker
  rw [hker, ← g.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hg,
    finrank_top] at h
  have hr := Nat.add_right_cancel h
  unfold f at hr
  rw [LinearMap.range_comp, Submodule.range_subtype] at hr
  exact hr

theorem Realizable.graded (h : Realizable H) : HasGradedQuotient H := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨f, hs, _, hf⟩ := ha.exists_trunc_projection
  let φ := f.comp (Ideal.Quotient.mkₐ ℂ (cutoff H))
  have hs' : Function.Surjective φ := hs.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have he : Ideal.map φ (variableIdeal (embDim H)) = maximal A := by
    change Ideal.map (f.toRingHom.comp (Ideal.Quotient.mk (cutoff H))) _ = _
    rw [← Ideal.map_map]
    exact hf
  refine ⟨initialIdeal φ he, ?_, fun i ↦ (initialIdeal_finrank hs' he i).trans (ha.2.2.2 i)⟩
  intro p hp i
  exact (mem_initialIdeal_iff he (homogeneousComponent_mem i p)).mpr (hp i)

theorem realizable_iff_graded (hw : wellFormed H = true) :
    Realizable H ↔ HasGradedQuotient H :=
  ⟨Realizable.graded, fun h ↦ h.realizable hw⟩

end HilbertModality

