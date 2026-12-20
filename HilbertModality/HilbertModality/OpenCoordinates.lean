import HilbertModality.CoordinateAlgebra

/-!
Adding the inverse of a nowhere-zero polynomial to the coordinates preserves
dimension. Contraction on prime spectra is strictly monotone because every
element in the enlarged algebra has a power of that polynomial as denominator.
-/
noncomputable section
namespace HilbertModality

variable {Ω ι κ : Type}

def invertCoord (x : Ω → ι → ℂ) (d : Ω → ℂ) (t : Ω) : ι ⊕ Unit → ℂ :=
  Sum.elim (x t) (fun _ ↦ (d t)⁻¹)

theorem funcs_subset_inv (x : Ω → ι → ℂ) (d : Ω → ℂ) :
    funcs x ≤ funcs (invertCoord x d) :=
  funcs_le fun i ↦ mem_funcs_coord _ (Sum.inl i)

private theorem clear_inv {x : Ω → ι → ℂ} {d : Ω → ℂ} (hd : d ∈ funcs x)
    (hn : ∀ t, d t ≠ 0) (z : Ω → ℂ) (hz : z ∈ funcs (invertCoord x d)) :
    ∃ n : ℕ, z * d ^ n ∈ funcs x := by
  have h1 (j : ι ⊕ Unit) : ∃ n : ℕ, (fun t ↦ invertCoord x d t j) * d ^ n ∈ funcs x := by
    cases j with
    | inl i =>
      refine ⟨0, ?_⟩
      rw [pow_zero, mul_one]
      exact mem_funcs_coord x i
    | inr i =>
      refine ⟨1, ?_⟩
      have he : (fun t ↦ invertCoord x d t (.inr i)) * d = 1 :=
        funext fun t ↦ inv_mul_cancel₀ (hn t)
      rw [pow_one, he]
      exact (funcs x).one_mem
  obtain ⟨p,rfl⟩ := hz
  change ∃ n : ℕ, MvPolynomial.aeval (R := ℂ) (fun i t ↦ invertCoord x d t i) p * d ^ n ∈ funcs x
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [MvPolynomial.aeval_C, pow_zero, mul_one]
    exact (funcs x).algebraMap_mem _
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn'⟩ := hq
    refine ⟨m+n, ?_⟩
    rw [map_add, add_mul, pow_add, ← mul_assoc, mul_comm (d ^ m), ← mul_assoc]
    exact (funcs x).add_mem ((funcs x).mul_mem hm ((funcs x).pow_mem hd n))
      ((funcs x).mul_mem hn' ((funcs x).pow_mem hd m))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hi⟩ := h1 i
    refine ⟨m+n, ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, pow_add, mul_mul_mul_comm]
    exact (funcs x).mul_mem hm hi

theorem affineDim_invertCoord [Finite ι] {x : Ω → ι → ℂ} {d : Ω → ℂ}
    (hd : d ∈ funcs x) (hn : ∀ t, d t ≠ 0) :
    affineDim (Set.range (invertCoord x d)) = affineDim (Set.range x) := by
  refine le_antisymm ?_ (dim_mono_funcs (funcs_subset_inv x d))
  rw [affineDim_funcs, affineDim_funcs]
  let B := funcs (invertCoord x d)
  let f : funcs x →ₐ[ℂ] B := Subalgebra.inclusion (funcs_subset_inv x d)
  have hu : IsUnit (f ⟨d,hd⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_,mem_funcs_coord (invertCoord x d) (Sum.inr ())⟩,?_⟩
    exact Subtype.ext (funext fun t ↦ mul_inv_cancel₀ (hn t))
  let g : PrimeSpectrum B → PrimeSpectrum (funcs x) :=
    fun p ↦ ⟨Ideal.comap f p.asIdeal, Ideal.comap_isPrime _ _⟩
  apply Order.krullDim_le_of_strictMono g
  intro p q h
  have hpq := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h
  obtain ⟨z,hz,hz'⟩ := SetLike.exists_of_lt hpq
  obtain ⟨n,hn'⟩ := clear_inv hd hn z.val z.property
  let a : funcs x := ⟨_, hn'⟩
  have he : f a = z * (f ⟨d,hd⟩) ^ n := rfl
  apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
  refine lt_of_le_not_ge (Ideal.comap_mono hpq.le) fun hle ↦ ?_
  have hzq : f a ∈ q.asIdeal := by rw [he]; exact Ideal.mul_mem_right _ _ hz
  have hzp : f a ∈ p.asIdeal := hle (show a ∈ (g q).asIdeal from hzq)
  rw [he] at hzp
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    ((p.isPrime.mem_or_mem hzp).resolve_left hz') (hu.pow n))


/-- A change of coordinates whose inverse uses the same inverted scalar
preserves dimension, without requiring a constructibility assumption. -/
theorem affineDim_change [Finite ι] [Finite κ] {x : Ω → ι → ℂ} {y : Ω → κ → ℂ}
    {d : Ω → ℂ} (hx : d ∈ funcs x) (hy : d ∈ funcs y) (hn : ∀ t, d t ≠ 0)
    (hxy : ∀ i, (fun t ↦ x t i) ∈ funcs (invertCoord y d))
    (hyx : ∀ j, (fun t ↦ y t j) ∈ funcs (invertCoord x d)) :
    affineDim (Set.range x) = affineDim (Set.range y) :=
  le_antisymm ((dim_mono_funcs (funcs_le hxy)).trans (affineDim_invertCoord hy hn).le)
    ((dim_mono_funcs (funcs_le hyx)).trans (affineDim_invertCoord hx hn).le)

end HilbertModality
