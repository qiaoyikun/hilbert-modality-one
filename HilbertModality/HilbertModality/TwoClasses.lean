import HilbertModality.Criterion

/-! Two distinct quadratic supports with Hilbert function (1,2,1). -/

noncomputable section
namespace HilbertModality
namespace TwoClasses

private def z : Vec 3 := basisVector 2

private theorem z_ne_zero : z ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [z, basisVector] at this

/-- The radical product with squares z, c z and zero mixed products. -/
private def product (c : ℂ) : Law 3 :=
  LinearMap.mk₂ ℂ (fun u v ↦ (u 0 * v 0 + c * (u 1 * v 1)) • z)
    (by intros; simp only [Pi.add_apply, add_mul, mul_add, add_smul, add_add_add_comm])
    (by intros; simp [Pi.smul_apply, smul_eq_mul, smul_smul, mul_add, mul_assoc, mul_left_comm])
    (by intros; simp only [Pi.add_apply, mul_add, add_smul, add_add_add_comm])
    (by intros; simp [Pi.smul_apply, smul_eq_mul, smul_smul, mul_add, mul_assoc, mul_left_comm])

private theorem product_apply (c : ℂ) (u v : Vec 3) :
    product c u v = (u 0 * v 0 + c * (u 1 * v 1)) • z := rfl

private theorem square (c : ℂ) : product c (basisVector 0) (basisVector 0) = z := by
  simp [product_apply, basisVector]

private theorem mem_X (c : ℂ) : product c ∈ X [1,2,1] := by
  have h1 : powerFromOne (product c) 1 = Submodule.span ℂ {z} := by
    rw [powerFromOne]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u,v,_,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_, (product_apply c u v).symm⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Submodule.subset_span ⟨_, _, Submodule.mem_top, (square c).symm⟩
  have h2 : powerFromOne (product c) 2 = ⊥ := by
    rw [powerFromOne, h1, eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,v,hv,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [product_apply, z, basisVector]
  refine ⟨rfl, ?_, ?_, h2, ?_⟩
  · change ∀ u v : Vec 3, product c u v = product c v u
    intro u v
    rw [product_apply, product_apply, mul_comm (u 0), mul_comm (u 1)]
  · change ∀ u v w : Vec 3, product c (product c u v) w = product c u (product c v w)
    intro u v w
    simp [product_apply, z, basisVector]
  · intro t ht
    change t ≤ 2 at ht
    change Module.finrank ℂ (powerFromOne (product c) t) = _
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl | rfl | rfl
    · simp [powerFromOne, Vec, radicalDim]
    · rw [h1, finrank_span_singleton z_ne_zero]
      rfl
    · rw [h2]
      simp

/-- For rank two the annihilator equals the radical square. -/
private theorem annihilator {x : Vec 3} (hx : ∀ y, product 1 x y = 0) :
    x = x 2 • z := by
  have h0 : x 0 = 0 := by
    simpa [product_apply, basisVector, z_ne_zero] using hx (basisVector 0)
  have h1 : x 1 = 0 := by
    simpa [product_apply, basisVector, z_ne_zero] using hx (basisVector 1)
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp [z, basisVector, h0, h1]

private theorem distinct : product 1 ∉ lawOrbit (product 0) := by
  rintro ⟨g,hg⟩
  let v : Vec 3 := basisVector 1
  have hv : ∀ y, product 1 (g v) y = 0 := by
    intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [← hg]
    simp [v, product_apply, basisVector]
  obtain ⟨x,hx⟩ := g.surjective (basisVector 0)
  have hz : g (product 0 x x) = z := by rw [hg, hx, square]
  have h : v = g v 2 • product 0 x x := by
    apply g.injective
    rw [map_smul, hz]
    exact annihilator hv
  have := congrFun h 1
  simp [v, product_apply, z, basisVector] at this

end TwoClasses

open TwoClasses in
theorem twoClassesPossible :
    FinitelyManyClasses [1,2,1] ∧
    ∃ A B : LocalModel, HasHilbert A [1,2,1] ∧ HasHilbert B [1,2,1] ∧
      ¬ Isomorphic A B := by
  obtain ⟨A, ha, hA⟩ := (lawRealization [1,2,1]).2.1 _ (mem_X 0)
  obtain ⟨B, hb, hB⟩ := (lawRealization [1,2,1]).2.1 _ (mem_X 1)
  exact ⟨oneOutput_finite 2, A, B, ha, hb,
    fun h ↦ distinct ((isomorphic_iff_lawOrbit hA hB).mp h)⟩

end HilbertModality
