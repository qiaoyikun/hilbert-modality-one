import HilbertModality.BinaryUnits

/-! Generator changes that preserve the maximal ideal. -/
noncomputable section
namespace HilbertModality.Binary
open Module

structure Gen (A : LocalModel) (x y : A.carrier) : Prop where
  left : x ∈ maximal A
  right : y ∈ maximal A
  write : ∀ z ∈ maximal A, ∃ a b : A.carrier, a*x + b*y = z

variable {A : LocalModel} {x y : A.carrier}

theorem generators {L : HF} (ha : HasHilbert A (1::2::L)) :
    ∃ x y, Gen A x y := by
  obtain ⟨f,_,_,hf⟩ := ha.exists_trunc_projection
  let p : Fin 2 → A.carrier := fun i ↦ f (truncVar (1::2::L) i)
  have he : maximal A = Ideal.span ({p 0,p 1} : Set A.carrier) := by
    rw [← hf,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
    apply congrArg Ideal.span
    change Set.range p = _
    ext a
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  refine ⟨p 0,p 1,?_,?_,?_⟩
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he]
    exact fun _ hz ↦ Ideal.mem_span_pair.mp hz

theorem Gen.swap (h : Gen A x y) : Gen A y x := by
  refine ⟨h.right,h.left,?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := h.write _ hz
  exact ⟨b,a,add_comm _ _⟩

theorem Gen.shear (h : Gen A x y) (c : A.carrier) : Gen A x (y - c*x) := by
  refine ⟨h.left,(maximal A).sub_mem h.right (Ideal.mul_mem_left _ _ h.left),?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := h.write _ hz
  exact ⟨a+b*c,b,by ring⟩

theorem Gen.scale (h : Gen A x y) {c : A.carrier} (hc : IsUnit c) : Gen A x (c*y) := by
  obtain ⟨d,hd⟩ := hc.exists_right_inv
  refine ⟨h.left,Ideal.mul_mem_left _ _ h.right,?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := h.write _ hz
  exact ⟨a,b*d,by linear_combination b*y*hd⟩

theorem Gen.onto (h : Gen A x y) {e : ℕ} (hz : maximal A ^ e = ⊥)
    {R : Type} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] A.carrier)
    (hx : x ∈ f.range) (hy : y ∈ f.range) : Function.Surjective f := by
  apply surjective_of_range_mod_sq f (maximal A) hz A.sub_scalar_mem
  intro z hz'
  obtain ⟨a,b,rfl⟩ := h.write _ hz'
  obtain ⟨s,hs⟩ := A.sub_scalar_mem a
  obtain ⟨t,ht⟩ := A.sub_scalar_mem b
  refine ⟨algebraMap ℂ A.carrier s*x + algebraMap ℂ A.carrier t*y,
    f.range.add_mem (f.range.mul_mem (f.range.algebraMap_mem _) hx)
      (f.range.mul_mem (f.range.algebraMap_mem _) hy),
    (maximal A).add_mem (Ideal.mul_mem_left _ _ h.left) (Ideal.mul_mem_left _ _ h.right),?_⟩
  rw [add_sub_add_comm,← sub_mul,← sub_mul,pow_two]
  exact Submodule.add_mem _ (Ideal.mul_mem_mul hs h.left) (Ideal.mul_mem_mul ht h.right)

end HilbertModality.Binary
