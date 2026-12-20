import HilbertModality.ScalarLayer
import HilbertModality.BinaryEndpoint

/-! Three generators of the maximal ideal and elementary operations on them. -/
noncomputable section
namespace HilbertModality.Ternary

structure Gen (A : LocalModel) (x y z : A.carrier) : Prop where
  left : x ∈ maximal A
  mid : y ∈ maximal A
  right : z ∈ maximal A
  write : ∀ u ∈ maximal A, ∃ a b c : A.carrier, a*x + b*y + c*z = u

variable {A : LocalModel} {x y z : A.carrier}

theorem generators {L : HF} (ha : HasHilbert A (1::3::L)) :
    ∃ x y z, Gen A x y z := by
  obtain ⟨f,_,_,hf⟩ := ha.exists_trunc_projection
  let p : Fin 3 → A.carrier := fun i ↦ f (truncVar (1::3::L) i)
  have he : maximal A = Ideal.span ({p 0,p 1,p 2} : Set A.carrier) := by
    rw [← hf,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
    apply congrArg Ideal.span
    change Set.range p = _
    ext a
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  refine ⟨p 0,p 1,p 2,?_,?_,?_,?_⟩
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he];exact Ideal.subset_span (by simp)
  intro u hu
  rw [he] at hu
  obtain ⟨a,w,hw,rfl⟩ := Ideal.mem_span_insert.mp hu
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp hw
  exact ⟨a,b,c,add_assoc _ _ _⟩

theorem Gen.flip (h : Gen A x y z) : Gen A x z y := by
  refine ⟨h.left,h.right,h.mid,?_⟩
  intro v hv
  obtain ⟨a,b,c,rfl⟩ := h.write v hv
  exact ⟨a,c,b,by ring⟩

theorem Gen.swap (h : Gen A x y z) : Gen A y x z := by
  refine ⟨h.mid,h.left,h.right,?_⟩
  intro v hv
  obtain ⟨a,b,c,rfl⟩ := h.write v hv
  exact ⟨b,a,c,by ring⟩

theorem Gen.add (h : Gen A x y z) (t : A.carrier) : Gen A (x+t*y) y z := by
  refine ⟨(maximal A).add_mem h.left (Ideal.mul_mem_left _ _ h.mid),h.mid,h.right,?_⟩
  intro v hv
  obtain ⟨a,b,c,rfl⟩ := h.write v hv
  exact ⟨a,b-a*t,c,by ring⟩

theorem Gen.mix (h : Gen A x y z) (t : A.carrier) : Gen A x (y+t*z) z :=
  ((h.swap.flip.add t).flip).swap

theorem Gen.scale (h : Gen A x y z) {t : A.carrier} (ht : IsUnit t) :
    Gen A (t*x) y z := by
  obtain ⟨d,hd⟩ := ht.exists_right_inv
  refine ⟨Ideal.mul_mem_left _ _ h.left,h.mid,h.right,?_⟩
  intro v hv
  obtain ⟨a,b,c,rfl⟩ := h.write v hv
  exact ⟨a*d,b,c,by linear_combination a*x*hd⟩

theorem Gen.onto (h : Gen A x y z) {e : ℕ} (hz : maximal A ^ e = ⊥)
    {R : Type} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] A.carrier)
    (hx : x ∈ f.range) (hy : y ∈ f.range) (hz' : z ∈ f.range) : Function.Surjective f := by
  apply surjective_of_range_mod_sq f (maximal A) hz A.sub_scalar_mem
  intro u hu
  obtain ⟨a,b,c,rfl⟩ := h.write _ hu
  obtain ⟨s,hs⟩ := A.sub_scalar_mem a
  obtain ⟨t,ht⟩ := A.sub_scalar_mem b
  obtain ⟨r,hr⟩ := A.sub_scalar_mem c
  let φ := algebraMap ℂ A.carrier
  refine ⟨φ s*x + φ t*y + φ r*z,
    f.range.add_mem (f.range.add_mem (f.range.mul_mem (f.range.algebraMap_mem _) hx)
      (f.range.mul_mem (f.range.algebraMap_mem _) hy))
        (f.range.mul_mem (f.range.algebraMap_mem _) hz'),
    (maximal A).add_mem ((maximal A).add_mem (Ideal.mul_mem_left _ _ h.left)
      (Ideal.mul_mem_left _ _ h.mid)) (Ideal.mul_mem_left _ _ h.right),?_⟩
  rw [add_sub_add_comm,add_sub_add_comm,← sub_mul,← sub_mul,← sub_mul,pow_two]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_mul hs h.left)
    (Ideal.mul_mem_mul ht h.mid)) (Ideal.mul_mem_mul hr h.right)

end HilbertModality.Ternary
