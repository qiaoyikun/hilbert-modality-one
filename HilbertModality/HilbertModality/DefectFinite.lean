import HilbertModality.DefectNormal
import HilbertModality.DefectModel
import HilbertModality.TripleFinite
import HilbertModality.TernaryRelations

/-! The two finite templates with four and five ternary quadratic outputs (F11). -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module
variable {A : LocalModel} {x y z : A.carrier} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

set_option maxHeartbeats 500000 in
theorem presentation (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    {i j : ℂ} (hh : x^2 + φ i*y^2 + φ j*z^2 = φ a*y^3 + 3*φ c*y*z^2 + φ d*z^3)
    (hr : finrank ℂ A.carrier = 9+7) : Nonempty (Alg i j a c d ≃ₐ[ℂ] A.carrier) := by
  let q : Poly 3 →ₐ[ℂ] A.carrier := MvPolynomial.aeval ![x,y,z]
  have hm : Ideal.map q (variableIdeal 3) ≤ maximal A := by
    rw [variableIdeal,Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    change MvPolynomial.aeval ![x,y,z] (MvPolynomial.X k) ∈ maximal A
    rw [MvPolynomial.aeval_X]
    fin_cases k
    · exact h.left
    · exact h.mid
    · exact h.right
  have hk : ideal i j a c d ≤ RingHom.ker q := by
    apply sup_le
    · have h0 : Ideal.map q (variableIdeal 3 ^ 4) ≤ ⊥ := by
        rw [Ideal.map_pow,← hn]
        exact pow_le_pow_left' hm _
      exact fun _ hp ↦ h0 (Ideal.mem_map_of_mem q hp)
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change q (relation i j a c d (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2)) = 0
      simp only [relation,q,map_sub,map_add,map_pow,map_smul,map_mul,MvPolynomial.aeval_X,
        sub_eq_zero,Algebra.smul_def,AlgHom.commutes,map_ofNat]
      change x^2 + φ i*y^2 + φ j*z^2 = φ a*y^3 + 3*φ c*(y*z^2) + φ d*z^3
      linear_combination hh
  let f := Ideal.Quotient.liftₐ (ideal i j a c d) q hk
  apply equiv_of_bound f _ (dimension i j a c d) hr
  exact h.onto hn f
    ⟨Ideal.Quotient.mk (ideal i j a c d) (MvPolynomial.X 0),by simp [f,q]⟩
    ⟨Ideal.Quotient.mk (ideal i j a c d) (MvPolynomial.X 1),by simp [f,q]⟩
    ⟨Ideal.Quotient.mk (ideal i j a c d) (MvPolynomial.X 2),by simp [f,q]⟩

end HilbertModality.Ternary.Defect

namespace HilbertModality
open Ternary

theorem finite_1357 : FinitelyManyClasses [1,3,5,7] := by
  apply Binary.cover (fun i : Bool × Bool × Bool × Bool × Bool ↦
    Defect.Alg (value i.1) (value i.2.1) (value i.2.2.1) (value i.2.2.2.1) (value i.2.2.2.2))
  intro A h
  obtain ⟨i,j,a,c,d,x,y,z,hi,hj,ha,hc,hd,hg,hh⟩ := Defect.normal h
  obtain ⟨l,rfl⟩ := hi.code
  obtain ⟨m,rfl⟩ := hj.code
  obtain ⟨n,rfl⟩ := ha.code
  obtain ⟨p,rfl⟩ := hc.code
  obtain ⟨r,rfl⟩ := hd.code
  exact ⟨(l,m,n,p,r),Defect.presentation hg h.2.2.1 hh h.finrank_sum⟩

theorem f11_finite {F : HF} (h : f11 F = true) : FinitelyManyClasses F := by
  simp only [f11,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl
  · exact finite_134
  · exact finite_1357

theorem f11_modality {F : HF} (hf : f11 F = true) : ModalityExactly F 0 := by
  have ht : FiniteTemplate F := by simp [FiniteTemplate,finiteTests,hf]
  exact (finitenessCriterion _ (admissible_templates (.inl ht))).mpr (f11_finite hf)

end HilbertModality
