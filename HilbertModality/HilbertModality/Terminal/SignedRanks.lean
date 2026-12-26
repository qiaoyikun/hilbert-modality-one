import HilbertModality.Terminal.SignedLifts
import HilbertModality.Terminal.Derivations

/-!
# Orbit dimensions of the cubic pencils

At the bottom, replacing one y by x takes xy² outside the relations.
Two strict inclusions then determine every dimension.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.BinaryPencil
open Vertex Presentation Terminal Terminal.Flow

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem pure_positive : 1 ≤ fiberDimension (diagram Vertex.pure) := by
  obtain ⟨x,y,hxy⟩ := (diagram_has Vertex.pure).presented rfl
  obtain ⟨D,he,hp⟩ := Presented.presentation (X := diagram Vertex.pure) hxy
  have h₁ : xy2 ∈ plane D := by
    have hu : relation₁ Vertex.pure.point ∈ plane D := by
      rw [hp]
      exact Submodule.subset_span ⟨0,rfl⟩
    simpa [relation₁,Vertex.point] using hu
  have h₂ : x2y ∈ plane (pair.opposite D) := by
    simpa [perpendicular₂,Vertex.point] using (perp_equations hp).2
  rw [pair.plane_opposite,pair.mem_perp] at h₂
  by_contra! hn
  have hs := stabilizer_dimension shape he
  have ht : stabilizer D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show finrank ℂ (Square (embDim H)) = embDim H ^ 2 by
      simp [Square,Module.finrank_pi_fintype,sq]]
    omega
  let M : Square 2 := ![0,basisVector 0]
  have hm : M ∈ stabilizer D := ht.symm ▸ Submodule.mem_top
  let u : HilbertModality.Poly 2 := MvPolynomial.X 0
  let v : HilbertModality.Poly 2 := MvPolynomial.X 1
  have hw : proj H (u^1*v^2) ∈ D.J := (plane_mem D _).mp h₁
  have heq : fieldMap 2 M (u^1*v^2) = u^2*v^1 + u^2*v^1 := by
    have hx : fieldMap 2 M u = 0 := by rw [show u = MvPolynomial.X 0 from rfl,field_X]; simp [M,linearForm]
    have hy : fieldMap 2 M v = u := by rw [show v = MvPolynomial.X 1 from rfl,field_X]; exact unit_letter 0
    rw [pow_one,pow_one,pow_two,Derivation.leibniz,Derivation.leibniz,hx,hy]
    simp only [smul_eq_mul]
    ring
  have hw' := field_kernel shape hm hw
  change proj H (fieldMap 2 M (u^1*v^2)) ∈ D.J at hw'
  rw [heq,map_add] at hw'
  have hh := h₂ (x2y + x2y) ((plane_mem D (x2y+x2y)).mpr hw')
  simp only [x2y,LinearEquiv.map_add,LinearMap.add_apply,polar_entry] at hh
  norm_num [Nat.choose] at hh

theorem along {v w : Vertex} (hne : v ≠ Vertex.pure) (h : v < w) :
    fiberDimension (diagram Vertex.pure) = 1 ∧ fiberDimension (diagram v) = 2 ∧
    fiberDimension (diagram w) = 3 := by
  have h₀ := pure_positive
  have h₁ := fiberDimension_strictMono H
    (diagram.strictMono (show Vertex.pure < v from
      lt_of_le_of_ne ((below_iff).mpr (.inr (.inl rfl))) (Ne.symm hne)))
  have h₂ := fiberDimension_strictMono H (diagram.strictMono h)
  have h₃ : fiberDimension (diagram w) ≤ 3 := shape.projective_bound _
  omega

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = 1 + level v := by
  have h (t : Option ℂ) := along (show Vertex.triple ≠ Vertex.pure by simp)
    (show Vertex.triple < regular t by simp [lt_iff_le_not_ge,below_iff,Below])
  cases v with
  | pure => exact (h none).1
  | triple => exact (h none).2.1
  | plus => exact (along (show plus ≠ Vertex.pure by simp)
      (show plus < regular (some 1) by simp [lt_iff_le_not_ge,below_iff,Below])).2.1
  | minus => exact (along (show minus ≠ Vertex.pure by simp)
      (show minus < regular (some (-1)) by simp [lt_iff_le_not_ge,below_iff,Below])).2.1
  | regular t => exact (h t).2.2

theorem law_dimensions (v : Vertex) :
    orbitDimension (diagram v) = 36 + level v ∧ derivations (diagram v) = 13 - level v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have h : radicalDim H = 7 := rfl
  have h' : embDim H = 2 := rfl
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    h,h'] at he
  have hb : level v ≤ 2 := by cases v <;> simp [level]
  omega

end TerminalGeometry.BinaryPencil

end
