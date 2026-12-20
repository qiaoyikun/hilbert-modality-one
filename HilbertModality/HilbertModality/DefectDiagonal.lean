import HilbertModality.DefectPivot

/-! Diagonalize the binary part of the leading relation. -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module
variable {A : LocalModel} {x y z : A.carrier} {a b c : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def Diagonal (A : LocalModel) : Prop :=
  ∃ x y z, Gen A x y z ∧ (x^2 ∈ maximal A^3 ∨ x^2+y^2 ∈ maximal A^3 ∨
    x^2+y^2+z^2 ∈ maximal A^3)

private theorem line (h : Gen A x y z)
    (hr : x^2 + φ a*y^2 + φ b*z^2 ∈ maximal A^3) : Diagonal A := by
  by_cases ha : a = 0
  · subst a
    simp only [map_zero,zero_mul,add_zero] at hr
    by_cases hb : b = 0
    · exact ⟨_,_,_,h,Or.inl (by simpa [hb] using hr)⟩
    obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
    have hl' : l ≠ 0 := fun he ↦ hb (by rw [← hl,he];norm_num)
    have hg := (h.flip.swap.scale ((isUnit_iff_ne_zero.mpr hl').map φ)).swap
    exact ⟨_,_,_,hg,Or.inr (Or.inl (by rwa [mul_pow,← map_pow,hl]))⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have ht' : t ≠ 0 := fun he ↦ ha (by rw [← ht,he];norm_num)
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr ht').map φ)).swap
  by_cases hb : b = 0
  · refine ⟨_,_,_,hg,Or.inr (Or.inl ?_)⟩
    rw [mul_pow,← map_pow,ht]
    simpa [hb] using hr
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have hl' : l ≠ 0 := fun he ↦ hb (by rw [← hl,he];norm_num)
  have hg' := (hg.flip.swap.scale ((isUnit_iff_ne_zero.mpr hl').map φ)).swap.flip
  refine ⟨_,_,_,hg',Or.inr (Or.inr ?_)⟩
  rwa [mul_pow,mul_pow,← map_pow,← map_pow,ht,hl]

private theorem square (h : Gen A x y z) (ha : a ≠ 0)
    (hr : x^2 + φ a*y^2 + φ b*z^2 + φ c*y*z ∈ maximal A^3) : Diagonal A := by
  let t := c/(2*a)
  have ht : 2*φ a*φ t = φ c := by
    have hh : 2*a*t = c := by unfold t;field_simp
    simpa only [map_mul,map_ofNat] using congrArg φ hh
  apply line (h.mix (φ t)) (a := a) (b := b-a*t^2)
  rw [map_sub,map_mul,map_pow]
  convert hr using 1
  linear_combination y*z*ht

theorem Pivot.diagonal (hp : Pivot A) : Diagonal A := by
  obtain ⟨x,y,z,a,b,c,h,hr⟩ := hp
  by_cases ha : a ≠ 0
  · exact square h ha hr
  by_cases hb : b ≠ 0
  · apply square h.flip hb (b := a) (c := c)
    convert hr using 1
    ring
  push_neg at ha hb
  simp only [ha,hb,map_zero,zero_mul,add_zero] at hr
  by_cases hc : c = 0
  · exact ⟨_,_,_,h,Or.inl (by simpa [hc] using hr)⟩
  apply square (h.flip.mix (-1)).flip hc (b := 0) (c := c)
  rw [map_zero]
  convert hr using 1
  ring

end HilbertModality.Ternary.Defect
