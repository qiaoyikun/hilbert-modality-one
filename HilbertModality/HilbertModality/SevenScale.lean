import HilbertModality.SevenForms

/-! Diagonal actions on the three mixed cubic tables. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d q : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

variable {s t u v w r : ℂ}

theorem R.scale (h : R A e b c) (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : t^3*b = s^(e-1)*u) (hv : t^3*c = s^e*v) : R A e u v := by
  obtain ⟨x,y,h,h1,h2⟩ := h
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)
  have h3 := congrArg φ hu
  have h4 := congrArg φ hv
  simp only [map_mul,map_pow] at h3 h4
  refine ⟨_,_,hg,?_,?_⟩
  · linear_combination (φ s)^2*φ t*h1
  · rw [mul_pow _ x,mul_pow _ x]
    linear_combination (φ t)^3*h2 + x^(e-1)*h3 + x^e*h4

private theorem scaleB (hl : 5 ≤ e)
    (h : x*y^2 = φ b*x^(e-1)+φ c*x^e)
    (hu : t^2*b = s^(e-2)*u) (hv : t^2*c = s^(e-1)*v) :
    φ s*x*(φ t*y)^2 = φ u*(φ s*x)^(e-1)+φ v*(φ s*x)^e := by
  have h3 := congrArg φ hu
  have h4 := congrArg φ hv
  simp only [map_mul,map_pow] at h3 h4
  have hs : φ s^(e-1) = φ s^(e-2)*φ s := by
    rw [← pow_succ,show e-2+1 = e-1 by omega]
  have ht : φ s^e = φ s^(e-1)*φ s := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e)]
  rw [mul_pow _ x,mul_pow _ x]
  linear_combination φ s*(φ t)^2*h + φ s*x^(e-1)*h3 + φ s*x^e*h4 -
    φ u*x^(e-1)*hs - φ v*x^e*ht

theorem D.scale (h : D A e d b c) (hl : 5 ≤ e) (hs : s ≠ 0) (ht : t ≠ 0)
    (hw : t^3*d = s^e*w) (hu : t^2*b = s^(e-2)*u) (hv : t^2*c = s^(e-1)*v) :
    D A e w u v := by
  obtain ⟨x,y,h,h1,h2,hB⟩ := h
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)
  have h3 := congrArg φ hw
  simp only [map_mul,map_pow] at h3
  refine ⟨_,_,hg,?_,?_,scaleB hl hB hu hv⟩
  · linear_combination (φ s)^3*φ t*h1
  · rw [mul_pow _ x]
    linear_combination (φ t)^3*h2 + x^e*h3

theorem O.scale (h : O A e a q b c) (hl : 5 ≤ e) (hs : s ≠ 0) (ht : t ≠ 0)
    (hw : s^2*a = t^2*w) (hr : t^4*q = s^e*r)
    (hu : t^2*b = s^(e-2)*u) (hv : t^2*c = s^(e-1)*v) :
    O A e w r u v := by
  obtain ⟨x,y,h,h1,h2,hq,hB⟩ := h
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr ht).map φ)
  have h3 := congrArg φ hw
  have h4 := congrArg φ hr
  simp only [map_mul,map_pow] at h3 h4
  refine ⟨_,_,hg,?_,?_,?_,scaleB hl hB hu hv⟩
  · linear_combination (φ s)^2*φ t*h1 + φ t*y^3*h3
  · linear_combination φ s*(φ t)^3*h2
  · rw [mul_pow _ x]
    linear_combination (φ t)^4*hq + x^e*h4

end HilbertModality.Binary.Seven
