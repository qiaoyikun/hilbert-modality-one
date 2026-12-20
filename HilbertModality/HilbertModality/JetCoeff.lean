import HilbertModality.JetLead

noncomputable section
namespace HilbertModality.Rows.Jets
open TopLayer Lex
variable {H : HF} {R S : System} {B : Model H R} {C : Model H S}
variable {r s j i d : ℕ} {u : Arrow B C} {α β γ : ℂ}
variable {L : Space H →ₗ[ℂ] ℂ} {f : Row} (h : Tangent u α β) (hL : C.Records L f)

theorem scale_read (hL : C.Records L f) (c : ℂ) (hi : 0 < i+j) :
    L (c • C.val (xy i j)) = c * f (xy i j) := by
  rw [map_smul,hL _ (by simpa using hi),smul_eq_mul]

section
include hL h

theorem readX (hr : 0 < r) (hs : r < s) (hi : 0 < i) (hf : Cap r s i (r*i) f) :
    L (u.g (B.val (xy i 0))) = α^i * f (xy i 0) := by
  rw [(lead_power h hr hs hi).read hL hf,scale_read hL _ hi]

variable (hh : error u β ∈ rest C d)
include hh

theorem readXY (hr : 0 < r) (hs : r < s) (hd : s < r*d) (hi : 0 < i)
    (hf : Cap r s (i+1) (r*i+s) f) :
    L (u.g (B.val (xy i 1))) = α^i * β * f (xy i 1) := by
  have ht := (lead_power h hr hs hi).product (lead_y hh hr hs.le hd) hi (by decide)
  have he := ht.read hL hf
  rw [map_smul C.law,LinearMap.smul_apply,map_smul (C.law _),smul_smul,xy_mul _ hi (by decide),
    scale_read hL _ (by omega)] at he
  exact he

theorem readXYY (hr : 0 < r) (hs : r < s) (hd : s < r*d)
    (hf : Cap r s 3 (r+s+s) f) :
    L (u.g (B.val (xy 1 2))) = α * β^2 * f (xy 1 2) := by
  have hx := lead_x h hr hs
  have hy := lead_y hh hr hs.le hd
  have ht := ((hx.product hy (by decide) (by decide)).product hy (by decide) (by decide)).read hL hf
  simp only [map_smul C.law,LinearMap.smul_apply,map_smul,smul_eq_mul,
    xy_mul _ (by decide : 0 < 1+0) (by decide : 0 < 0+1),
    xy_mul _ (by decide : 0 < 1+1) (by decide : 0 < 0+1)] at ht
  norm_num at ht
  rw [ht,hL _ (by simp)];ring

omit h in
theorem readYYY (hr : 0 < r) (hs : r ≤ s) (hd : s < r*d)
    (hf : Cap r s 3 (s+s+s) f) :
    L (u.g (B.val (xy 0 3))) = β^3 * f (xy 0 3) := by
  have hy := lead_y hh hr hs hd
  have ht := ((hy.product hy (by decide) (by decide)).product hy (by decide) (by decide)).read hL hf
  norm_num [map_smul C.law,LinearMap.smul_apply] at ht
  rw [ht,xy_mul _ (by decide) (by decide),xy_mul _ (by decide) (by decide),hL _ (by simp)]
  norm_num;ring

end

variable (hs : 2 ≤ s) (hh : error u β - γ • C.val (xy s 0) ∈ rest C (s+1))
include hL hs hh h

theorem initialXY (hi : 0 < i) (hf : Cap 1 s (i+1) (i+s) f) :
    L (u.g (B.val (xy i 1))) =
      α^i * (β * f (xy i 1) + γ * f (xy (i+s) 0)) := by
  have ht := (lead_power h (by decide : 0 < 1) (by omega : 1 < s) hi).product
    (atOrder hs hh) hi (by decide)
  rw [one_mul] at ht
  have he := ht.read hL hf
  simp only [add_zero,zero_add,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul] at he
  rw [he,xy_mul _ hi (by decide),xy_mul _ hi (by omega),hL _ (by simp),hL _ (by simp;omega)]
  simp only [add_zero,zero_add]
  ring

theorem initialXYY (hf : Cap 1 s 3 (1+s+s) f) :
    L (u.g (B.val (xy 1 2))) =
      α * (β^2 * f (xy 1 2) + 2*β*γ * f (xy (s+1) 1) + γ^2 * f (xy (2*s+1) 0)) := by
  have hx := lead_x h (by decide : 0 < 1) (by omega : 1 < s)
  have hy := atOrder hs hh
  have ht := ((hx.product hy (by decide) (by decide)).product hy (by decide) (by decide)).read hL hf
  norm_num [map_add C.law,map_smul C.law,LinearMap.add_apply,LinearMap.smul_apply] at ht
  rw [ht]
  simp (disch := omega) only [xy_mul,add_zero,zero_add]
  unfold Model.Records at hL
  simp (disch := simp <;> omega) only [hL]
  ring_nf

omit h hs hh in
theorem initialCube (he : error u β - γ • C.val (xy 2 0) ∈ rest C 3)
    (hf : Cap 1 2 3 6 f) :
    L (u.g (B.val (xy 0 3))) =
      β^3 * f (xy 0 3) + 3*β^2*γ * f (xy 2 2) + 3*β*γ^2 * f (xy 4 1) +
        γ^3 * f (xy 6 0) := by
  have hy := atOrder (by decide) he
  have ht := ((hy.product hy (by decide) (by decide)).product hy (by decide) (by decide)).read hL hf
  norm_num [map_add C.law,map_smul C.law,LinearMap.add_apply,LinearMap.smul_apply] at ht
  rw [ht]
  unfold Model.Records at hL
  simp (disch := decide) only [xy_mul,hL]
  norm_num
  ring
end HilbertModality.Rows.Jets
