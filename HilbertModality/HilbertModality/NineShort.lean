import HilbertModality.NineCases
import HilbertModality.TenSplit

/-! At degree three the two weights agree. Complete the quadratic
relation and, in the split case, scale the two cubes independently. -/
noncomputable section
namespace HilbertModality.Ternary.Nine
open Module Middle
variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier
variable {a b c j : ℂ}

theorem short_end (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3)
    (hu : Bit a) (hv : Bit b) (hy : y^2 = φ a*x^2) (hb : x^2*y = φ b*x^3) :
    Labelled A 3 := by
  obtain ⟨r,hr⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hx h3
  obtain ⟨t,ht,hj⟩ := scale_bit r (by decide : 0 < 2)
  have hg := (h.flip.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap.flip
  have hw : (x*y)^2 = 0 := by
    have hm : x*y ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul h.left h.mid
    have hh : x*y*(x*y) ∈ maximal A^4 := by
      rw [show 4 = 2+2 by decide,pow_add]
      exact Ideal.mul_mem_mul hm hm
    rw [hn] at hh
    rw [pow_two];exact hh
  refine ⟨1,0,0,0,0,0,0,_,a,b,a,.inr rfl,.inl rfl,.inl rfl,.inl rfl,.inl rfl,
    .inl rfl,.inl rfl,hj,hu,hv,hu,x,y,φ t*z,x*y,hg,hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination hb
  · linear_combination x*hy
  · linear_combination φ t*y*h1
  · simp
  · rw [mul_left_comm,h1];simp
  · simpa using hy
  · rw [mul_left_comm,h2];simp
  · rw [mul_pow,← hr,map_mul,map_pow];simp [mul_assoc]

private theorem short_axes (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3)
    (hy : x*y = 0) : Labelled A 3 := by
  obtain ⟨a,ha⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hx
    (Ideal.pow_mem_pow h.mid 3)
  obtain ⟨t,ht,hb⟩ := scale_bit a (by decide : 0 < 3)
  let Y := φ t*y
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap
  have hY : x*Y = 0 := by unfold Y;linear_combination φ t*hy
  have hZ : Y*z = 0 := by unfold Y;linear_combination φ t*h2
  have eq : Y^3 = φ (t^3*a)*x^3 := by
    unfold Y
    rw [mul_pow,map_mul,map_pow,mul_assoc,ha]
  have hp : (x+Y)^3 = x^3+Y^3 := Ten.split_power hY 2
  have hq : (x+Y)^2*(x-Y) = x^3-Y^3 := by linear_combination (x-Y)*hY
  have hu : (x-Y)^2 = φ 1*(x+Y)^2 := by rw [map_one];linear_combination -4*hY
  have hnz : (x+Y)^3 ≠ 0 := by
    rw [hp,eq]
    rcases hb with h0|h0
    · simpa [h0] using hx
    rw [h0,map_one,one_mul,← two_mul]
    exact fun he ↦ hx ((Binary.unit_two A).mul_right_eq_zero.mp he)
  have he : ∃ b, Bit b ∧ (x+Y)^2*(x-Y) = φ b*(x+Y)^3 := by
    rw [hq,hp,eq]
    rcases hb with h0|h0
    · exact ⟨1,.inr rfl,by simp [h0]⟩
    exact ⟨0,.inl rfl,by simp [h0]⟩
  obtain ⟨b,hb,he⟩ := he
  exact short_end (Ten.pair hg) hn hr hnz (by rw [add_mul,h1,hZ,add_zero])
    (by rw [sub_mul,h1,hZ,sub_zero]) h3 (.inr rfl) hb hu he

theorem short_square (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3)
    (hy : y^2 = φ a*x^2) : Labelled A 3 := by
  obtain ⟨t,ht,ha⟩ := scale_bit a (by decide : 0 < 2)
  let Y := φ t*y
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap
  have hZ : Y*z = 0 := by unfold Y;linear_combination φ t*h2
  have eq : Y^2 = φ (t^2*a)*x^2 := by
    unfold Y
    rw [mul_pow,map_mul,map_pow,mul_assoc,hy]
  rcases ha with h0|h0
  · rw [h0,map_zero,zero_mul] at eq
    obtain ⟨b,hb⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hx
      (show x^2*Y ∈ maximal A^3 from Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left 2) hg.mid)
    obtain ⟨s,hs,hv⟩ := scale_bit b (by decide : 0 < 1)
    apply short_end (hg.swap.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap hn hr hx h1
      (by rw [mul_assoc,hZ,mul_zero]) h3 (.inl rfl) hv
    · rw [mul_pow,eq,map_zero,mul_zero,zero_mul]
    · rw [pow_one,map_mul,mul_assoc (φ s),hb,mul_left_comm]
  rw [h0,map_one,one_mul] at eq
  have hxy : (x+Y)*(x-Y) = 0 := by linear_combination -eq
  have hp : (x+Y)*z = 0 := by linear_combination h1+hZ
  have hq : (x-Y)*z = 0 := by linear_combination h1-hZ
  by_cases hne : (x+Y)^3 = 0
  · have hn' : (x-Y)^3 ≠ 0 := by
      intro ho
      have hh : (2:A.carrier)^3*x^3 = 0 := by
        rw [← mul_pow,show 2*x = (x+Y)+(x-Y) by ring,Ten.split_power hxy 2,hne,ho,add_zero]
      exact hx (((Binary.unit_two A).pow 3).mul_right_eq_zero.mp hh)
    exact short_axes (Ten.pair hg).swap hn hr hn' hq hp h3 (by rw [mul_comm,hxy])
  exact short_axes (Ten.pair hg) hn hr hne hp hq h3 hxy

theorem Active.short (H : Active A 3 a c j) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) : Labelled A 3 := by
  by_cases ha : a = 0
  · subst a;exact H.zero
  obtain ⟨x,y,z,w,h,hx,_,_,_hw,_hy,_hz,h1,h2,h3,h4,h5⟩ := H
  let t := c/(2*a)
  have ht : 2*φ t*φ a = φ c := by
    rw [← map_ofNat φ 2,← map_mul,← map_mul,show 2*t*a = c by unfold t;field_simp;ring]
  have hg := (h.swap.add (-φ t)).swap
  apply short_square hg hn hr hx h2 (by linear_combination h4-φ t*h2)
    (by rw [h5];exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.left _)) (a := a+t^2)
  rw [map_add,map_pow]
  change y^2 = φ c*w+φ a*x^2 at h3
  linear_combination h3 - 2*φ t*h1 - w*ht

end HilbertModality.Ternary.Nine
