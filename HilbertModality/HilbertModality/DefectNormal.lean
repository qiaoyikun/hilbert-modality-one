import HilbertModality.DefectDiagonal
import HilbertModality.DefectCubic
import HilbertModality.DefectLayer

/-! Remove the cubic terms containing an active variable. -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module
variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier

def Normal (A : LocalModel) : Prop :=
  ∃ (i j a c d : ℂ) (x y z : A.carrier), Bit i ∧ Bit j ∧ Bit a ∧ Bit c ∧ Bit d ∧
    Gen A x y z ∧ x^2 + algebraMap ℂ A.carrier i*y^2 + algebraMap ℂ A.carrier j*z^2 =
      algebraMap ℂ A.carrier a*y^3 + 3*algebraMap ℂ A.carrier c*y*z^2 +
        algebraMap ℂ A.carrier d*z^3

private theorem adjust (hn : maximal A^4 = ⊥) (h : Gen A x y z) {p : A.carrier}
    (hp : p ∈ maximal A^2) : ∃ X, Gen A X y z ∧ X^2 = x^2-x*p := by
  let t := φ (-1/2)
  have ht : 2*t = -1 := by
    simpa only [map_mul,map_ofNat,map_neg,map_one] using
      congrArg φ (show (2 : ℂ)*(-1/2) = -1 by norm_num)
  refine ⟨_,perturb hn h (Ideal.mul_mem_left _ t hp),?_⟩
  linear_combination t^2*vanish hn hp hp + x*p*ht

private theorem rank_one (hn : maximal A^4 = ⊥) (h : Gen A x y z)
    (hr : x^2 ∈ maximal A^3) : Normal A := by
  obtain ⟨p,hp,a,b,c,d,he⟩ := expand hn h hr
  obtain ⟨X,hg,hX⟩ := adjust hn h hp
  have form : Form A a (b/3) (c/3) d := by
    have aux (t : ℂ) : 3*φ (t/3) = φ t := by
      simpa only [map_mul,map_ofNat] using congrArg φ (show 3*(t/3) = t by ring)
    refine ⟨_,_,_,hg,?_⟩
    rw [aux,aux,hX,he]
    ring
  obtain ⟨i,k,hi,hk,x,y,z,hg,hq⟩ := form.reduce
  exact ⟨0,0,i,k,0,_,_,_,Or.inl rfl,Or.inl rfl,hi,hk,Or.inl rfl,hg,by simpa using hq⟩

private theorem high (hn : maximal A^4 = ⊥) (h : Gen A x y z) {j : ℂ}
    (hj : Bit j) (hr : x^2 + y^2 + φ j*z^2 ∈ maximal A^3) : Normal A := by
  obtain ⟨p,hp,a,b,c,d,he⟩ := expand hn h hr
  obtain ⟨X,hX,hx⟩ := adjust hn h hp
  have hq : φ a*y^2 + φ b*y*z + φ c*z^2 ∈ maximal A^2 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _
      (Ideal.pow_mem_pow h.mid 2)) ?_) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.right 2))
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ h.mid) h.right
  obtain ⟨Y,hY,hy⟩ := adjust hn hX.swap hq
  have hh : X^2 + Y^2 + φ j*z^2 = φ d*z^3 := by linear_combination hx + hy + he
  rcases hj with rfl|rfl
  · obtain ⟨t,ht,hb⟩ := scale_bit d (by decide : 0 < 3)
    have hg := (hY.flip.swap.scale ((isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map φ)).swap.flip
    have ht' : φ t * (φ (t⁻¹) * z) = z := by
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
    refine ⟨1,0,0,0,t^3*d,_,_,_,Or.inr rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl,hb,hg.swap,?_⟩
    simp only [map_one,map_zero,zero_mul,mul_zero,one_mul,add_zero,zero_add] at hh ⊢
    rw [← ht'] at hh
    rw [map_mul,map_pow]
    linear_combination hh
  · obtain ⟨Z,hZ,hz⟩ := adjust hn hY.flip.swap
      (Ideal.mul_mem_left _ (φ d) (Ideal.pow_mem_pow h.right 2))
    refine ⟨1,1,0,0,0,_,_,_,Or.inr rfl,Or.inr rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl,
      hZ.swap.flip.swap,?_⟩
    simp only [map_one,map_zero,zero_mul,mul_zero,one_mul,add_zero,zero_add] at hh ⊢
    linear_combination hh + hz

theorem normal (ha : HasHilbert A [1,3,5,7]) : Normal A := by
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  have hr : layerRank A 2 = 5 := by rw [ha.2.2.2];rfl
  obtain ⟨_,_,_,hg⟩ := generators ha
  obtain ⟨x,y,z,h,hh|hh|hh⟩ := (pivot hg hr).diagonal
  · exact rank_one hn h hh
  · exact high hn h (j := 0) (Or.inl rfl) (by simpa using hh)
  · exact high hn h (j := 1) (Or.inr rfl) (by simpa using hh)

end HilbertModality.Ternary.Defect
