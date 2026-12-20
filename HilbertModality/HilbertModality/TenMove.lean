import HilbertModality.TenPower

/-! Normalize the terminal products before completing the binary square. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ} {c d l m : ℂ}

def Raw (A : LocalModel) (n : ℕ) (c d l m : ℂ) : Prop :=
  ∃ x y z, Core A n x y z ∧
    y*z = algebraMap ℂ A.carrier d*x^(n+3)+algebraMap ℂ A.carrier c*x^(n+2)*y ∧
    z^2 = algebraMap ℂ A.carrier m*x^(n+3)+algebraMap ℂ A.carrier l*x^(n+2)*y

theorem Raw.mix (hr : Raw A n c d l m) (t : ℂ) : Raw A n (c+t*l) (d+t*m) l m := by
  obtain ⟨x,y,z,h,hy,hz⟩ := hr
  have hz' : x^(n+2)*z = 0 := by rw [pow_succ,mul_assoc,h.xz,mul_zero]
  have hp : x^(n+2)*(y+φ t*z) = x^(n+2)*y := by linear_combination φ t*hz'
  have he : (y+φ t*z)^2 ∈ maximal A^3 := by
    have hm := Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) h.yz
    have hw := Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) h.zz
    convert Submodule.add_mem _ (Submodule.add_mem _ h.sq
      (Ideal.mul_mem_left _ (2*φ t) hm)) (Ideal.mul_mem_left _ ((φ t)^2) hw) using 1
    ring
  have hm : (y+φ t*z)*z ∈ maximal A^(n+3) := by
    rw [add_mul,mul_assoc,← pow_two]
    exact Submodule.add_mem _ h.yz (Ideal.mul_mem_left _ _ h.zz)
  refine ⟨_,_,_,⟨h.gen.mix (φ t),h.cut,h.xz,he,hm,h.zz⟩,?_,?_⟩
  · rw [mul_assoc _ (x^(n+2)),hp,map_add,map_add,map_mul,map_mul]
    linear_combination hy + φ t*hz
  · rw [mul_assoc _ (x^(n+2)),hp]
    linear_combination hz

theorem Core.correct (h : Core A n x y z) (a b : A.carrier) :
    ∃ p ∈ maximal A^2, x*p = a*x^(n+3)+b*x^(n+2)*y ∧ y*p = a*x^(n+2)*y ∧
      z*p = 0 ∧ p^2 = 0 := by
  let p := a*x^(n+2)+b*(x^(n+1)*y)
  have hm : p ∈ maximal A^(n+2) :=
    Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.gen.left _))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left (n+1)) h.gen.mid))
  have hp := Ideal.pow_le_pow_right (by omega : 2 ≤ n+2) hm
  have hy : x^(n+1)*y^2 = 0 := by
    have hh : x^(n+1)*y^2 ∈ maximal A^(n+1+3) := by
      rw [pow_add];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) h.sq
    rw [show n+1+3 = n+3+1 by omega,h.cut] at hh
    exact hh
  refine ⟨p,hp,?_,?_,by rw [mul_comm,silent h.dir h.xz hp],?_⟩
  · unfold p
    simp only [pow_succ]
    ring
  · unfold p
    linear_combination b*hy
  rw [pow_two]
  have ht : p*p ∈ maximal A^(n+2+2) := by rw [pow_add];exact Ideal.mul_mem_mul hm hp
  rw [show n+2+2 = n+3+1 by omega,h.cut] at ht
  exact ht

set_option maxHeartbeats 650000 in
theorem Raw.move (hr : Raw A n c d l m) (u v : ℂ) :
    Raw A n (c-(n+4:ℂ)*u*d-v*m) d (l-(n+3:ℂ)*u*m) m := by
  obtain ⟨x,y,z,h,hy,hz⟩ := hr
  let a := -(φ u*φ d+φ v*φ m)
  let b := -(φ u*φ c+φ v*φ l+φ u*a)
  obtain ⟨p,hp,h1,h2,h3,h4⟩ := h.correct a b
  let X := x+(φ u*y+φ v*z)
  have hg : Gen A X y z := by
    simpa [X,add_assoc] using (((h.gen.add (φ u)).flip.add (φ v)).flip)
  have hx : X*(z+p) = 0 := by
    unfold X
    unfold b at h1
    unfold a at h1 h2
    linear_combination h.xz + φ u*hy + φ v*hz + h1 + φ u*h2 + φ v*h3
  have hw : (z+p)^2 = z^2 := by linear_combination 2*h3+h4
  have ht : y*(z+p) ∈ maximal A^(n+3) := by
    rw [mul_add,h2,mul_assoc]
    exact Submodule.add_mem _ h.yz (Ideal.mul_mem_left _ _
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left (n+2)) h.gen.mid))
  have hg' := (perturb h.cut hg.flip.swap hp).swap.flip
  obtain ⟨hu,hv⟩ := h.change (φ u) (φ v)
  refine ⟨_,_,_,⟨hg',h.cut,hx,h.sq,ht,by rw [hw];exact h.zz⟩,?_,?_⟩
  · rw [mul_assoc _ (X^(n+2)),show X^(n+2)*y = _ from hv,show X^(n+3) = _ from hu]
    simp only [map_sub,map_mul,map_add,map_natCast,map_ofNat]
    unfold a at h2
    linear_combination hy+h2
  · rw [hw,mul_assoc _ (X^(n+2)),show X^(n+2)*y = _ from hv,show X^(n+3) = _ from hu]
    simp only [map_sub,map_mul,map_add,map_natCast,map_ofNat]
    linear_combination hz

end HilbertModality.Ternary.Ten
