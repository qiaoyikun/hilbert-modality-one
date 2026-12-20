import HilbertModality.SevenPivot

/-! Choose the second cubic word before reducing the filtered corrections. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

variable (h : Frame A e x y)
include h

theorem Frame.orient :
    ∃ u v, Frame A e u v ∧
      (u*v^2 ∈ maximal A^4 ∨ u^2*v ∈ maximal A^4 ∧ v^3 ∈ maximal A^4) := by
  have h1 : x^2*y ∈ maximal A^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left 2) h.gen.right
  have h2 : x*y^2 ∈ maximal A^3 := by
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul h.gen.left (Ideal.pow_mem_pow h.gen.right _)
  obtain ⟨ha,hb,hc⟩ := h.four
  have hx : x*(x*y^2) ∈ maximal A^5 := by rwa [← mul_assoc,← pow_two]
  have move (t) : ∃ u v, Frame A e u v ∧
      u^2*v - (x^2*y+2*t*(x*y^2)+t^2*y^3) ∈ maximal A^4 ∧
      u*v^2 - (x*y^2+t*y^3) ∈ maximal A^4 ∧ v^3 - y^3 ∈ maximal A^4 := by
    obtain ⟨z,r,hg,rfl⟩ := h.move t
    let u := x+t*y
    have H (p q l : A.carrier) : p*u^4+q*(u^3*y)+l*(u^2*y^2) ∈ maximal A^4 := by
      have hv : u^2*y^2 ∈ maximal A^4 := by
        rw [show 4 = 2+2 by decide,pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hg.gen.left _) (Ideal.pow_mem_pow h.gen.right _)
      exact Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_pow hg.gen.left _)) (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (Ideal.pow_mem_pow hg.gen.left 3) h.gen.right)))
        (Ideal.mul_mem_left _ _ hv)
    refine ⟨_,_,hg,?_,?_,?_⟩
    · convert H (-r) 0 0 using 1;unfold u;ring
    · convert H (r^2*u) (-2*r) 0 using 1;unfold u;ring
    · convert H (-r^3*u^2) (3*r^2*u) (-3*r) using 1;unfold u;ring
  by_cases hv : y^3 ∈ maximal A^4
  · by_cases hw : x*y^2 ∈ maximal A^4
    · exact ⟨_,_,h,.inl hw⟩
    obtain ⟨a,he⟩ := h.project h2 h1 hx
      (by rw [← mul_assoc,← pow_succ',h.zero];exact Submodule.zero_mem _) hw
    let t := φ (-a/2)
    have ht : 2*t = -φ a := by
      unfold t
      rw [← map_ofNat φ 2,← map_mul,show 2*(-a/2) = -a by ring,map_neg]
    obtain ⟨u,v,hg,hu,_,hw⟩ := move t
    refine ⟨u,v,hg,.inr ⟨?_,by simpa using Submodule.add_mem _ hw hv⟩⟩
    rw [ht,neg_mul,← sub_eq_add_neg] at hu
    convert Submodule.add_mem _ hu (Submodule.add_mem _ he
      (Ideal.mul_mem_left _ (t^2) hv)) using 1
    ring
  obtain ⟨a,he⟩ := h.project (Ideal.pow_mem_pow h.gen.right _) h2 hb hx hv
  obtain ⟨u,v,hg,_,hu,_⟩ := move (-φ a)
  rw [neg_mul,← sub_eq_add_neg] at hu
  exact ⟨u,v,hg,.inl (by simpa using Submodule.add_mem _ hu he)⟩

theorem Frame.tail {u : A.carrier} (hu : u ∈ maximal A^4) (hk : x^2*u = 0) :
    ∃ b c : ℂ, u = φ b*x^(e-1)+φ c*x^e := by
  have hx := Ideal.mul_mem_left _ x hu
  obtain ⟨b,hb⟩ := h.small hx (by rw [← mul_assoc,← pow_two,hk])
  have hd := h.len
  have hm : u - φ b*x^(e-1) ∈ maximal A^4 :=
    Submodule.sub_mem _ hu (Ideal.mul_mem_left _ _
      (Ideal.pow_le_pow_right (by omega : 4 ≤ e-1) (Ideal.pow_mem_pow h.gen.left _)))
  obtain ⟨c,hc⟩ := h.small hm (by
    rw [mul_sub,hb,mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e),sub_self])
  exact ⟨b,c,by linear_combination hc⟩

end HilbertModality.Binary.Seven
