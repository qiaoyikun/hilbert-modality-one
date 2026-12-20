import HilbertModality.EightLift

/-! Successive depressed cubics. The final expansion uses the cutoff at six. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier

private theorem thirds (s : A.carrier) : ∃ t, 3*t = s := by
  have hu : IsUnit (3 : A.carrier) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℂ) ≠ 0)).map φ
  obtain ⟨t,ht⟩ := hu.exists_right_inv
  exact ⟨t*s,by rw [← mul_assoc,ht,one_mul]⟩

private theorem depress (h : Gen A x y) (hy : y^3 ∈ maximal A^4) :
    ∃ z p q, Gen A x z ∧ z^3 = p*x^3*z+q*x^4 := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,he⟩ := expand h hy
  have hu : IsUnit (1-l) := unit_of_close (A := A) isUnit_one (by simpa using hl)
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  obtain ⟨t,ht⟩ := thirds (u*k)
  let z := y-t*x
  let p := u*j+3*t^2
  let q := u*i+t*p-t^3
  have hz : z^3 = p*x^2*z+q*x^3 := by
    unfold z q p
    linear_combination u*he - y^3*hu - x*y^2*ht
  -- The first translation has coefficient in the maximal ideal.
  have ht0 : t ∈ maximal A := by
    obtain ⟨r,hr⟩ := thirds (1 : A.carrier)
    have hh : t = r*(u*k) := by rw [← ht,← mul_assoc,mul_comm r,hr,one_mul]
    rw [hh]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hk)
  have hp : p ∈ maximal A := Submodule.add_mem _ (Ideal.mul_mem_left _ _ hj)
    (Ideal.mul_mem_left _ _ (show t^2 ∈ maximal A from by
      rw [pow_two];exact Ideal.mul_mem_left _ _ ht0))
  have hq : q ∈ maximal A := Submodule.sub_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hi)
    (Ideal.mul_mem_left _ _ hp)) (by rw [pow_succ];exact Ideal.mul_mem_left _ _ ht0)
  have hg : Gen A x z := h.shear t
  obtain ⟨a,b,hab⟩ := hg.write _ hp
  obtain ⟨c,d,hcd⟩ := hg.write _ hq
  obtain ⟨r,hr⟩ := thirds b
  refine ⟨_,a+d+3*r^2*x,c+r*(a+d)*x+2*r^3*x^2,hg.shear (r*x),?_⟩
  rw [← hab,← hcd,← hr] at hz
  linear_combination hz

private theorem approx (h : Gen A x y) (u : A.carrier) :
    ∃ a b c : ℂ, u - (φ a+φ b*x+φ c*y) ∈ maximal A^2 := by
  obtain ⟨a,ha⟩ := A.sub_scalar_mem u
  obtain ⟨r,s,hr⟩ := h.write _ ha
  obtain ⟨b,hb⟩ := A.sub_scalar_mem r
  obtain ⟨c,hc⟩ := A.sub_scalar_mem s
  refine ⟨a,b,c,?_⟩
  rw [pow_two]
  convert Submodule.add_mem _ (Ideal.mul_mem_mul hb h.left) (Ideal.mul_mem_mul hc h.right) using 1
  linear_combination -hr

def Cubic (A : LocalModel) (a b c d : ℂ) : Prop :=
  ∃ x y, Gen A x y ∧ y^3 = algebraMap ℂ A.carrier a*x^3*y + algebraMap ℂ A.carrier b*x^4 +
    algebraMap ℂ A.carrier c*x^4*y + algebraMap ℂ A.carrier d*x^5

set_option maxHeartbeats 500000 in
theorem triple (hn : maximal A^6 = ⊥) (h : Gen A x y) (hy : y^3 ∈ maximal A^4) :
    ∃ a b c d, Cubic A a b c d := by
  obtain ⟨z,p,q,hg,hz⟩ := depress h hy
  obtain ⟨a,b,c,hp⟩ := approx hg p
  obtain ⟨d,f,g,hq⟩ := approx hg q
  have kill {u v : A.carrier} (hu : u ∈ maximal A^2) (hv : v ∈ maximal A^4) : u*v = 0 := by
    have hm : u*v ∈ maximal A^(2+4) := by rw [pow_add];exact Ideal.mul_mem_mul hu hv
    rw [show 2+4 = 6 by decide,hn] at hm
    exact hm
  have h1 := kill hp (show x^3*z ∈ maximal A^4 from
    Ideal.mul_mem_mul (Ideal.pow_mem_pow hg.left 3) hg.right)
  have h2 := kill hq (Ideal.pow_mem_pow hg.left _)
  have hx : x^6 = 0 := by
    have hv := Ideal.pow_mem_pow hg.left 6
    rw [hn] at hv
    exact hv
  obtain ⟨r,hr⟩ := thirds (φ c)
  refine ⟨a,d,b+g,f,x,_,hg.shear (r*x^2),?_⟩
  rw [map_add]
  linear_combination hz + h1 + h2 - x^3*z^2*hr +
    (3*r^2*z-r^3*x^3+φ a*r+(φ b+φ g)*r*x)*hx

end HilbertModality.Binary.Eight
