import HilbertModality.Triple

/-! Modulo x times the second power, the third power consists of binary cubics. -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module
variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier

theorem vanish (hn : maximal A^4 = ⊥) {u v : A.carrier}
    (hu : u ∈ maximal A^2) (hv : v ∈ maximal A^2) : u*v = 0 := by
  have h : u*v ∈ maximal A^4 := by
    rw [show maximal A^4 = maximal A^2*maximal A^2 by ring]
    exact Ideal.mul_mem_mul hu hv
  rwa [hn,Ideal.mem_bot] at h

theorem perturb (hn : maximal A^4 = ⊥) (h : Gen A x y z)
    {p : A.carrier} (hp : p ∈ maximal A^2) : Gen A (x+p) y z := by
  let J := Ideal.span ({x+p,y,z} : Set A.carrier)
  have hx : x+p ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  have hz : z ∈ J := Ideal.subset_span (by simp)
  have hl : maximal A ≤ J := by
    rw [← pow_one (maximal A)]
    apply Binary.Scalar.lift_le (e := 3) hn
    rw [pow_one]
    intro v hv
    obtain ⟨r,s,t,rfl⟩ := h.write _ hv
    have hm : x ∈ J ⊔ maximal A^2 :=
      Submodule.mem_sup.mpr ⟨x+p,hx,-p,Submodule.neg_mem _ hp,by abel⟩
    have incl : J ≤ J ⊔ maximal A^2 := le_sup_left
    exact Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hm)
      (Ideal.mul_mem_left _ _ (incl hy))) (Ideal.mul_mem_left _ _ (incl hz))
  refine ⟨Submodule.add_mem _ h.left (Ideal.pow_le_self (by decide : 2 ≠ 0) hp),h.mid,h.right,?_⟩
  intro u hu
  obtain ⟨r,w,hw,rfl⟩ := Ideal.mem_span_insert.mp (hl hu)
  obtain ⟨s,t,rfl⟩ := Ideal.mem_span_pair.mp hw
  exact ⟨r,s,t,add_assoc _ _ _⟩

private theorem scalar (hn : maximal A^4 = ⊥) (p : A.carrier)
    {t : A.carrier} (ht : t ∈ maximal A^3) : ∃ c : ℂ, p*t = φ c*t := by
  obtain ⟨c,hc⟩ := A.sub_scalar_mem p
  have hm : (p-φ c)*t ∈ maximal A^4 := by
    rw [pow_succ' _ 3]
    exact Ideal.mul_mem_mul hc ht
  rw [hn,Ideal.mem_bot,sub_mul,sub_eq_zero] at hm
  exact ⟨c,hm⟩

def Layer (x y z r : A.carrier) : Prop :=
  ∃ p ∈ maximal A^2, ∃ a b c d : ℂ,
    r = x*p + (φ a*y^3 + φ b*y^2*z + φ c*y*z^2 + φ d*z^3)

private theorem combine {r t : A.carrier} (hr : Layer (A := A) x y z r)
    (ht : Layer (A := A) x y z t) : Layer (A := A) x y z (r+t) := by
  obtain ⟨p,hp,a,b,c,d,rfl⟩ := hr
  obtain ⟨q,hq,f,g,i,j,rfl⟩ := ht
  refine ⟨p+q,Submodule.add_mem _ hp hq,a+f,b+g,c+i,d+j,?_⟩
  simp only [map_add]
  ring

theorem expand (hn : maximal A^4 = ⊥) (h : Gen A x y z) {r : A.carrier}
    (hr : r ∈ maximal A^3) : Layer (A := A) x y z r := by
  rw [pow_succ _ 2,pow_two] at hr
  refine Submodule.mul_induction_on (C := fun t ↦ Layer (A := A) x y z t) hr ?_
    (fun _ _ ↦ combine)
  intro p hp t ht
  refine Submodule.mul_induction_on (C := fun r ↦ Layer (A := A) x y z (r*t)) hp ?_ ?_
  · intro u hu v hv
    obtain ⟨a,b,c,hu'⟩ := h.write _ hu
    obtain ⟨d,f,g,hv'⟩ := h.write _ hv
    obtain ⟨i,j,k,ht'⟩ := h.write _ ht
    have hy : b*y+c*z ∈ maximal A :=
      Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.mid) (Ideal.mul_mem_left _ _ h.right)
    have hz : f*y+g*z ∈ maximal A :=
      Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.mid) (Ideal.mul_mem_left _ _ h.right)
    have h2 {p q : A.carrier} (r : A.carrier) (hp : p ∈ maximal A) (hq : q ∈ maximal A) :
        r*p*q ∈ maximal A^2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hp) hq
    have h3 : y^2*z ∈ maximal A^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mid 2) h.right
    have h4 : y*z^2 ∈ maximal A^3 := by
      rw [pow_succ' _ 2]
      exact Ideal.mul_mem_mul h.mid (Ideal.pow_mem_pow h.right 2)
    obtain ⟨l,hl⟩ := scalar hn (b*f*j) (Ideal.pow_mem_pow h.mid 3)
    obtain ⟨m,hm⟩ := scalar hn (b*f*k+b*g*j+c*f*j) h3
    obtain ⟨n,hn'⟩ := scalar hn (b*g*k+c*f*k+c*g*j) h4
    obtain ⟨o,ho⟩ := scalar hn (c*g*k) (Ideal.pow_mem_pow h.right 3)
    refine ⟨_,Submodule.add_mem _ (Submodule.add_mem _ (h2 a hv ht) (h2 d hy ht))
      (h2 i hy hz),l,m,n,o,?_⟩
    rw [← hu',← hv',← ht']
    linear_combination hl + hm + hn' + ho
  · intro p q hp hq
    rw [add_mul]
    exact combine hp hq

end HilbertModality.Ternary.Defect
