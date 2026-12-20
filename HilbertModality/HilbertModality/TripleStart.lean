import HilbertModality.TripleTable
import HilbertModality.TripleCube

/-! The transverse cubic products belong to the socle. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}

theorem adapt (h : Gen A x y z) (hp : maximal A^3 = Ideal.span {x^3}) :
    ∃ y z, Gen A x y z ∧ x^2*y = 0 ∧ x^2*z = 0 := by
  obtain ⟨a,ha⟩ := Binary.Scalar.adjust (d := 2) h.left hp h.mid
  obtain ⟨b,hb⟩ := Binary.Scalar.adjust (d := 2) h.left hp h.right
  exact ⟨_,_,((((h.swap.add a).swap.flip.swap).add b).swap.flip),ha,hb⟩

theorem powers (h : Gen A x y z) (hp : maximal A^3 = Ideal.span {x^3}) :
    (hy : x^2*y = 0) → (hz : x^2*z = 0) →
    (i : ℕ) → (hi : 3 ≤ i) → maximal A^i = Ideal.span {x^i} :=
  fun _ _ ↦ Binary.Scalar.principal_powers (d := 2) h.left hp

theorem start (h : Gen A x y z) (hp : maximal A^3 = Ideal.span {x^3})
    (hy : x^2*y = 0) (hz : x^2*z = 0) (hd : 3 ≤ e) (he : maximal A^e ≠ ⊥)
    (hr : finrank ℂ (powerSpace A e) = 1) :
    ∃ a b c d u v w, Has A e a b c d u v w := by
  have ht := powers h hp hy hz
  have hne : x^e ≠ 0 := by
    intro hh
    exact he (by rw [ht e hd,hh,Ideal.span_singleton_eq_bot.mpr rfl])
  have prod (p q r : A.carrier) (hp : p ∈ maximal A) (hq : q ∈ maximal A)
      (hr : r ∈ maximal A) : p*q*r ∈ maximal A^3 := by
    rw [show maximal A^3 = maximal A * maximal A * maximal A by ring]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hp hq) hr
  have eqn {t : A.carrier} (hm : t ∈ maximal A^3) (hk : x*t = 0) :
      ∃ k : ℂ, t = algebraMap ℂ A.carrier k * x^e := by
    obtain ⟨a,ha⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hne
      (Binary.Scalar.in_top (d := 2) h.left hd ht hne hm hk)
    exact ⟨a,ha.symm⟩
  have kill {p q r : A.carrier} (hq : q ∈ maximal A) (hr : r ∈ maximal A)
      (hv : x^2*p = 0) : x*(p*q*r) = 0 := by
    have hm := prod x q r h.left hq hr
    rw [hp] at hm
    obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hm
    linear_combination p*hk + x*k*hv
  obtain ⟨a,ha⟩ := eqn (prod y y y h.mid h.mid h.mid) (kill h.mid h.mid hy)
  obtain ⟨b,hb⟩ := eqn (prod y y z h.mid h.mid h.right) (kill h.mid h.right hy)
  obtain ⟨c,hc⟩ := eqn (prod y z z h.mid h.right h.right) (kill h.right h.right hy)
  obtain ⟨d,hdd⟩ := eqn (prod z z z h.right h.right h.right) (kill h.right h.right hz)
  obtain ⟨u,hu⟩ := eqn (prod x y y h.left h.mid h.mid) (by linear_combination y*hy)
  obtain ⟨v,hv⟩ := eqn (prod x y z h.left h.mid h.right) (by linear_combination z*hy)
  obtain ⟨w,hw⟩ := eqn (prod x z z h.left h.right h.right) (by linear_combination z*hz)
  exact ⟨a,b,c,d,u,v,w,x,y,z,h,hy,hz,by linear_combination ha,by linear_combination hb,
    by linear_combination hc,by linear_combination hdd,by linear_combination hu,hv,
    by linear_combination hw⟩

end HilbertModality.Ternary
