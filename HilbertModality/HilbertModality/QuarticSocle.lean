import HilbertModality.QuarticMove
import HilbertModality.QuarticGenerator
import HilbertModality.BinaryEndpoint

/-! Once x³y vanishes, all other quartics containing y are
multiples of x^e in the last layer. -/
noncomputable section
namespace HilbertModality.Binary.Quartic
open Module
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}

theorem socle (h : Gen A x y) (hp : maximal A^4 = Ideal.span {x^4}) (hm : x^3*y = 0)
    (hd : 4 ≤ e) (he : maximal A^e ≠ ⊥) (hr : finrank ℂ (powerSpace A e) = 1) :
    ∃ a b c, Form A e a b c := by
  have ht := Scalar.powers (d := 3) h hp hm
  have hne : x^e ≠ 0 := by
    intro hz
    exact he (by rw [ht _ hd,hz,Ideal.span_singleton_eq_bot.mpr rfl])
  have hy (v) (hv : v ∈ maximal A^4) : v*y = 0 := by
    rw [hp] at hv
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hv
    rw [ht]
    linear_combination (x*t)*hm
  have h4 : x^2*y^2 ∈ maximal A ^ 4 := by
    rw [show 4 = 2+2 by decide,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) (Ideal.pow_mem_pow h.right _)
  have h5 : x*y^3 ∈ maximal A ^ 4 := by
    rw [pow_succ' _ 3]
    exact Ideal.mul_mem_mul h.left (Ideal.pow_mem_pow h.right _)
  have top {z} (hz : z ∈ maximal A ^ 4) (hk : x*z = 0) :
      ∃ a : ℂ, z = algebraMap ℂ A.carrier a*x^e := by
    obtain ⟨a,ha⟩ := proportional hr (Ideal.pow_mem_pow h.left _) hne
      (Scalar.in_top (d := 3) h.left hd ht hne hz hk)
    exact ⟨a,ha.symm⟩
  obtain ⟨a,ha⟩ := top h4 (by linear_combination y*hm)
  obtain ⟨b,hb⟩ := top h5 (by linear_combination hy _ h4)
  obtain ⟨c,hc⟩ := top (Ideal.pow_mem_pow h.right 4) (by linear_combination hy _ h5)
  exact ⟨a,b,c,x,y,h,hm,ha,hb,hc⟩

end HilbertModality.Binary.Quartic
