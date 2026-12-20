import HilbertModality.BinaryFinite

/-! The affine change on the three quartic coefficients. A higher order
correction to y restores the first relation and preserves the other three. -/
noncomputable section
namespace HilbertModality.Binary.Quartic
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c : ℂ}

def Form (A : LocalModel) (e : ℕ) (a b c : ℂ) : Prop :=
  ∃ x y, Gen A x y ∧ x^3*y = 0 ∧ x^2*y^2 = algebraMap ℂ A.carrier a*x^e ∧
    x*y^3 = algebraMap ℂ A.carrier b*x^e ∧ y^4 = algebraMap ℂ A.carrier c*x^e

private theorem fix (hn : maximal A^(e+1) = ⊥) (hd : 5 ≤ e)
    (h : Gen A x y) {t : A.carrier} (ht : x^3*y = t*x^e)
    (ha : x^2*y^2 = algebraMap ℂ A.carrier a*x^e)
    (hb : x*y^3 = algebraMap ℂ A.carrier b*x^e)
    (hc : y^4 = algebraMap ℂ A.carrier c*x^e) : Form A e a b c := by
  have hz : x^e*x = 0 := by rw [← pow_succ];exact (h.vanish hn).1
  let q := t*x^(e-5)
  have hq : q*x^5 = t*x^e := by
    unfold q
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd]
  have h6 : q*x^6 = 0 := by rw [pow_succ,← mul_assoc,hq,mul_assoc,hz,mul_zero]
  have h4 : x^4*y = 0 := by rw [pow_succ,mul_right_comm,ht,mul_assoc,hz,mul_zero]
  have h3 : x^3*y^2 = 0 := by rw [pow_succ,mul_right_comm,ha,mul_assoc,hz,mul_zero]
  have h2 : x^2*y^3 = 0 := by rw [pow_succ x 1,pow_one,mul_right_comm,hb,mul_assoc,hz,mul_zero]
  refine ⟨_,_,h.shear (q*x),?_,?_,?_,?_⟩
  · linear_combination ht - hq
  · linear_combination ha - 2*q*h4 + q*h6
  · linear_combination hb - 3*q*h3 + 3*q^2*x*h4 - q^2*x*h6
  · linear_combination hc - 4*q*h2 + 6*q^2*x*h3 - 4*q^3*x^2*h4 + q^3*x^2*h6

theorem Form.move (hf : Form A e a b c) (hn : maximal A^(e+1) = ⊥) (hd : 5 ≤ e)
    (u : ℂ) : Form A e (a+2*u*b+u^2*c) (b+u*c) c := by
  obtain ⟨x,y,h,hm,ha,hb,hc⟩ := hf
  let φ := algebraMap ℂ A.carrier
  let t := φ u
  have hg : Gen A (x+t*y) y := by simpa using (h.swap.shear (-t)).swap
  obtain ⟨hx,hy⟩ := h.vanish hn
  have hz : x^2*y^3 = 0 := by
    rw [pow_succ y 2,← mul_assoc,ha,mul_assoc,hy,mul_zero]
  have hz' : x*y^4 = 0 := by rw [pow_succ y 3,← mul_assoc,hb,mul_assoc,hy,mul_zero]
  have hz'' : y^5 = 0 := by rw [pow_succ,hc,mul_assoc,hy,mul_zero]
  have heq (n) (hn : 5 ≤ n) : (x+t*y)^n = x^n := by
    induction n,hn using Nat.le_induction with
    | base =>
      linear_combination (5*x*t+10*t^2*y)*hm + 10*t^3*hz + 5*t^4*hz' + t^5*hz''
    | succ i hi ih =>
      rw [pow_succ,pow_succ x]
      have hiy : x^i*y = 0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ i)
        rw [pow_add,mul_assoc,hm,mul_zero]
      rw [ih,mul_add,← mul_assoc,mul_right_comm _ t,hiy,zero_mul,add_zero]
  have hep := heq e hd
  apply fix hn hd hg (t := 3*t*φ a+3*t^2*φ b+t^3*φ c)
  · rw [hep]
    unfold φ
    linear_combination hm + 3*t*ha + 3*t^2*hb + t^3*hc
  · rw [hep]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    unfold t φ
    linear_combination ha + 2*algebraMap ℂ A.carrier u*hb + (algebraMap ℂ A.carrier u)^2*hc
  · rw [hep,map_add,map_mul]
    unfold t φ
    linear_combination hb + algebraMap ℂ A.carrier u*hc
  · rw [hep,hc]

end HilbertModality.Binary.Quartic
