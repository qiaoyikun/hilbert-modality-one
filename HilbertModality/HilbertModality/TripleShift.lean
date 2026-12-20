import HilbertModality.TripleTable

/-! Translate x along y, then restore x²y = x²z = 0.
The corrections in degree e-2 leave the seven cubic products unchanged. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
variable {a b c d u v w : ℂ}

private theorem top_mul (hn : maximal A^(e+1) = ⊥)
    (hx : x ∈ maximal A) (hy : y ∈ maximal A) : x^e*y = 0 := by
  have h : x^e*y ∈ maximal A^(e+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx e) hy
  rwa [hn,Ideal.mem_bot] at h

private theorem change (hn : maximal A^(e+1) = ⊥) (he : 4 ≤ e)
    (h : Gen A x y z) {l m : A.carrier} (hy : x^2*y = l*x^e) (hz : x^2*z = m*x^e)
    (ha : y^3 = algebraMap ℂ A.carrier a * x^e)
    (hb : y^2*z = algebraMap ℂ A.carrier b * x^e)
    (hc : y*z^2 = algebraMap ℂ A.carrier c * x^e)
    (hd : z^3 = algebraMap ℂ A.carrier d * x^e)
    (hu : x*y^2 = algebraMap ℂ A.carrier u * x^e)
    (hv : x*y*z = algebraMap ℂ A.carrier v * x^e)
    (hw : x*z^2 = algebraMap ℂ A.carrier w * x^e) : Has A e a b c d u v w := by
  let Q := x^(e-2)
  let Y := y + (-l*x^(e-3))*x
  let Z := z + (-m*x^(e-3))*x
  have hY : Y = y-l*Q := by
    unfold Y Q
    rw [mul_assoc,← pow_succ,show e-3+1=e-2 by omega]
    ring
  have hZ : Z = z-m*Q := by
    unfold Z Q
    rw [mul_assoc,← pow_succ,show e-3+1=e-2 by omega]
    ring
  have hg : Gen A x Y Z :=
    ((((h.swap.add (-l*x^(e-3))).swap.flip.swap).add (-m*x^(e-3))).swap.flip)
  have eq : x^2*Q = x^e := by unfold Q; rw [← pow_add,show 2+(e-2)=e by omega]
  have kill {p t j : A.carrier} (hp : x^2*p = j*x^e) (ht : t ∈ maximal A) :
      Q*p*t = 0 := by
    unfold Q
    rw [show e-2=e-4+2 by omega,pow_add,mul_assoc _ _ p,hp,mul_assoc _ _ t,
      mul_assoc j,top_mul hn h.left ht,mul_zero,mul_zero]
  have same {p r t i j f g : A.carrier} (hp : x^2*p = i*x^e) (hr : x^2*r = j*x^e)
      (ht : t ∈ maximal A) : (p-f*Q)*(r-g*Q)*t = p*r*t := by
    linear_combination -f * kill hr ht - g * kill hp ht + f*g*kill (j := 1)
      (p := Q) (by rw [eq,one_mul]) ht
  refine ⟨x,Y,Z,hg,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hY,mul_sub,mul_left_comm (x^2),eq,hy,sub_self]
  · rw [hZ,mul_sub,mul_left_comm (x^2),eq,hz,sub_self]
  · rw [pow_succ,pow_two,mul_assoc,← mul_assoc]
    conv_lhs => lhs; rw [hY]
    rw [same hy hy hg.mid,hY]
    linear_combination ha - l*kill hy h.mid
  · rw [pow_two,hY,same hy hy hg.right,hZ]
    linear_combination hb - m*kill hy h.mid
  · rw [mul_comm,pow_two,hZ,same hz hz hg.mid,hY]
    linear_combination hc - l*kill hz h.right
  · rw [pow_succ,pow_two]
    conv_lhs => lhs; rw [hZ]
    rw [same hz hz hg.right,hZ]
    linear_combination hd - m*kill hz h.right
  · rw [mul_comm,pow_two,hY,same hy hy h.left]
    linear_combination hu
  · rw [mul_assoc,mul_comm,hY,hZ,same hy hz h.left]
    linear_combination hv
  · rw [mul_comm,pow_two,hZ,same hz hz h.left]
    linear_combination hw

theorem Has.shift (h : Has A e a b c d u v w) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (t : ℂ) : Has A e a b c d (u+t*a) (v+t*b) (w+t*c) := by
  obtain ⟨x,y,z,h⟩ := h
  let φ := algebraMap ℂ A.carrier
  let X := x + φ t*y
  have hg : Gen A X y z := h.gen.add (φ t)
  have hy : X^2*y = (2*φ t*φ u + φ t^2*φ a)*x^e := by
    unfold X
    linear_combination h.xy + 2*φ t*h.xyy + φ t^2*h.yyy
  have hz : X^2*z = (2*φ t*φ v + φ t^2*φ b)*x^e := by
    unfold X
    linear_combination h.xz + 2*φ t*h.xyz + φ t^2*h.yyz
  have h4 : X^4 = x^4 := by
    have h1 : X^3*y = 0 := by
      rw [pow_succ',mul_assoc,hy,mul_left_comm,mul_comm X,top_mul hn h.gen.left hg.left,
        mul_zero]
    have h2 : X^2*y*x = 0 := by rw [hy,mul_assoc,top_mul hn h.gen.left h.gen.left,mul_zero]
    unfold X at h1 h2 ⊢
    linear_combination φ t*h1 + φ t*h2 + (2*φ t*x + φ t^2*y)*h.xy
  have hpow (i) (hi : 4 ≤ i) : X^i = x^i := by
    induction i,hi using Nat.le_induction with
    | base => exact h4
    | succ i hi ih =>
      rw [pow_succ,ih,pow_succ]
      have hh : x^i*y = 0 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
        rw [pow_add,mul_assoc,h.xy,mul_zero]
      unfold X
      rw [mul_add,mul_left_comm (x^i) (φ t),hh,mul_zero,add_zero]
  apply change hn he hg (l := 2*φ t*φ u + φ t^2*φ a) (m := 2*φ t*φ v + φ t^2*φ b)
  · rw [hpow e he];exact hy
  · rw [hpow e he];exact hz
  · rw [hpow e he];exact h.yyy
  · rw [hpow e he];exact h.yyz
  · rw [hpow e he];exact h.yzz
  · rw [hpow e he];exact h.zzz
  · rw [hpow e he,map_add,map_mul];unfold X;linear_combination h.xyy + φ t*h.yyy
  · rw [hpow e he,map_add,map_mul];unfold X;linear_combination h.xyz + φ t*h.yyz
  · rw [hpow e he,map_add,map_mul];unfold X;linear_combination h.xzz + φ t*h.yzz

end HilbertModality.Ternary
