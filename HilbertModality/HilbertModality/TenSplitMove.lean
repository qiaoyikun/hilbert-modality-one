import HilbertModality.TenSplit

/-! Shears remove the opposite-chain products when the corresponding
component of the last square is nonzero. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier
variable {n : ℕ} {c l m : ℂ} {b : ℂ}

theorem Split.swap (h : Split A n b c l m) : Split A n c b m l := by
  obtain ⟨x,y,z,h,h0,h1,h2,h3⟩ := h
  exact ⟨_,_,_,h.swap,by rw [mul_comm,h0],h2,h1,by rw [h3,add_comm]⟩

theorem keep_power (hn : maximal A^(n+3+1) = ⊥)
    {u v : A.carrier} (hu : u ∈ maximal A) (hv : v ∈ maximal A)
    (h1 : u*v ∈ maximal A^(n+3)) (h2 : v^2 ∈ maximal A^(n+3)) :
    (u+v)^(n+3) = u^(n+3) := by
  have ht : ∀ i : ℕ, (u+v)^(i+3) = u^(i+3) := by
    intro i
    induction i with
    | zero =>
      linear_combination 3*top_zero hn h1 hu + 3*top_zero hn h2 hu + top_zero hn h2 hv
    | succ i ih =>
      rw [show i+1+3 = i+3+1 by omega,pow_succ,ih,pow_succ u (i+3)]
      rw [mul_add,add_eq_left,pow_add u (i+1) 2,mul_assoc]
      linear_combination u^(i+1)*top_zero hn h1 hu
  exact ht n

set_option maxHeartbeats 600000 in
theorem Split.move (h : Split A n b c l m) (hn : maximal A^(n+3+1) = ⊥) (t : ℂ) :
    Split A n (b+t*l) c l m := by
  obtain ⟨x,y,z,h,h0,h1,h2,h3⟩ := h
  let p := x^(n+2)
  have hp : p ∈ maximal A^(n+2) := Ideal.pow_mem_pow h.left _
  have hp2 := Ideal.pow_le_pow_right (by omega : 2 ≤ n+2) hp
  have hp1 := Ideal.pow_le_self (by decide : 2 ≠ 0) hp2
  have hpz : p*z = 0 := by
    unfold p
    rw [pow_succ,mul_assoc,h1,mul_left_comm,mul_comm (x^(n+1)),
      top_zero hn (Ideal.pow_mem_pow h.mid _) (Ideal.pow_le_self (by omega : n+1 ≠ 0)
        (Ideal.pow_mem_pow h.left _)),mul_zero]
  have hpy : p*y = 0 := cross h0 (n+1)
  have hp0 : p^2 = 0 := by
    rw [pow_two]
    have hh : p*p ∈ maximal A^(n+2+2) := by rw [pow_add];exact Ideal.mul_mem_mul hp hp2
    rw [show n+2+2 = n+3+1 by omega,hn] at hh
    exact hh
  let X := x+φ t*z
  let Y := y+(-(φ t*φ c))*p
  let Z := z+(-(φ t*φ m))*p
  have hg : Gen A X Y Z := by
    have h' := (h.flip.add (φ t)).flip
    have h'' := (perturb hn h'.swap (Ideal.mul_mem_left _ (-(φ t*φ c)) hp2)).swap
    exact (perturb hn h''.flip.swap (Ideal.mul_mem_left _ (-(φ t*φ m)) hp2)).swap.flip
  have hs : X^(n+3) = x^(n+3) := by
    apply keep_power hn h.left (Ideal.mul_mem_left _ _ h.right)
    · rw [mul_left_comm,h1]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid _))
    rw [mul_pow,h3]
    exact Ideal.mul_mem_left _ _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.left _))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid _)))
  have ht : Y^(n+3) = y^(n+3) := by
    apply keep_power hn h.mid (Ideal.mul_mem_left _ _ hp1)
    · rw [mul_left_comm,mul_comm y,hpy,mul_zero];exact Submodule.zero_mem _
    rw [mul_pow,hp0,mul_zero];exact Submodule.zero_mem _
  refine ⟨X,Y,Z,hg,?_,?_,?_,?_⟩
  · unfold X Y
    rw [pow_succ x (n+2)] at h2
    change y*z = φ c*(p*x) at h2
    linear_combination h0 + φ t*h2 - (φ t)^2*φ c*hpz
  · rw [ht,map_add,map_mul]
    unfold X Z
    rw [pow_succ x (n+2)] at h3
    change z^2 = φ m*(p*x)+_ at h3
    linear_combination h1 + φ t*h3 - (φ t)^2*φ m*hpz
  · rw [hs]
    unfold Y Z
    linear_combination h2 - φ t*φ c*hpz - φ t*φ m*hpy + (φ t)^2*φ c*φ m*hp0
  · rw [hs,ht]
    unfold Z
    linear_combination h3 - 2*φ t*φ m*hpz + (φ t*φ m)^2*hp0

end HilbertModality.Ternary.Ten
