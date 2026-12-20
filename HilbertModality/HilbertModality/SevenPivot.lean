import HilbertModality.TwoWeights

/-! Triangular reduction of the surviving mixed cubic. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

structure Frame (A : LocalModel) (e : ℕ) (x y : A.carrier) : Prop where
  gen : Gen A x y
  cut : maximal A^(e+1) = ⊥
  len : 5 ≤ e
  pair : layerRank A 3 = 2
  line : layerRank A 4 = 1
  last : finrank ℂ (powerSpace A e) = 1
  hp : maximal A^4 = Ideal.span {x^4}
  zero : x^3*y = 0
  live : x^4 ∉ maximal A^5
  top : maximal A^e ≠ ⊥

variable (h : Frame A e x y)
include h

theorem Frame.small {v : A.carrier} (hv : v ∈ maximal A^4) (hk : x*v = 0) :
    ∃ a : ℂ, v = φ a*x^e := by
  have hd := h.len
  have ht := Scalar.powers (d := 3) h.gen h.hp h.zero
  have hx : x^e ≠ 0 := by
    intro hz
    exact h.top (by rw [ht e (by omega),hz,Ideal.span_singleton_eq_bot.mpr rfl])
  obtain ⟨a,ha⟩ := proportional h.last (Ideal.pow_mem_pow h.gen.left _) hx
    (Scalar.in_top (d := 3) h.gen.left (by omega) ht hx hv hk)
  exact ⟨a,ha.symm⟩

theorem Frame.kills {v : A.carrier} (hv : v ∈ maximal A^4) : v*y = 0 := by
  rw [h.hp] at hv
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hv
  linear_combination x*u*h.zero

theorem Frame.four : x^2*y^2 ∈ maximal A^5 ∧ x*y^3 ∈ maximal A^5 ∧ y^4 ∈ maximal A^5 := by
  have hp : x^2*y^2 ∈ maximal A^4 := by
    rw [show 4 = 2+2 by decide,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) (Ideal.pow_mem_pow h.gen.right _)
  have hq : x*y^3 ∈ maximal A^4 := by
    rw [pow_succ' _ 3]
    exact Ideal.mul_mem_mul h.gen.left (Ideal.pow_mem_pow h.gen.right _)
  obtain ⟨a,ha⟩ := h.small hp (by linear_combination y*h.zero)
  obtain ⟨b,hb⟩ := h.small hq (by linear_combination h.kills hp)
  obtain ⟨c,hc⟩ := h.small (Ideal.pow_mem_pow h.gen.right 4) (by linear_combination h.kills hq)
  have hm := Ideal.pow_le_pow_right h.len (Ideal.pow_mem_pow h.gen.left e)
  rw [ha,hb,hc]
  exact ⟨Ideal.mul_mem_left _ _ hm,Ideal.mul_mem_left _ _ hm,Ideal.mul_mem_left _ _ hm⟩

theorem Frame.project {u v : A.carrier} (hu : u ∈ maximal A^3) (hv : v ∈ maximal A^3)
    (hux : x*u ∈ maximal A^5) (hvx : x*v ∈ maximal A^5) (hn : u ∉ maximal A^4) :
    ∃ a : ℂ, v - φ a*u ∈ maximal A^4 := by
  have drop {p : A.carrier} {a : ℂ} (hm : x*p ∈ maximal A^5)
      (he : p - φ a*x^3 ∈ maximal A^4) : p ∈ maximal A^4 := by
    by_cases ha : a = 0
    · simpa [ha] using he
    have hh : x*(p - φ a*x^3) ∈ maximal A^5 := by
      rw [pow_succ' _ 4]
      exact Ideal.mul_mem_mul h.gen.left he
    exfalso
    obtain ⟨t,ht⟩ := ((isUnit_iff_ne_zero.mpr ha).map φ).exists_right_inv
    apply h.live
    have hv := Ideal.mul_mem_left _ t ((maximal A^5).sub_mem hm hh)
    rwa [show t*(x*p-x*(p-φ a*x^3)) = x^4 by linear_combination x^4*ht] at hv
  obtain ⟨a,b,hab⟩ := plane h.pair (Ideal.pow_mem_pow h.gen.left _) hu
    (fun hz ↦ h.live (by rw [pow_succ _ 3,pow_succ _ 4];exact Ideal.mul_mem_mul hz h.gen.left))
    (fun _ he ↦ hn (drop hux he)) hv
  refine ⟨a,drop (a := b) ?_ (by rwa [sub_sub])⟩
  rw [mul_sub,mul_left_comm x]
  exact Submodule.sub_mem _ hvx (Ideal.mul_mem_left _ _ hux)

theorem Frame.move (t : A.carrier) :
    ∃ z u, Frame A e (x+t*y) z ∧ z = y - u*(x+t*y)^2 := by
  let X := x+t*y
  have hg : Gen A X y := by simpa [X] using (h.gen.swap.shear (-t)).swap
  obtain ⟨ha,hb,hc⟩ := h.four
  let J := maximal A^5
  have hd : x^3*y ∈ J := by rw [h.zero];exact J.zero_mem
  have H : ∀ a b c d : A.carrier,
      a*(x^3*y)+b*(x^2*y^2)+c*(x*y^3)+d*y^4 ∈ J :=
    fun _ _ _ _ ↦ J.add_mem (J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ hd)
      (Ideal.mul_mem_left _ _ ha)) (Ideal.mul_mem_left _ _ hb)) (Ideal.mul_mem_left _ _ hc)
  have hx : X^4 ∉ J := by
    intro hh
    apply h.live
    have hm := J.sub_mem hh (H (4*t) (6*t^2) (4*t^3) (t^4))
    convert hm using 1
    unfold X
    ring
  have hp := Scalar.principal (d := 3) hg.left h.cut h.line hx
  have hh : X^3*y ∈ J := by
    convert H 1 (3*t) (3*t^2) (t^3) using 1
    unfold X
    ring
  have h5 : J = Ideal.span {X^5} := by
    obtain ⟨w,hw,hk⟩ := Scalar.shear (d := 3) hg hp
    exact Scalar.powers hw hp hk 5 (by decide)
  rw [h5] at hh
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hh
  refine ⟨y-u*X^2,u,⟨?_,h.cut,h.len,h.pair,h.line,h.last,hp,?_,hx,h.top⟩,rfl⟩
  · convert hg.shear (u*X) using 1
    ring
  · linear_combination hu

end HilbertModality.Binary.Seven
