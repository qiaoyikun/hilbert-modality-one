import HilbertModality.SevenOrient

/-! The three adapted tables. O includes the rank-one case. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def R (A : LocalModel) (e : ℕ) (b c : ℂ) : Prop :=
  ∃ x y, Gen A x y ∧ x^2*y = 0 ∧ y^3 = algebraMap ℂ A.carrier b*x^(e-1)+algebraMap ℂ A.carrier c*x^e

def D (A : LocalModel) (e : ℕ) (d b c : ℂ) : Prop :=
  ∃ x y, Gen A x y ∧ x^3*y = 0 ∧ y^3 = algebraMap ℂ A.carrier d*x^e ∧
    x*y^2 = algebraMap ℂ A.carrier b*x^(e-1)+algebraMap ℂ A.carrier c*x^e

def O (A : LocalModel) (e : ℕ) (a q b c : ℂ) : Prop :=
  ∃ x y, Gen A x y ∧ x^2*y = algebraMap ℂ A.carrier a*y^3 ∧ x*y^3 = 0 ∧
    y^4 = algebraMap ℂ A.carrier q*x^e ∧
    x*y^2 = algebraMap ℂ A.carrier b*x^(e-1)+algebraMap ℂ A.carrier c*x^e

variable (h : Frame A e x y)
include h

theorem Frame.adjust (hd : x^2*y = φ a*y^3 + φ d*x^e) :
    ∃ z, Gen A x z ∧ x^2*z = φ a*z^3 ∧ x*z^2 = x*y^2 ∧ z^3 = y^3 ∧ z^4 = y^4 := by
  have hl := h.len
  let t := φ d*x^(e-5)
  have ht : t*x^5 = φ d*x^e := by
    unfold t
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hl]
  have hx : t*x^6 = 0 := by
    rw [pow_succ,← mul_assoc,ht,mul_assoc,← pow_succ,(h.gen.vanish h.cut).1,mul_zero]
  let z := y-t*x^3
  have hz : z^3 = y^3 := by
    unfold z
    linear_combination (-3*t*y+3*t^2*x^3)*h.zero - t^2*x^3*hx
  refine ⟨z,?_,?_,?_,hz,?_⟩
  · convert h.gen.shear (t*x^2) using 1
    unfold z
    ring
  · rw [hz]
    unfold z
    linear_combination hd - ht
  · unfold z
    linear_combination -2*t*x*h.zero + t*x*hx
  · rw [pow_succ,hz]
    unfold z
    linear_combination -t*y^2*h.zero

theorem Frame.forms : (∃ b c, R A e b c) ∨ (∃ d b c, D A e d b c) ∨
    ∃ a q b c, b = a*q ∧ O A e a q b c := by
  obtain ⟨x,y,g,hh⟩ := h.orient
  have ht : x^2*y ∈ maximal A^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow g.gen.left 2) g.gen.right
  rcases hh with hB|⟨hA,hC⟩
  · obtain ⟨b,c,hbc⟩ := g.tail hB (by linear_combination y*g.zero)
    have hk : x*y^3 = 0 := by linear_combination g.kills hB
    by_cases hv : y^3 ∈ maximal A^4
    · obtain ⟨d,hd⟩ := g.small hv hk
      exact .inr (.inl ⟨d,b,c,x,y,g.gen,g.zero,hd,hbc⟩)
    obtain ⟨a,ha⟩ := g.project (Ideal.pow_mem_pow g.gen.right _) ht
      (by rw [hk];exact Submodule.zero_mem _)
      (by rw [← mul_assoc,← pow_succ',g.zero];exact Submodule.zero_mem _) hv
    obtain ⟨d,hd⟩ := g.small ha (by linear_combination g.zero - φ a*hk)
    obtain ⟨z,hg,hz,hz2,hz3,hz4⟩ := g.adjust (a := a) (d := d) (by linear_combination hd)
    obtain ⟨q,hq⟩ := g.small (Ideal.pow_mem_pow g.gen.right 4) (by linear_combination y*hk)
    have hl := g.len
    have hb : x^2*y^2 = φ b*x^e := by
      rw [pow_two x,mul_assoc,hbc,mul_add,mul_left_comm x (φ b),← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ e),mul_left_comm x (φ c),← pow_succ',
        (g.gen.vanish g.cut).1,mul_zero,add_zero]
    have hu : φ (b-a*q)*x^e = 0 := by
      rw [map_sub,map_mul]
      linear_combination -hb - x*hz2 + z*hz + φ a*hz4 + φ a*hq
    have eq : b = a*q := by
      by_contra he
      have hn := sub_ne_zero.mpr he
      have hx := ((isUnit_iff_ne_zero.mpr hn).map φ).mul_right_eq_zero.mp hu
      apply g.top
      rw [Scalar.powers g.gen g.hp g.zero e (by omega),hx,Ideal.span_singleton_eq_bot.mpr rfl]
    exact .inr (.inr ⟨a,q,b,c,eq,x,z,hg,hz,by rw [hz3,hk],hz4.trans hq,hz2.trans hbc⟩)
  obtain ⟨d,hd⟩ := g.small hA (by linear_combination g.zero)
  obtain ⟨z,hg,hz,_,hz3,_⟩ := g.adjust (a := 0) (d := d) (by simp [hd])
  simp only [map_zero,zero_mul] at hz
  obtain ⟨b,c,he⟩ := g.tail hC (by linear_combination y*g.kills hA)
  exact .inl ⟨b,c,x,z,hg,hz,hz3.trans he⟩

end HilbertModality.Binary.Seven
