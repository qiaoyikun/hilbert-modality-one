import HilbertModality.TwoDirection

/-! Completing the square when x kills the transverse generators.
After the first step the tangent of the second generator is preserved up to scale. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

theorem silent (h : Binary.Direction A x) (hx : x*z = 0) {p : A.carrier}
    (hp : p ∈ maximal A^2) : p*z = 0 := by
  rw [show maximal A^2 = _ from h] at hp
  obtain ⟨v,_,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
  linear_combination v*hx

theorem unit_inverse_sqrt (hn : maximal A^(e+1) = ⊥) {u : A.carrier} (hu : IsUnit u) :
    ∃ d, IsUnit d ∧ d^2*u = 1 := by
  obtain ⟨r,hr,hr'⟩ := Binary.unit_root hn hu
  obtain ⟨d,hd⟩ := hr.exists_right_inv
  exact ⟨d,isUnit_of_mul_eq_one d r (by rw [mul_comm,hd]),
    by rw [← hr',← mul_pow,mul_comm d r,hd,one_pow]⟩

/-- Completing the square only uses the generators visible after multiplication
by x. The predicate P records which choices of the second generator are allowed. -/
structure SquareMoves (A : LocalModel) (x : A.carrier) (P : A.carrier → Prop) : Prop where
  left : x ∈ maximal A
  mid : ∀ {v}, P v → v ∈ maximal A
  add : ∀ {v}, P v → ∀ t, P (v+t*x)
  scale : ∀ {v d}, P v → IsUnit d → P (d*v)
  write : ∀ {v p}, P v → p ∈ maximal A → ∃ a b, x*p = x*(a*x+b*v)

namespace SquareMoves
variable {P : A.carrier → Prop} (M : SquareMoves A x P)
include M

theorem step (h : P y) (j : ℕ)
    {p : A.carrier} (hp : p ∈ maximal A) (he : x^(j+1)*p = y^2) :
    ∃ t u, x^(j+2)*u = (y-t*x^(j+1))^2 := by
  obtain ⟨a,b,hab⟩ := M.write h hp
  obtain ⟨d,hd⟩ := (Binary.unit_two A).exists_right_inv
  let t := b*d
  have ht : b = 2*t := by unfold t; linear_combination -b*hd
  refine ⟨t,a+t^2*x^j,?_⟩
  rw [ht] at hab
  simp only [pow_succ] at he ⊢
  linear_combination he - x^j*hab

theorem high (hn : maximal A^(e+1) = ⊥) (h : P y)
    (hd : 3 ≤ e) (dir : Binary.Direction A x) (hy : y^2 ∈ maximal A^3) :
    ∃ (Y : A.carrier) (p : ℕ) (a : ℂ), P Y ∧ 3 ≤ p ∧ p ≤ e+1 ∧ Y^2 = x^p ∧
      a ≠ 0 ∧ Y - φ a*y ∈ maximal A^2 := by
  have hu : x^(e+1) = 0 := by
    simpa only [hn, Ideal.mem_bot] using Ideal.pow_mem_pow M.left (e+1)
  have aux (j : ℕ) (hle : j ≤ e) (hj : 1 ≤ j) {v u : A.carrier}
      (hg : P v) (hv : v-y ∈ maximal A^2) (hm : u ∈ maximal A)
      (he : x^(j+1)*u = v^2) :
      ∃ (Y : A.carrier) (p : ℕ) (a : ℂ), P Y ∧ 3 ≤ p ∧ p ≤ e+1 ∧ Y^2 = x^p ∧
        a ≠ 0 ∧ Y - φ a*y ∈ maximal A^2 := by
    induction hle using Nat.decreasingInduction generalizing v u with
    | self =>
      exact ⟨v,e+1,1,hg,by omega,le_rfl,by rw [← he,hu,zero_mul],one_ne_zero,by simpa using hv⟩
    | of_succ j hj' ih =>
      obtain ⟨t,w,hw⟩ := M.step hg j hm he
      have hh : P (v-t*x^(j+1)) := by
        convert M.add hg (-t*x^j) using 1
        rw [pow_succ];ring
      have ht : v-t*x^(j+1)-y ∈ maximal A^2 := by
        rw [sub_right_comm]
        exact Submodule.sub_mem _ hv (Ideal.mul_mem_left _ _
          (Ideal.pow_le_pow_right (by omega : 2 ≤ j+1) (Ideal.pow_mem_pow M.left _)))
      by_cases hwu : IsUnit w
      · obtain ⟨d,hd',he'⟩ := unit_inverse_sqrt hn hwu
        obtain ⟨a,ha⟩ := A.sub_scalar_mem d
        refine ⟨_,j+2,a,M.scale hh hd',by omega,by omega,?_,?_,?_⟩
        · rw [mul_pow,← hw,mul_left_comm,he',mul_one]
        · intro h0
          exact (show d ∈ maximal A by simpa [h0] using ha) hd'
        rw [pow_two] at ht ⊢
        convert Submodule.add_mem _ (Ideal.mul_mem_left _ d ht) (Ideal.mul_mem_mul ha (M.mid h))
          using 1
        ring
      exact ih (by omega) hh ht hwu hw
  rw [dir.powers 2] at hy
  obtain ⟨p,hp,he⟩ := Ideal.mem_span_singleton_mul.mp hy
  exact aux 1 (by omega) le_rfl h (by simp) hp he

theorem first (hn : maximal A^(e+1) = ⊥) (h : P y)
    (dir : Binary.Direction A x) : ∃ y, P y ∧ (y^2 = x^2 ∨ y^2 ∈ maximal A^3) := by
  have hy := Ideal.pow_mem_pow (M.mid h) 2
  rw [show maximal A^2 = _ from dir] at hy
  obtain ⟨p,hp,he⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨t,u,hu⟩ := M.step h 0 hp (by simpa using he)
  have hg : P (y-t*x) := by simpa [sub_eq_add_neg] using M.add h (-t)
  simp only [zero_add,pow_one] at hu
  by_cases hi : IsUnit u
  · obtain ⟨d,hd,he⟩ := unit_inverse_sqrt hn hi
    exact ⟨_,M.scale hg hd,.inl (by rw [mul_pow,← hu,mul_left_comm,he,mul_one])⟩
  exact ⟨_,hg,.inr (by
    rw [← hu,pow_succ _ 2]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow M.left 2) (show u ∈ maximal A from hi))⟩

end SquareMoves

theorem Gen.squareMoves (h : Gen A x y z) (hx : x*z = 0) :
    SquareMoves A x (fun v ↦ Gen A x v z) where
  left := h.left
  mid hv := hv.mid
  add hv t := (hv.swap.add t).swap
  scale hv hd := (hv.swap.scale hd).swap
  write hv hp := by
    obtain ⟨a,b,c,rfl⟩ := hv.write _ hp
    exact ⟨a,b,by linear_combination c*hx⟩

theorem square_step (h : Gen A x y z) (hx : x*z = 0) (j : ℕ)
    {p : A.carrier} (hp : p ∈ maximal A) (he : x^(j+1)*p = y^2) :
    ∃ t u, x^(j+2)*u = (y-t*x^(j+1))^2 :=
  (h.squareMoves hx).step h j hp he

theorem high_square (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z) (hx : x*z = 0)
    (hd : 3 ≤ e) (dir : Binary.Direction A x) (hy : y^2 ∈ maximal A^3) :
    ∃ (Y : A.carrier) (p : ℕ) (a : ℂ), Gen A x Y z ∧ 3 ≤ p ∧ p ≤ e+1 ∧ Y^2 = x^p ∧
      a ≠ 0 ∧ Y - φ a*y ∈ maximal A^2 :=
  (h.squareMoves hx).high hn h hd dir hy

theorem square_cases (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z) (hx : x*z = 0)
    (dir : Binary.Direction A x) : ∃ y, Gen A x y z ∧ (y^2 = x^2 ∨ y^2 ∈ maximal A^3) :=
  (h.squareMoves hx).first hn h dir

end HilbertModality.Ternary
