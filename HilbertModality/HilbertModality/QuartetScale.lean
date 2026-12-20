import HilbertModality.QuartetForms

/-! The four diagonal changes of generators. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n : ℕ}
local notation (name := phiQScale) "φ" => algebraMap ℂ A.carrier
variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten

def leftWeight (s : Bool) (n : ℕ) (r t : ℂ) : ℂ :=
  if s then t^(n+3) else r^(n+2)*t

def midWeight (s : Bool) (r t : ℂ) : ℂ := if s then r else t

theorem outScale (X R : A.carrier) {U V P a' l' : ℂ}
    (ha : P*a = U*a') (hl : P*l = V*l') :
    φ P*out X R a l = out (φ U*X) (φ V*R) a' l' := by
  unfold out
  rw [mul_add,← mul_assoc,← mul_assoc (φ P) (φ l),← map_mul,← map_mul,ha,hl,map_mul,map_mul]
  ring

theorem Mixed.scale {X R : A.carrier} {r t p D I : ℂ} (hr : r ≠ 0) (ht : t ≠ 0)
    (hd : p*t*d = r^(n+3)*D) (hi : p*midWeight s r t*i = leftWeight s n r t*I)
    (hz : Mixed s x y z X R d i) : Mixed s (φ r*x) (φ t*y) (φ p*z)
      (φ (r^(n+3))*X) (φ (leftWeight s n r t)*R) D I := by
  obtain ⟨v,u,h1,h2⟩ := hz
  have hn : leftWeight s n r t ≠ 0 := by
    cases s
    · exact mul_ne_zero (pow_ne_zero _ hr) ht
    exact pow_ne_zero _ ht
  let V := p*v/r^(n+2)
  refine ⟨V,p*(if s then t else r)*u/leftWeight s n r t,?_,?_⟩
  · rw [mul_mul_mul_comm,mul_comm (φ r) (φ p),← map_mul,h1]
    apply outScale
    · unfold V
      rw [pow_succ];field_simp;ring
    · cases s
      · exact (mul_div_cancel₀ _ hn).symm
      exact hi
  rw [mul_mul_mul_comm,mul_comm (φ t) (φ p),← map_mul,h2]
  apply outScale X R hd
  cases s
  · change p*t*(i+v) = r^(n+2)*t*(I+V)
    change p*t*i = r^(n+2)*t*I at hi
    rw [mul_add,mul_add,hi]
    congr 1
    unfold V
    field_simp;ring
  exact (mul_div_cancel₀ _ hn).symm

theorem Gen.dilate (g : Gen A x y z w) {r t p q : ℂ}
    (hr : r ≠ 0) (ht : t ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    Gen A (φ r*x) (φ t*y) (φ p*z) (φ q*w) := by
  have unit {a : ℂ} (ha : a ≠ 0) := (isUnit_iff_ne_zero.mpr ha).map φ
  have h := ((g.scale (unit hr)).swap.scale (unit ht)).swap
  have k := (h.flip.swap.scale (unit hp)).swap.flip
  exact (k.rev.flip.swap.scale (unit hq)).swap.flip.rev

theorem Realize.scale (H : Realize A s n a b c l m h d f i j)
    {r t p q a' b' c' l' m' h' d' f' i' j' : ℂ}
    (hr : r ≠ 0) (ht : t ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : p^2*a=r^(n+3)*a') (hb : p*q*b=r^(n+3)*b') (hc : q^2*c=r^(n+3)*c')
    (hl : p^2*l=leftWeight s n r t*l') (hm : p*q*m=leftWeight s n r t*m')
    (hh : q^2*h=leftWeight s n r t*h')
    (hd : p*t*d=r^(n+3)*d') (hf : q*t*f=r^(n+3)*f')
    (hi : p*midWeight s r t*i=leftWeight s n r t*i')
    (hj : q*midWeight s r t*j=leftWeight s n r t*j') :
    Realize A s n a' b' c' l' m' h' d' f' i' j' := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  have hs : top s n (φ r*x) (φ t*y) = φ (leftWeight s n r t)*top s n x y := by
    cases s <;> simp only [top,leftWeight,Bool.false_eq_true,if_false,if_true,
      map_mul,map_pow,mul_pow]
    ring
  have he : (φ r*x)^(n+3) = φ (r^(n+3))*x^(n+3) := by rw [mul_pow,map_pow]
  refine ⟨_,_,_,_,⟨g.gen.dilate hr ht hp hq,g.cut,?_⟩,?_⟩
  · have rel := g.cond
    cases s
    · change (φ t*y)^2 ∈ maximal A^3
      rw [mul_pow];exact Ideal.mul_mem_left _ _ rel
    change (φ r*x)*(φ t*y) ∈ maximal A^(n+3)
    rw [mul_mul_mul_comm];exact Ideal.mul_mem_left _ _ rel
  rw [he,hs]
  refine ⟨?_,?_,?_,h4.scale hr ht hd hi,h5.scale hr ht hf hj⟩
  · rw [mul_pow,← map_pow,h1,outScale _ _ ha hl]
  · rw [mul_mul_mul_comm,← map_mul,h2,outScale _ _ hb hm]
  rw [mul_pow,← map_pow,h3,outScale _ _ hc hh]
end HilbertModality.Quartet
