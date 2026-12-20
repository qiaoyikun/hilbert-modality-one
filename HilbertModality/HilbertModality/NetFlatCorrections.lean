import HilbertModality.NetFlatWeights

/-! Use the common scaling to remove another terminal coefficient. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGCan) "φ" => algebraMap ℂ A.carrier

variable {a b c d i j p q m n' : ℂ}

variable {s₀ t u : ℂ}
open Quartet.Tail (slope)

def TopRules (p q i j : ℂ) :=
  (p ≠ 0 ∧ q = 0) ∨ (q ≠ 0 ∧ p = 0) ∨ (p = 0 ∧ q = 0 ∧ (i = 0 ∨ j = 0))

def Allow (a b c d p q m n i j : ℂ) (e : ℕ) (D : ℂ →+ ℂ) (s t u : ℂ) :=
  ∃ K L R H B J : ℂ, Lead a b c d p q m n D s t u K L R H B ∧
    D i = (2*t-e*s)*i-p*J ∧ D j = (t+u-e*s)*j-q*J

theorem Can.allow (h : Can a b c d p q m n') (hr : TopRules p q i j)
    (he : 3 ≤ e) (hD : Leibniz D) : ∃ s t u, Allow a b c d p q m n' i j e D s t u := by
  obtain ⟨s,t,u,K,L,R,H,B,h⟩ := h D hD
  have hn : 2-(e:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 ≠ e))
  have ctrl (v w : ℂ) : ∃ z, D v = (w+(2-e)*z)*v := by
    refine ⟨(D v/v-w)/(2-e),?_⟩
    rw [mul_div_cancel₀ _ hn]
    linear_combination -Quartet.Tail.slope D v
  obtain ⟨x,hx⟩ := ctrl i (2*t-e*s)
  obtain ⟨y,hy⟩ := ctrl j (t+u-e*s)
  rcases hr with ⟨hp,rfl⟩|⟨hq,rfl⟩|⟨rfl,rfl,hi|hj⟩
  · refine ⟨_,_,_,_,_,_,_,_,((2*(t+y)-e*(s+y))*i-D i)/p,h.shift y,?_,?_⟩
    · rw [mul_div_cancel₀ _ hp];ring
    linear_combination hy
  · refine ⟨_,_,_,_,_,_,_,_,((t+x+(u+x)-e*(s+x))*j-D j)/q,h.shift x,?_,?_⟩
    · linear_combination hx
    rw [mul_div_cancel₀ _ hq];ring
  · exact ⟨_,_,_,_,_,_,_,_,0,h.shift y,by simp [hi],by linear_combination hy⟩
  exact ⟨_,_,_,_,_,_,_,_,0,h.shift x,by linear_combination hx,by simp [hj]⟩

theorem Allow.add {E : ℂ →+ ℂ} {s' t' u' : ℂ}
    (h : Allow a b c d p q m n' i j e D s₀ t u)
    (h' : Allow a b c d p q m n' i j e E s' t' u') (x y : ℂ) :
    Allow a b c d p q m n' i j e (x • D+y • E) (x*s₀+y*s') (x*t+y*t') (x*u+y*u') := by
  obtain ⟨K,L,R,H,B,J,h,hi,hj⟩ := h
  obtain ⟨K',L',R',H',B',J',h',hi',hj'⟩ := h'
  refine ⟨_,_,_,_,_,x*J+y*J',h.linear h' x y,?_,?_⟩ <;>
    simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  · linear_combination x*hi+y*hi'
  linear_combination x*hj+y*hj'

end HilbertModality.Ternary.Net
