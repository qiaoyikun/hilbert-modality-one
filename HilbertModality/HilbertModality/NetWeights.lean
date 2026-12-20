import HilbertModality.NetRankOne

/-! Solving the rank-one equations, including the singular determinant. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGWeight1) "φ" => algebraMap ℂ A.carrier
variable {a b c d l m p q i j f g : ℂ}

namespace One
variable (h : One A e x y z w v p q a b c d l m i j f g)
include h

theorem first (hD : Leibniz D) : ∃ s t : ℂ,
    D p = (3*t-e*s)*p ∧ D q = (2*t-((e:ℂ)-1)*s)*q ∧ (e = 3 → s = 0 ∧ t = 0) := by
  by_cases he : e = 3
  · obtain ⟨hp,hq⟩ := h.fixed he D hD
    exact ⟨0,0,by simp [hp,hq]⟩
  have hn : (e:ℂ)-3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  let s := (2*(D p/p)-3*(D q/q))/(e-3)
  have hs : s*(e-3) = 2*(D p/p)-3*(D q/q) := div_mul_cancel₀ _ hn
  refine ⟨s,(D p/p+e*s)/3,?_,?_,by simp [he]⟩
  · linear_combination -Quartet.Tail.slope D p
  linear_combination q*hs/3 - Quartet.Tail.slope D q

theorem basic (hl : l ≠ 0 ∨ b = 0 ∧ d = 0) : Almost e p q a b c d l m := by
  have helper (D : ℂ →+ ℂ) (hD : Leibniz D) : ∃ s t u r f h i : ℂ,
      D p = (3*t-e*s)*p ∧ D q = (2*t-((e:ℂ)-1)*s)*q ∧
      D b = (s+u-h)*b+r*l ∧ D d = (t+u-h)*d+f*l ∧
      D l = (2*u-h)*l ∧ D m = (2*u-e*s)*m-l*i := by
    obtain ⟨s,t,hp,hq,_⟩ := h.first hD
    by_cases hn : l = 0
    · obtain ⟨hb,hd⟩ := hl.resolve_left (not_ne_iff.mpr hn)
      let u := (D m/m+e*s)/2
      exact ⟨s,t,u,0,0,0,0,hp,hq,by simp [hb],by simp [hd],by simp [hn],
        by unfold u;linear_combination -Quartet.Tail.slope D m⟩
    let h := -(D l/l)
    refine ⟨s,t,0,(D b-(s+0-h)*b)/l,(D d-(t+0-h)*d)/l,h,((2*0-e*s)*m-D m)/l,
      hp,hq,?_,?_,?_,?_⟩
    · rw [div_mul_cancel₀ _ hn];ring
    · rw [div_mul_cancel₀ _ hn];ring
    · unfold h;linear_combination -Quartet.Tail.slope D l
    rw [mul_div_cancel₀ _ hn];ring
  rcases h.nzPair with hn|hn
  · refine ⟨1,0,0,fun D hD ↦ ?_⟩
    obtain ⟨s,t,u,r,f,H,i,hp,hq,hb,hd,hl,hm⟩ := helper D hD
    let G := ((2*t-H)*c+2*f*d-edge e q*r*b-D c)/p
    refine ⟨D a-((s+t-H)*a+r*d+f*b-q*G),s,t,u,r,f,G,H,i,hp,hq,by ring,
      by simpa,?_,hd,hl,hm⟩
    unfold G;rw [mul_div_cancel₀ _ hn];ring
  refine ⟨0,0,1,fun D hD ↦ ?_⟩
  obtain ⟨s,t,u,r,f,H,i,hp,hq,hb,hd,hl,hm⟩ := helper D hD
  let G := ((s+t-H)*a+r*d+f*b-D a)/q
  refine ⟨D c-((2*t-H)*c+2*f*d-p*G-edge e q*r*b),s,t,u,r,f,G,H,i,hp,hq,?_,
    by simpa,by ring,hd,hl,hm⟩
  unfold G;rw [mul_div_cancel₀ _ hn];ring

theorem simple (hl : l = 0) (hd : d = 0) (hb : b ≠ 0) : Almost e p q a b c d l m := by
  subst l d
  refine ⟨0,0,1,fun D hD ↦ ?_⟩
  obtain ⟨s,t,hp,hq,_⟩ := h.first hD
  let u := (D m/m+e*s)/2
  let k := s+u-D b/b
  let F := (D a-(s+t-k)*a)/b
  refine ⟨D c-(2*t-k)*c,s,t,u,0,F,0,k,0,hp,hq,?_,?_,by ring,by simp,by simp,?_⟩
  · unfold F;rw [div_mul_cancel₀ _ hb];ring
  · simp [k,Quartet.Tail.slope]
  unfold u;linear_combination -Quartet.Tail.slope D m

theorem singular (hl : l = 0) (hd : d ≠ 0) (he : 2*d^2+edge e q*b^2 = 0) :
    Almost e p q a b c d l m := by
  subst l
  have hh : e = 3 := by
    by_contra hn
    simp [edge,hn,hd] at he
  subst e
  have ht : d*d+q*(b*b) = 0 := by
    rw [edge,if_pos rfl] at he;linear_combination he/2
  refine ⟨0,0,1,fun D hD ↦ ?_⟩
  obtain ⟨hp,hq⟩ := h.fixed rfl D hD
  have hz := congrArg D ht
  rw [map_add,hD _ _,hD q _,hD b _,hq,map_zero] at hz
  have hb : D b = D d/d*b := by
    field_simp
    apply mul_left_cancel₀ hd
    linear_combination D b*ht - b*hz/2
  let u := D m/m/2
  let k := u-D d/d
  let R := (D a+k*a)/d
  refine ⟨D c+k*c+edge 3 q*R*b,0,0,u,R,0,0,k,0,by simp [hp],by simp [hq],?_,?_,
    by ring,?_,by simp,?_⟩
  · unfold R;rw [div_mul_cancel₀ _ hd];ring
  · simp [k,hb]
  · simp [k,Quartet.Tail.slope]
  unfold u;linear_combination -Quartet.Tail.slope D m

theorem regular (hl : l = 0) (hd : d ≠ 0) (he : 2*d^2+edge e q*b^2 ≠ 0) :
    Almost e p q a b c d l m := by
  subst l
  refine ⟨0,1,0,fun D hD ↦ ?_⟩
  obtain ⟨s,t,hp,hq,_⟩ := h.first hD
  let u := (D m/m+e*s)/2
  let k := t+u-D d/d
  let R := (2*d*(D a-(s+t-k)*a)-b*(D c-(2*t-k)*c))/(2*d^2+edge e q*b^2)
  have hR : R*(2*d^2+edge e q*b^2) =
      2*d*(D a-(s+t-k)*a)-b*(D c-(2*t-k)*c) := div_mul_cancel₀ _ he
  let F := (D c-(2*t-k)*c+edge e q*R*b)/(2*d)
  have hF : F*(2*d) = D c-(2*t-k)*c+edge e q*R*b := div_mul_cancel₀ _ (by simp [hd])
  refine ⟨D b-(s+u-k)*b,s,t,u,R,F,0,k,0,hp,hq,?_,by ring,?_,?_,by simp,?_⟩
  · apply mul_left_cancel₀ hd;linear_combination -hR/2 - b*hF/2
  · linear_combination -hF
  · simp [k,Quartet.Tail.slope]
  unfold u;linear_combination -Quartet.Tail.slope D m
end One
end HilbertModality.Ternary.Net
