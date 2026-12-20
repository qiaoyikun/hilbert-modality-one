import HilbertModality.BinaryShortCubic

/-! Infinitesimal changes of binary generators through degree four. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {D : ℂ →+ ℂ} {a b c d : ℂ}
local notation (name := phiBGLead) "φ" => algebraMap ℂ A.carrier

namespace ShortPair
open Pivot
variable {u v : ℂ}

def Lead (a b c : ℂ) (D : ℂ →+ ℂ) (G H : ℂ) : Prop :=
  D a = H*a+(c-2*a^2-9*b)*G ∧ D b = 2*H*b+2*a*b*G ∧ D c = 2*H*c-2*a*(c+6*b)*G

theorem Form.rescale (h : Form A x y a b c (a*b) u v) (ha : HasHilbert A [1,2,3,2,1])
    (hx : x^4 ≠ 0) (G H : Constraint)
    (hh : ∀ D, Leibniz D → Lead a b c D (G D) (H D)) : OneDirection A := by
  by_cases hu : u = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := hu
    apply oneParameter 0
    intro D hD _
    obtain ⟨h₁,h₂,h₃⟩ := hh D hD
    exact h.high ha hx hD 0 _ _ 0 0 0 h₁ h₂ h₃ (by simp) (by simp)
  apply twoRates ((2*u) • H + (v-2*a*u) • G - atRate u)
    ((3*v) • H - ((9*b+2*c)*u) • G - atRate v) u v (by tauto)
  intro D hD F hu hv
  obtain ⟨h₁,h₂,h₃⟩ := hh D hD
  simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,smul_eq_mul,
    atRate_apply] at hu hv
  apply h.high ha hx hD F _ _ 0 0 0 h₁ h₂ h₃
  · linear_combination -hu
  linear_combination -hv

theorem squareRel (hD : Leibniz D) (e : ℂ) (he : D e = 0) (hc : c = e*a^2) :
    D c = 2*e*a*D a := by
  rw [hc,sq,hD,hD a a,he]
  ring

theorem cramer (ha : a*d-b*c ≠ 0) (u v : ℂ) :
    ∃ x y, a*x+b*y = u ∧ c*x+d*y = v := by
  refine ⟨(u*d-b*v)/(a*d-b*c),(a*v-c*u)/(a*d-b*c),?_,?_⟩ <;> field_simp <;> ring

theorem Form.pure (h : Form A x y a 0 c (a*0) u v) (ha : HasHilbert A [1,2,3,2,1])
    (hx : x^4 ≠ 0) : OneDirection A := by
  by_cases hc : c = 0 ∨ c = a^2
  · apply h.rescale ha hx 0 (rate a)
    intro D hD
    simp only [Lead,LinearMap.zero_apply,map_zero,mul_zero,zero_add,add_zero,sub_zero,
      zero_mul,recover,true_and]
    rcases hc with rfl|rfl
    · simp
    rw [sq,hD]
    linear_combination -2*a*recover D a
  push_neg at hc
  let G : Constraint := (c-a^2)⁻¹ • (atRate a - (a/2) • rate c)
  apply h.rescale ha hx G ((2:ℂ)⁻¹ • rate c + a • G)
  intro D _
  have hg : (c-a^2)*G D = D a - a/2*rate c D := by
    simp only [G,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,atRate_apply]
    rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hc.2)]
  simp only [Lead,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  refine ⟨?_,by simp,?_⟩
  · linear_combination -hg
  linear_combination -recover D c

theorem Form.transform (h : Form A x y a b c (a*b) u v) (ha : HasHilbert A [1,2,3,2,1])
    (hx : x^4 ≠ 0) (hb : b ≠ 0)
    (hp : c-3*a^2-9*b ≠ 0 ∨ -4*a*(c+3*b) ≠ 0)
    (hD : Leibniz D) (G H : ℂ) (hl : Lead a b c D G H) : Lifts A D := by
  let U := D u - ((2*H-2*a*G)*u+G*v)
  let V := D v - (3*H*v-(9*b+2*c)*G*u)
  have step (p q m : ℂ) (hu : -2*b*p-a*b*q-a*m = U)
      (hv : -3*a*b*p-2*b*c*q+(3*b-c)*m = V) : Lifts A D := by
    unfold U at hu
    unfold V at hv
    apply h.high ha hx hD 0 G H p q m hl.1 hl.2.1 hl.2.2
    · linear_combination -hu
    linear_combination -hv
  by_cases he : 6*b-2*c+3*a^2 ≠ 0
  · have hh : -2*b*(3*b-c)-(-a)*(-3*a*b) ≠ 0 := by
      convert mul_ne_zero (neg_ne_zero.mpr hb) he using 1
      ring
    obtain ⟨p,m,hu,hv⟩ := cramer hh U V
    apply step p 0 m
    · linear_combination hu
    linear_combination hv
  push_neg at he
  have hf : 4*c-3*a^2 ≠ 0 := by
    intro h0
    rcases hp with hp|hp
    · apply hp;linear_combination -3/2*he-1/2*h0
    apply hp;linear_combination -2*a*he-2*a*h0
  have hh : -2*b*(-2*b*c)-(-a*b)*(-3*a*b) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 hb) hf using 1
    ring
  obtain ⟨p,q,hu,hv⟩ := cramer hh U V
  apply step p q 0
  · linear_combination hu
  linear_combination hv

theorem natZero (hD : Leibniz D) (n : ℕ) : D (n : ℂ) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,map_add,hD.one,ih,add_zero]

theorem longUpper : ModalityAtMost [1,2,3,2,1] 1 := by
  apply intrinsic
  intro A ha
  obtain ⟨x,y,a,b,c,d,u,v,h,hx⟩ := long ha
  obtain ⟨rfl,_,_⟩ := h.fourth ha.2.2.1 hx
  by_cases hb : b = 0
  · subst b
    exact h.pure ha hx
  by_cases hp : c-3*a^2-9*b ≠ 0 ∨ -4*a*(c+3*b) ≠ 0
  · apply twoRates (atRate a - (a/2) • rate b) (atRate c - c • rate b) _ _ hp
    intro D hD G hg ht
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,atRate_apply] at hg ht
    refine h.transform ha hx hb hp hD G (rate b D/2-a*G) ⟨?_,?_,?_⟩
    · linear_combination hg
    · linear_combination -recover D b
    linear_combination ht
  push_neg at hp
  apply h.rescale ha hx 0 ((2:ℂ)⁻¹ • rate b)
  intro D hD
  have h3 : D 3 = 0 := natZero hD 3
  have h9 : D 9 = 0 := natZero hD 9
  have hf := congrArg D hp.1
  rw [map_sub,map_sub,hD,hD 9 b,sq,hD a a,map_zero,h3,h9] at hf
  have ha' : D a = rate b D/2*a := by
    rcases mul_eq_zero.mp hp.2 with hu|hu
    · have he : a = 0 := (mul_eq_zero.mp hu).resolve_left (by norm_num)
      simp [he]
    have hg := congrArg D hu
    rw [map_add,hD,h3,map_zero] at hg
    apply mul_left_cancel₀ (show a ≠ 0 from fun he ↦ hb (by
      rw [he] at hp;linear_combination -1/12*hp.1+1/12*hu))
    linear_combination -1/6*hf+1/6*hg+2*recover D b+
      rate b D/6*hp.1-rate b D/6*hu
  simp only [Lead,LinearMap.zero_apply,LinearMap.smul_apply,smul_eq_mul]
  refine ⟨by linear_combination ha',by linear_combination -recover D b,?_⟩
  linear_combination hf+6*a*ha'-9*recover D b-rate b D*hp.1
end ShortPair
end HilbertModality.Binary.Lifting
