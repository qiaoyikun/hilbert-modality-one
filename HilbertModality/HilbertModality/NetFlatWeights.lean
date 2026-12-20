import HilbertModality.NetFlat

/-! Solve the leading weight equations in each reduced binary pencil. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {s n : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGLead) "φ" => algebraMap ℂ A.carrier
variable {a b c d p q m n' : ℂ} {s₀ t u K L R H B : ℂ}
open Quartet.Tail (slope)

structure Lead (a b c d p q m n : ℂ) (D : ℂ →+ ℂ) (s t u K L R H B : ℂ) : Prop where
  aw : D a = (s+t-K)*a+H*p+B*q-b*R
  bv : D b = (s+t-L)*b+B*m
  cw : D c = (s+u-K)*c+H*q-d*R
  dv : D d = (s+u-L)*d+H*m+B*n
  pw : D p = (2*t-K)*p
  qw : D q = (t+u-K)*q-m*R
  mv : D m = (t+u-L)*m
  nw : n*R = 0
  nv : D n = (2*u-L)*n

def Can (a b c d p q m n : ℂ) :=
  ∀ D : ℂ →+ ℂ, Leibniz D → ∃ s t u K L R H B, Lead a b c d p q m n D s t u K L R H B

theorem Lead.shift (h : Lead a b c d p q m n' D s₀ t u K L R H B) (z : ℂ) :
    Lead a b c d p q m n' D (s₀+z) (t+z) (u+z) (K+2*z) (L+2*z) R H B :=
  ⟨by linear_combination h.aw,by linear_combination h.bv,by linear_combination h.cw,
    by linear_combination h.dv,by linear_combination h.pw,by linear_combination h.qw,
    by linear_combination h.mv,h.nw,by linear_combination h.nv⟩

theorem Lead.linear {E : ℂ →+ ℂ} {s' t' u' K' L' R' H' B' : ℂ}
    (h : Lead a b c d p q m n' D s₀ t u K L R H B)
    (h' : Lead a b c d p q m n' E s' t' u' K' L' R' H' B') (x y : ℂ) :
    Lead a b c d p q m n' (x • D+y • E) (x*s₀+y*s') (x*t+y*t') (x*u+y*u')
      (x*K+y*K') (x*L+y*L') (x*R+y*R') (x*H+y*H') (x*B+y*B') := by
  constructor <;> try simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  · linear_combination x*h.aw+y*h'.aw
  · linear_combination x*h.bv+y*h'.bv
  · linear_combination x*h.cw+y*h'.cw
  · linear_combination x*h.dv+y*h'.dv
  · linear_combination x*h.pw+y*h'.pw
  · linear_combination x*h.qw+y*h'.qw
  · linear_combination x*h.mv+y*h'.mv
  · linear_combination x*h.nw+y*h'.nw
  linear_combination x*h.nv+y*h'.nv

theorem hyperbolic (hq : q ≠ 0) : Can a b c d 0 q 0 0 := by
  intro D _
  let t := D b/b
  let u := D d/d
  let K := t+u-D q/q
  refine ⟨0,t,u,K,0,0,(D c-(u-K)*c)/q,(D a-(t-K)*a)/q,?_⟩
  constructor
  · rw [div_mul_cancel₀ _ hq];ring
  · simp [t,Quartet.Tail.slope]
  · rw [div_mul_cancel₀ _ hq];ring
  · simp [u,Quartet.Tail.slope]
  · simp
  · simp [K,Quartet.Tail.slope]
  all_goals simp

theorem pure (hp : p ≠ 0) : Can a b c d p 0 0 0 := by
  intro D _
  by_cases hd : d = 0
  · subst d
    let s := D c/c-D p/p
    let K := -(D p/p)
    refine ⟨s,0,0,K,s-D b/b,0,(D a-(s-K)*a)/p,0,?_⟩
    constructor
    · rw [div_mul_cancel₀ _ hp];ring
    · simp [Quartet.Tail.slope]
    · simp [s,K,Quartet.Tail.slope]
    all_goals simp [K,Quartet.Tail.slope]
  let t := D b/b
  let u := D d/d
  let K := 2*t-D p/p
  let R := ((u-K)*c-D c)/d
  refine ⟨0,t,u,K,0,R,(D a-(t-K)*a+b*R)/p,0,?_⟩
  constructor
  · rw [div_mul_cancel₀ _ hp];ring
  · simp [t,Quartet.Tail.slope]
  · unfold R;rw [mul_div_cancel₀ _ hd];ring
  all_goals simp [u,K,Quartet.Tail.slope]

theorem split_pair (hp : p ≠ 0) (hn : n' ≠ 0) : Can a b c d p 0 0 n' := by
  intro D _
  let u := (D c/c-D p/p-(D b/b-D n'/n'))/3
  let s := D c/c-D p/p-u
  let K := -(D p/p)
  let L := 2*u-D n'/n'
  refine ⟨s,0,u,K,L,0,(D a-(s-K)*a)/p,(D d-(s+u-L)*d)/n',?_⟩
  constructor
  · rw [div_mul_cancel₀ _ hp];ring
  · unfold s L u;linear_combination -Quartet.Tail.slope D b
  · unfold s K;linear_combination -Quartet.Tail.slope D c
  · rw [div_mul_cancel₀ _ hn];ring
  all_goals simp [L,K,Quartet.Tail.slope]

theorem tangent_pair (hp : p ≠ 0) (hm : m ≠ 0) : Can a b c d p 0 m 0 := by
  intro D hD
  let u₀ := D c/c-D p/p
  let r := (D d-D m/m*d)*p-(D a-D p/p*a)*m
  have sol : ∃ s, s*(d*p-a*m) = r := by
    by_cases he : d*p-a*m = 0
    · refine ⟨0,?_⟩
      have hx := congrArg D he
      rw [map_sub,hD _ _,hD _ _,map_zero] at hx
      unfold r
      linear_combination -hx+(D p/p+D m/m)*he - d*Quartet.Tail.slope D p +
        a*Quartet.Tail.slope D m
    exact ⟨r/(d*p-a*m),div_mul_cancel₀ _ he⟩
  obtain ⟨s,hs⟩ := sol
  let u := u₀-s
  let K := -(D p/p)
  let L := u-D m/m
  let H := (D a-(s-K)*a)/p
  have hH : H*p = D a-(s-K)*a := div_mul_cancel₀ _ hp
  refine ⟨s,0,u,K,L,0,H,(D b-(s-L)*b)/m,?_⟩
  constructor
  · rw [hH];ring
  · rw [div_mul_cancel₀ _ hm];ring
  · unfold u u₀ K;linear_combination -Quartet.Tail.slope D c
  · apply mul_right_cancel₀ hp
    unfold L
    unfold K at hH
    unfold r at hs
    linear_combination -hs-m*hH
  all_goals simp [K,L,Quartet.Tail.slope]

theorem empty_pair : Can a b c d 0 0 0 0 := by
  intro D hD
  suffices ∃ t u K R : ℂ, D a = (t-K)*a-b*R ∧ D b = t*b ∧
      D c = (u-K)*c-d*R ∧ D d = u*d by
    obtain ⟨t,u,K,R,ha,hb,hc,hd⟩ := this
    refine ⟨0,t,u,K,0,R,0,0,?_⟩
    constructor <;> simp [ha,hb,hc,hd]
  have solve {a b c d : ℂ} (hb : b ≠ 0) :
      ∃ t u K R : ℂ, D a = (t-K)*a-b*R ∧ D b = t*b ∧
        D c = (u-K)*c-d*R ∧ D d = u*d := by
    let t := D b/b
    let u := D d/d
    have ht : t*b = D b := Quartet.Tail.slope D b
    have hu : u*d = D d := Quartet.Tail.slope D d
    let r := (t*a-D a)*d-(u*c-D c)*b
    have sol : ∃ K, K*(a*d-c*b) = r := by
      by_cases he : a*d-c*b = 0
      · refine ⟨0,?_⟩
        have hx := congrArg D he
        rw [map_sub,hD _ _,hD _ _,map_zero] at hx
        unfold r;linear_combination hx-(t+u)*he+a*hu-c*ht
      exact ⟨r/(a*d-c*b),div_mul_cancel₀ _ he⟩
    obtain ⟨K,hK⟩ := sol
    let R := ((t-K)*a-D a)/b
    have hr : R*b = (t-K)*a-D a := div_mul_cancel₀ _ hb
    refine ⟨t,u,K,R,by linear_combination hr,ht.symm,?_,hu.symm⟩
    apply mul_right_cancel₀ hb
    unfold r at hK
    linear_combination d*hr-hK
  by_cases hb : b = 0
  · by_cases hd : d = 0
    · exact ⟨D a/a,D c/c,0,0,by simp [hb,hd,Quartet.Tail.slope]⟩
    obtain ⟨t,u,K,R,h₁,h₂,h₃,h₄⟩ := solve (a := c) (c := a) (d := b) hd
    exact ⟨u,t,K,R,h₃,h₄,h₁,h₂⟩
  exact solve hb
end HilbertModality.Ternary.Net
