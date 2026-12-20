import HilbertModality.NetBinary

/-! Presentation and weight equations when the transverse pairing has rank one. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGOne) "φ" => algebraMap ℂ A.carrier
variable {a b c d l m p q i j f g : ℂ}

structure One (A : LocalModel) (e : ℕ) (x y z w v : A.carrier) (p q a b c d l m i j f g : ℂ) :
    Prop extends Dual A e x y z p q where
  ends : Ends A e x w v
  yw : y*w = x^e
  yv : y*v = 0
  nzPair : p ≠ 0 ∨ q ≠ 0
  mid : x*y = algebraMap ℂ A.carrier q*w+algebraMap ℂ A.carrier a*v+
    algebraMap ℂ A.carrier i*x^e
  side : x*z = algebraMap ℂ A.carrier b*v+algebraMap ℂ A.carrier j*x^e
  sq : y^2 = algebraMap ℂ A.carrier p*w+algebraMap ℂ A.carrier c*v+
    algebraMap ℂ A.carrier f*x^e+algebraMap ℂ A.carrier q*x^(e-1)
  yz : y*z = algebraMap ℂ A.carrier d*v+algebraMap ℂ A.carrier g*x^e
  zz : z^2 = algebraMap ℂ A.carrier l*v+algebraMap ℂ A.carrier m*x^e

theorem Dual.one (h : Dual A e x y z p q) (hy : ¬Silent A y) :
    ∃ w v a b c d l m i j f g, One A e x y z w v p q a b c d l m i j f g := by
  obtain ⟨w,v,k,hw,hv⟩ := h.axis hy
  have kill {t r} (ht : t ∈ maximal A) (hr : r ∈ maximal A) : z*(t*r) = 0 :=
    h.silent _ (by rw [sq];exact Ideal.mul_mem_mul ht hr)
  have pair {t} {u : ℂ} (ht : t ∈ maximal A^2) (hx : x*t = 0) (he : y*t = φ u*x^e) :
      ∃ a i : ℂ, t = φ u*w+φ a*v+φ i*x^e := by
    obtain ⟨b,a,i,hh⟩ := k.write _ ht hx
    have hb := h.read (p := u) (q := b) (by
      linear_combination y*hh-he+φ b*hw+φ a*hv+φ i*h.socle h.gen.mid)
    exact ⟨a,i,by rwa [hb]⟩
  have side {t} (ht : t ∈ maximal A) : ∃ b j : ℂ, t*z = φ b*v+φ j*x^e := by
    simpa using pair (u := 0)
      (show t*z ∈ maximal A^2 by rw [sq];exact Ideal.mul_mem_mul ht h.gen.right)
      (by linear_combination kill h.gen.left ht)
      (by rw [map_zero,zero_mul];linear_combination kill h.gen.mid ht)
  obtain ⟨a,i,ha⟩ := pair (u := q)
    (show x*y ∈ maximal A^2 by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.mid)
    (by linear_combination h.xy) (by linear_combination h.cross)
  obtain ⟨b,j,hb⟩ := side h.gen.left
  obtain ⟨d,g,hd⟩ := side h.gen.mid
  obtain ⟨l,m,hl⟩ := side h.gen.right
  obtain ⟨r,c,f,hc⟩ := h.sec k (Ideal.pow_mem_pow h.gen.mid 2) h.cross
  have hr : p = r := h.read (by
    linear_combination y*hc-h.cubeY+φ r*hw+φ c*hv+φ f*h.socle h.gen.mid+φ q*h.low)
  subst r
  refine ⟨w,v,a,b,c,d,l,m,i,j,f,g,h,k,hw,hv,?_,ha,hb,hc,hd,by rwa [sq]⟩
  by_contra! h0
  exact hy (binary_zero h.gen h.silent h.xy (by simp [h.cross,h0.2]) (by simp [h.cubeY,h0.1]))

variable {D E : ℂ →+ ℂ}

def edge (e : ℕ) (q : ℂ) := if e = 3 then 2*q else 0

def Weights (e : ℕ) (p q a b c d l m : ℂ) (D : ℂ →+ ℂ) (j k n : ℂ) : Prop :=
  ∃ s t u r f g h i : ℂ,
    D p = (3*t-e*s)*p ∧ D q = (2*t-((e:ℂ)-1)*s)*q ∧
    D a = (s+t-h)*a+r*d+f*b-q*g+j ∧ D b = (s+u-h)*b+r*l+k ∧
    D c = (2*t-h)*c+2*f*d-p*g-edge e q*r*b+n ∧ D d = (t+u-h)*d+f*l ∧
    D l = (2*u-h)*l ∧ D m = (2*u-e*s)*m-l*i

theorem Weights.linear {J K N J' K' N' : ℂ} (h : Weights e p q a b c d l m D J K N)
    (h' : Weights e p q a b c d l m E J' K' N') (x y : ℂ) :
    Weights e p q a b c d l m (x • D+y • E) (x*J+y*J') (x*K+y*K') (x*N+y*N') := by
  obtain ⟨s,t,u,r,f,g,h,i,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  obtain ⟨S,T,U,R,F,G,H,I,H₁,H₂,H₃,H₄,H₅,H₆,H₇,H₈⟩ := h'
  refine ⟨x*s+y*S,x*t+y*T,x*u+y*U,x*r+y*R,x*f+y*F,x*g+y*G,x*h+y*H,x*i+y*I,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  · linear_combination x*h₁+y*H₁
  · linear_combination x*h₂+y*H₂
  · linear_combination x*h₃+y*H₃
  · linear_combination x*h₄+y*H₄
  · linear_combination x*h₅+y*H₅
  · linear_combination x*h₆+y*H₆
  · linear_combination x*h₇+y*H₇
  linear_combination x*h₈+y*H₈

def Almost (e : ℕ) (p q a b c d l m : ℂ) :=
  ∃ x y z : ℂ, ∀ D : ℂ →+ ℂ, Leibniz D →
    ∃ i : ℂ, Weights e p q a b c d l m D (i*x) (i*y) (i*z)

theorem Almost.fix (h : Almost e p q a b c d l m) (hD : Leibniz D) (hE : Leibniz E) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ Weights e p q a b c d l m (x • D+y • E) 0 0 0 := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨i,hi⟩ := h _ hD
  obtain ⟨j,hj⟩ := h _ hE
  by_cases hh : i = 0
  · exact ⟨1,0,.inl one_ne_zero,by simpa [hh] using hi.linear hj 1 0⟩
  refine ⟨-j,i,.inr hh,?_⟩
  have hv (x : ℂ) : -j*(i*x)+i*(j*x) = 0 := by ring
  simpa only [hv] using hi.linear hj (-j) i
end HilbertModality.Ternary.Net
