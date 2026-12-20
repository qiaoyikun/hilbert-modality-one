import HilbertModality.BinaryMixedWeights

/-! Correct the extra coefficient in the binary table at mixed exponent two. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n s : ℕ} {D : ℂ →+ ℂ} {a b d l : ℂ}
local notation (name := phiBTSide) "φ" => algebraMap ℂ A.carrier

namespace Strip
open Adapt
variable {w U W P Q R T : A.carrier} {r : ℕ}

structure Motion (A : LocalModel) (x y w : A.carrier) (n s r : ℕ)
    (a d l B M : ℂ) (S T W : A.carrier) : Prop where
  top : x^(n+s)*S = 0
  cross : x^(n+1)*T+(↑n+1)*x^n*S*y = 0
  kill : x*W+S*w = 0
  prod : y*W+T*w = algebraMap ℂ A.carrier a*(x^n*T+vel x S n*y)+
    algebraMap ℂ A.carrier B*x^(n+s+1)
  sq : 2*y*T = W+(x^r*T+vel x S r*y)+algebraMap ℂ A.carrier d*vel x S (2*r)+
    algebraMap ℂ A.carrier l*vel x S (2*r+1)+algebraMap ℂ A.carrier M*x^(2*r+1)

section
variable {B M : ℂ} {S : A.carrier}

theorem Motion.mul (h : Motion A x y w n s r a d l B M S T W) (t : ℂ) :
    Motion A x y w n s r a d l (B*t) (M*t) (φ t*S) (φ t*T) (φ t*W) := by
  constructor
  · linear_combination φ t*h.top
  · linear_combination φ t*h.cross
  · linear_combination φ t*h.kill
  · simp only [vel_mul,map_mul];linear_combination φ t*h.prod
  simp only [vel_mul,map_mul];linear_combination φ t*h.sq

theorem Motion.add {B' M' : ℂ} (h : Motion A x y w n s r a d l B M S T W)
    (g : Motion A x y w n s r a d l B' M' P Q R) :
    Motion A x y w n s r a d l (B+B') (M+M') (S+P) (T+Q) (W+R) := by
  constructor
  · linear_combination h.top+g.top
  · linear_combination h.cross+g.cross
  · linear_combination h.kill+g.kill
  · simp only [vel_add,map_add];linear_combination h.prod+g.prod
  simp only [vel_add,map_add];linear_combination h.sq+g.sq

theorem Motion.lift (h : Motion A x y w n s r a d l B M S T W)
    (f : Base A x y w n s a b)
    (hy : y^2 = w+x^r*y+φ d*x^(2*r)+φ l*x^(2*r+1)) (hD : Leibniz D) (F : ℂ)
    (ha : D a = (2*↑r-↑n)*F*a) (hb : D b = (3*↑r-(↑n+s+1))*F*b+B)
    (hd : D d = 0) (hl : D l = -F*l+M) : Lifts A D := by
  apply f.lift (c := 1) (r := r) (d := d) (p := 2*r) (l := l) (j := 2*r+1)
    (by simpa using hy) hD F (r*F) B M _ _ _ _ _ S T W h.top h.cross h.kill h.prod
  · simpa using h.sq
  · linear_combination ha
  · linear_combination hb
  · simp [hD.one]
  · rw [hd,Nat.cast_mul,Nat.cast_ofNat];ring
  rw [hl,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one];ring

end

theorem smallCorr (f : Base A x y w n 2 a b) (hn : 5 ≤ n)
    (hd : d-(-1/4) ≠ 0) (hy : y^2 = w+x^2*y+φ d*x^4) :
    ∃ T, w*T = 0 ∧ x^n*T = 0 ∧
      (2*y-x^2)*T = -(φ (a/2)*x^(n+1)+φ b*x^(n+2)) := by
  have h₀ : 1+4*d ≠ 0 := by intro hh;apply hd;linear_combination 1/4*hh
  let Q := -(φ (a/2)+φ b*x)*φ ((1+4*d)⁻¹)
  have hQ : (1+4*φ d)*Q = -(φ (a/2)+φ b*x) := by
    have hv := congrArg φ (mul_inv_cancel₀ h₀)
    rw [map_mul,map_add,map_mul,map_one,map_ofNat] at hv
    unfold Q
    linear_combination -(φ (a/2)+φ b*x)*hv
  let T := (2*y-x^2)*(x^(n-3)*Q)
  have hw := f.out (by omega : 0 < n-3)
  refine ⟨T,by unfold T;linear_combination (2*y-x^2)*Q*hw,?_,?_⟩
  · have hh := f.mix (by omega : n < n+(n-3))
    have he := f.pure (by omega : n+2+2 ≤ n+(n-3)+2)
    rw [pow_add] at hh
    rw [pow_add,pow_add x n] at he
    unfold T
    linear_combination 2*Q*hh-Q*he
  have he : x^(n-3)*x^4 = x^(n+1) := by rw [← pow_add];congr 1;omega
  rw [show x^(n+2) = x^(n+1)*x from pow_succ _ _]
  unfold T
  linear_combination 4*x^(n-3)*Q*hy+4*Q*hw+(1+4*φ d)*Q*he+x^(n+1)*hQ

theorem smallMotion (f : Base A x y w n 2 a b) (hn : 5 ≤ n)
    (hd : d-(-1/4) ≠ 0) (hy : y^2 = w+x^2*y+φ d*x^4) :
    ∃ T W, Motion A x y w n 2 2 a d 0 (-(↑n+3)*a*d) 0 y T W := by
  obtain ⟨P,h₁,h₂,h₃⟩ := smallCorr f hn hd hy
  let T := 2*x*y+2*φ d*x^3-φ (a/2)*x^(n-1)+P
  let W := -φ a*x^(n-1)*y-φ b*x^(n+2)
  have h₄ : x^(n-1)*x = x^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have h₅ : x^(n-1)*y^2 = φ d*x^(n+3) := by
    have hm := f.mix (by omega : n < n-1+2)
    rw [pow_add] at hm
    have he : x^(n-1)*x^4 = x^(n+3) := by rw [← pow_add];congr 1;omega
    linear_combination x^(n-1)*hy+f.out (by omega : 0 < n-1)+hm+φ d*he
  have ht : x^n*T = 2*φ d*x^(n+3) := by
    have he := f.pure (by omega : n+2+2 ≤ n+(n-1))
    have hc := f.cross
    rw [pow_succ] at hc
    rw [pow_add] at he
    unfold T
    rw [pow_add x n 3]
    linear_combination 2*hc-φ (a/2)*he+h₂
  refine ⟨T,W,f.mix (by omega),?_,?_,?_,?_⟩
  · have hh : x^n*y^2 = 0 := by
      linear_combination x*h₅-y^2*h₄+φ d*f.vanish
    rw [pow_succ',mul_assoc x,ht]
    linear_combination 2*φ d*f.vanish+(↑n+1)*hh
  · unfold W
    linear_combination f.prod-φ a*y*h₄
  · have hw : T*w = 0 := by
      unfold T
      linear_combination 2*y*f.kill+2*φ d*f.out (by decide : 0 < 3)
        -φ (a/2)*f.out (by omega : 0 < n-1)+h₁
    rw [hw,ht,map_mul,map_mul,map_neg,map_add,map_natCast,map_ofNat,vel,
      Nat.pred_eq_sub_one]
    unfold W
    linear_combination -(φ a*(↑n+1))*h₅-φ b*f.mix (by omega : n < n+2)
  have ha : 2*φ (a/2) = φ a := by
    rw [← map_ofNat φ 2,← map_mul,show (2:ℂ)*(a/2) = a by ring]
  norm_num [vel]
  unfold T W
  linear_combination 2*x*hy+2*f.kill+h₃-x^(n-1)*y*ha+φ (a/2)*x*h₄

theorem small (f : Base A x y w n 2 a b) (h : Branch n 2 2) (hn : 5 ≤ n)
    (hd : d ≠ 0) (he : d-(-1/4) ≠ 0)
    (hy : y^2 = w+x^2*y+φ d*x^(2*2)) : OneDirection A := by
  obtain ⟨T,W,h₀⟩ := smallMotion f hn he hy
  have hz : (↑n+3 : ℂ) ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
  apply homogeneous f h hy (-(↑n+3)*a*d) (by
    by_cases ha : a = 0
    · exact .inl ha
    exact .inr (.inr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz) ha) hd)))
  intro t
  have ht := h₀.mul t
  exact ⟨_,_,_,ht.top,ht.cross,ht.kill,ht.prod,by simpa using ht.sq⟩

theorem equal (f : Base A x y w n s a b) (h : Branch n s r)
    (hs : s = r) (hr : r = 1 ∨ r = 2 ∧ 5 ≤ n)
    (hd : d ≠ 0) (he : d-(-1/4) ≠ 0) (hu : U ∈ series A x)
    (hy : y^2 = w+x^r*y+x^(2*r)*(φ d+x*U)) : OneDirection A := by
  obtain ⟨y,w,b,g,hg⟩ := thin f h.least he hu (by
    rw [show s+1+r = 2*r+1 by omega,pow_succ];linear_combination hy)
  rcases hr with hr|⟨hr,hn⟩
  · exact tip g h hg (by omega) hd
  subst s r
  exact small g h hn hd he hg
end Strip
end HilbertModality.Binary.Lifting
