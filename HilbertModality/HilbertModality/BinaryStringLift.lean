import HilbertModality.BinaryStringChanges
import HilbertModality.BinaryShortCubic

/-! Lift the binary table by solving its differentiated relations. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n s : ℕ} {D : ℂ →+ ℂ} {a b c d l : ℂ}
local notation (name := phiBTSize) "φ" => algebraMap ℂ A.carrier

namespace Strip
open Adapt
variable {w W R : A.carrier} {p j r : ℕ}

theorem size {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y W : R}
    (hx : X^(n+s+2) = 0) (hz : X^(n+1)*Y = 0) (hw : X*W = 0)
    (ht : Y*W = ψ a*(X^n*Y)+ψ b*X^(n+s+1))
    (hy : Y^2 = W+ψ c*(X^r*Y)+ψ d*X^p+ψ l*X^j) :
    BoundSize ψ {X,Y} ((n+s+2)+(n+1)+1) := by
  let len : Fin 3 → ℕ := ![n+s+2,n+1,1]
  let col : Fin 3 → R := ![1,Y,W]
  have pure (i : ℕ) : Known ψ X len col (X^i) := by
    by_cases hi : i < n+s+2
    · exact .pure 0 rfl hi
    rw [pow_eq_zero_of_le (not_lt.mp hi) hx]
    exact .zero
  have mix (i : ℕ) : Known ψ X len col (X^i*Y) := by
    by_cases hi : i < n+1
    · exact .word 1 _ hi
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hi)
    rw [pow_add,mul_assoc,hz,mul_zero];exact .zero
  refine columns ψ X Y len col (by simp [Fin.sum_univ_succ,len];omega)
    (.start 0 (Nat.succ_pos _)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^(n+s+2)*1);rw [hx,zero_mul];exact .zero
    · change Known _ _ _ _ (X^(n+1)*Y);rw [hz];exact .zero
    change Known _ _ _ _ (X^1*W);rw [pow_one,hw];exact .zero
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1);rw [mul_one];exact .start 1 (by simp [len])
  · change Known _ _ _ _ (Y*Y);rw [← sq,hy]
    exact .add (.add (.add (.start 2 (by simp [len])) (.mul _ (mix _)))
      (.mul _ (pure _))) (.mul _ (pure _))
  change Known _ _ _ _ (Y*W);rw [ht]
  exact .add (.mul _ (mix _)) (.mul _ (pure _))

set_option maxHeartbeats 1600000 in
theorem Base.lift (f : Base A x y w n s a b)
    (hy : y^2 = w+φ c*(x^r*y)+φ d*x^p+φ l*x^j)
    (hD : Leibniz D) (F L B M : ℂ)
    (ha : D a = (2*L-n*F)*a) (hb : D b = (3*L-(↑n+s+1)*F)*b+B)
    (hc : D c = (L-r*F)*c) (hd : D d = (2*L-p*F)*d)
    (hl : D l = (2*L-j*F)*l+M)
    (S T W : A.carrier) (hz : x^(n+s)*S = 0)
    (h₁ : x^(n+1)*T+(↑n+1)*x^n*S*y = 0)
    (h₂ : x*W+S*w = 0)
    (h₃ : y*W+T*w = φ a*(x^n*T+vel x S n*y)+φ B*x^(n+s+1))
    (h₄ : 2*y*T = W+φ c*(x^r*T+vel x S r*y)+φ d*vel x S p+
      φ l*vel x S j+φ M*x^j) : Lifts A D := by
  have he : vel x S (n+s+1) = 0 := by rw [vel_next,mul_assoc,hz,mul_zero]
  apply binary f.gen (e := n+s+1) f.cut f.dim hD (φ F*x+S) (φ L*y+T)
  apply size _ (n := n) (s := s) (W := tau A w (2*φ L*w+W))
    (a := a) (b := b) (c := c) (d := d) (l := l) (r := r) (p := p) (j := j)
  · rw [tau_vel,vel_add,vel_self,vel_next,mul_assoc _ (x^(n+s+1)),pow_succ' x (n+s),
      mul_assoc x _ S,hz,mul_zero,mul_zero,add_zero,f.vanish,mul_zero]
    rfl
  · rw [tau_vel,vel_add,vel_self,vel_next]
    refine TrivSqZeroExt.ext f.cross ?_
    change x^(n+1)*(φ L*y+T)+(↑(n+1)*φ F*x^(n+1)+(↑n+1)*x^n*S)*y = 0
    linear_combination (φ L+↑(n+1)*φ F)*f.cross+h₁
  · refine TrivSqZeroExt.ext f.kill ?_
    change x*(2*φ L*w+W)+(φ F*x+S)*w = 0
    linear_combination (2*φ L+φ F)*f.kill+h₂
  · refine TrivSqZeroExt.ext f.prod ?_
    simp only [tau_vel,snd_mul,snd_add,fst_mul,tau_fst,tau_snd,smul_eq_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,twF,twS,vel_add,vel_self,he,
      ha,hb,map_mul,map_add,map_sub,map_ofNat,map_natCast,map_one,Nat.cast_add,Nat.cast_one]
    linear_combination 3*φ L*f.prod+h₃
  refine TrivSqZeroExt.ext hy ?_
  rw [sq (tau A y _)]
  simp only [tau_vel,snd_mul,snd_add,fst_mul,tau_fst,tau_snd,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,twF,twS,vel_add,vel_self,
    hc,hd,hl,map_mul,map_add,map_sub,map_ofNat,map_natCast]
  linear_combination 2*φ L*hy+h₄

theorem Base.diagonal (f : Base A x y w n s a b)
    (hy : y^2 = w+φ c*(x^r*y)+φ d*x^p+φ l*x^j)
    (hD : Leibniz D) (F L : ℂ)
    (ha : D a = (2*L-n*F)*a) (hb : D b = (3*L-(↑n+s+1)*F)*b)
    (hc : D c = (L-r*F)*c) (hd : D d = (2*L-p*F)*d) (hl : D l = (2*L-j*F)*l) :
    Lifts A D := by
  apply f.lift hy hD F L 0 0 ha (by rw [add_zero,hb]) hc hd (by rw [add_zero,hl]) 0 0 0
  all_goals simp [vel_zero]

theorem Base.rigid (f : Base A x y w n s a b) (h : a = 0 ∨ b = 0)
    (hy : y^2 = w+x^r*y+φ d*x^p+φ l*x^j)
    (hd : ∀ D, Leibniz D → D d = 0)
    (hl : ∀ D, Leibniz D → D l = 0) : OneDirection A := by
  apply oneParameter (a+b)
  intro D hD hh
  have ⟨ha,hb⟩ : D a = 0 ∧ D b = 0 := by
    rcases h with rfl|rfl <;> simpa using hh
  have ht : y^2 = w+φ 1*(x^r*y)+φ d*x^p+φ l*x^j := by simpa using hy
  apply f.diagonal ht hD 0 0 <;> simp [ha,hb,hD.one,hd D hD,hl D hD]
end Strip
end HilbertModality.Binary.Lifting
