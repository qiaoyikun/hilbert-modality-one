import HilbertModality.BinaryLastForm

/-! The length estimate and the infinitesimal lifting criterion for two strings. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n : ℕ} {D : ℂ →+ ℂ} {a : ℂ}
local notation (name := phiCLSize) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}
variable {u v g p q : ℂ}

namespace Last
open Tail.Middle2
variable {w S T : A.carrier} {r : ℂ} {N : ℕ} {F G H : A.carrier →ₗ[ℂ] E}

theorem lengthBound {B : Type} [CommRing B] (ψ : ℂ →+* B) {X Y Z : B} (hl : n ≤ N)
    (hx : X^(N+3) = 0) (ht : X^(N+2)*Y = 0) (hz : X^2*Z = 0)
    (hw : Y^2 = Z+ψ v*X^n) (hy : Y*Z = rhs ψ X Y Z N a p u q r) :
    BoundSize ψ {X,Y} ((N+3)+(N+2)+2) := by
  let len : Fin 3 → ℕ := ![N+3,N+2,2]
  let col : Fin 3 → B := ![1,Y,Z]
  refine columns ψ X Y len col (by simp [Fin.sum_univ_succ,len,Nat.add_assoc])
    (.start 0 (Nat.succ_pos _)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^(N+3)*1);rw [hx,zero_mul];exact .zero
    · change Known _ _ _ _ (X^(N+2)*Y);rw [ht];exact .zero
    change Known _ _ _ _ (X^2*Z);rw [hz];exact .zero
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1);rw [mul_one];exact .start 1 (by simp [len])
  · change Known _ _ _ _ (Y*Y)
    rw [← sq,hw]
    exact .add (.start 2 (by simp [len])) (.mul _ (.pure 0 rfl (by simp [len];omega)))
  have one : Known ψ X len col (X*Z) := by
    simpa only [pow_one] using Known.word (ψ := ψ) (X := X) (col := col)
      (len := len) 2 1 (by simp [len])
  change Known _ _ _ _ (Y*Z)
  rw [hy]
  exact .add (.add (.add (.add (.mul _ one) (.mul _ (.word 1 N (by simp [len]))))
    (.mul _ (.word 1 (N+1) (by simp [len])))) (.mul _ (.pure 0 rfl (by simp [len]))))
    (.mul _ (.pure 0 rfl (by simp [len])))

def empty : Jac A := ⟨0,0⟩

def second (x y w : A.carrier) (n : ℕ) (v : ℂ) : Jac A :=
  ⟨2*x*w-x^2*↑n*φ v*x^n.pred,2*x^2*y⟩

def third (x y w : A.carrier) (N n : ℕ) (v a p u q r : ℂ) : Jac A :=
  ⟨-φ a*w-(y-φ a*x)*↑n*φ v*x^n.pred-
    (↑N*φ p*x^N.pred+(↑N+1)*φ u*x^N)*y-
    ((↑N+1)*φ q*x^N+(↑N+2)*φ r*x^(N+1)),
    w+2*(y-φ a*x)*y-(φ p*x^N+φ u*x^(N+1))⟩

def along (x y w : A.carrier) (N n : ℕ) (v a p u q r : ℂ) : Flux A :=
  atWord v ((y-φ a*x)*x^n)+atWord a (x*w)+atWord p (x^N*y)+
    atWord u (x^(N+1)*y)+atWord q (x^(N+1))+atWord r (x^(N+2))

abbrev Core (x y w : A.carrier) (N n : ℕ) (v a p u q r : ℂ)
    (F G H : A.carrier →ₗ[ℂ] E) :=
  Null empty (second x y w n v) (third x y w N n v a p u q r) F G H

set_option maxHeartbeats 1200000 in
theorem Main.lift (f : Main A x y w N n v a p u q r) (hD : Leibniz D)
    (hS : S ∈ maximal A) (hT : T ∈ maximal A)
    (h₂ : (second x y w n v).apply S T = atWord v (x^(n+2)) D)
    (h₃ : (third x y w N n v a p u q r).apply S T = along x y w N n v a p u q r D) :
    Lifts A D := by
  let Z := 2*y*T-φ v*vel x S n-φ (D v)*x^n
  have hx := Deep.start f.gen.left hS
  have hy := Deep.start f.gen.right hT
  apply binary f.gen (e := N+2) f.cut f.dim hD S T
  apply lengthBound _ (v := v) (a := a) (p := p) (u := u) (q := q) (r := r)
    (Z := tau A w Z) f.hi (Deep.zero f.cut (hx.pow _)) (Deep.zero f.cut ((hx.pow _).mul hy))
  · refine TrivSqZeroExt.ext f.kill ?_
    simp only [tau_vel,snd_mul,fst_mul,tau_fst,tau_snd,smul_eq_mul,Z,snd_zero,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,vel,Nat.pred_succ,Nat.cast_ofNat]
    simp only [Jac.apply,second,atWord_apply] at h₂
    linear_combination h₂
  · refine TrivSqZeroExt.ext f.rel ?_
    simp only [tau_vel,snd_mul,fst_mul,tau_fst,tau_snd,smul_eq_mul,Z,twF,twS,snd_add,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,vel,Nat.pred_succ,Nat.cast_ofNat]
    ring
  refine TrivSqZeroExt.ext f.prod ?_
  simp only [rhs,tau_vel,snd_mul,fst_mul,tau_fst,tau_snd,twF,twS,smul_eq_mul,snd_add,Z,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,vel,Nat.pred_succ,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  simp only [Jac.apply,third,along,LinearMap.add_apply,atWord_apply] at h₃
  linear_combination h₃

def shift (x y : A.carrier) (a : ℂ) (G H : A.carrier →ₗ[ℂ] E) (i : ℕ) :=
  G (x^(i+2))+H ((y-φ a*x)*x^i)

theorem Main.test (f : Main A x y w N n v a p u q r)
    (step : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (F G H : A.carrier →ₗ[ℂ] E),
      Core x y w N n v a p u q r F G H →
      Thin (read v a p u q r (shift x y a G H n) (H (x*w))
        (H (x^N*y)) (H (x^(N+1)*y)) (H (x^(N+1))) (H (x^(N+2))))) :
    OneDirection A := by
  apply Obstruction.test empty (second x y w n v) (third x y w N n v a p u q r)
    0 (atWord v (x^(n+2))) (along x y w N n v a p u q r)
    (fun _ hD _ _ hS hT _ ↦ f.lift hD hS hT)
  intro E _ _ F G H hk
  apply (step F G H hk).congr
  intro D _
  simp only [read,shift,along,LinearMap.zero_apply,LinearMap.add_apply,atWord_apply,
    map_add H,map_zero,push,zero_add]
  module

theorem evaluate (hk : Core x y w N n v a p u q r F G H)
    (hS : S ∈ maximal A) (hT : T ∈ maximal A) {g h : A.carrier}
    (hg : (second x y w n v).apply S T = g)
    (hh : (third x y w N n v a p u q r).apply S T = h) : G g+H h = 0 := by
  have he := hk _ _ hS hT
  rw [hg,hh] at he
  simpa [empty,Jac.apply] using he
end Last
end Obstruction
end HilbertModality.Binary.Lifting
