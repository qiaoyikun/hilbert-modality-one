import HilbertModality.BinaryTripleDrop

/-! Jacobian equations for a scalar tail after a single layer of dimension two. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {D : ℂ →+ ℂ} {a b d l : ℂ}
local notation (name := phiCMForm) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}
variable {u v t g p q : ℂ}

namespace Tail
variable {F G H : A.carrier →ₗ[ℂ] E} {S T : A.carrier}

namespace Middle2

structure Main (A : LocalModel) (x y : A.carrier) (s : ℕ)
    (l d g a b u p v : ℂ) : Prop where
  band : Band A x y s d a b 0 u ((l-a)*d) p v
  cut : maximal A^(s+5) = ⊥
  dim : finrank ℂ A.carrier = s+11
  rel : x^2*y^2 = algebraMap ℂ A.carrier l*(x^3*y)+
    algebraMap ℂ A.carrier d*x^(s+3)+algebraMap ℂ A.carrier g*x^(s+4)

theorem leading (f : Frame A x y 4 (s+4)) (hs : 2 ≤ s) (hr : layerRank A 4 = 2) :
    ∃ l d g, x^2*y^2 = φ l*(x^3*y)+φ d*x^(s+3)+φ g*x^(s+4) ∧
      x^3*y^2 = φ d*x^(s+4) ∧ x^2*y^3 = φ l*φ d*x^(s+4) := by
  obtain ⟨C,hc,V,hv,he⟩ := f.quad (m := 2) (by decide) hr
    (i := s+1) (by omega) (Or.inl (by omega))
  obtain ⟨l,U,_,rfl⟩ := split_series hc
  obtain ⟨d,W,hw,rfl⟩ := split_series hv
  obtain ⟨g,T,_,rfl⟩ := split_series hw
  have h₁ : x^2*y^2 = φ l*(x^3*y)+φ d*x^(s+3)+φ g*x^(s+4) := by
    linear_combination he+U*f.cross+T*f.stop
  have h₂ : x^3*y^2 = φ d*x^(s+4) := by
    linear_combination x*h₁+φ l*f.cross+φ g*f.stop
  refine ⟨l,d,g,h₁,h₂,?_⟩
  linear_combination y*h₁+φ l*h₂+φ d*f.mix (by omega : 4 ≤ s+3)+φ g*f.mix (i := s+4) (by omega)

theorem obtainMain (f : Frame A x y 4 (s+4)) (hs : 2 ≤ s)
    (hr : layerRank A 4 = 2) (hd : finrank ℂ A.carrier = s+11) :
    ∃ l d g a b u p v, Main A x y s l d g a b u p v := by
  obtain ⟨l,d,g,h₁,h₂,h₃⟩ := leading f hs hr
  obtain ⟨U,hu,V,hv,W,hw,he⟩ := f.cubic (Ideal.pow_mem_pow f.gen.right 3)
  obtain ⟨a,T,ht,rfl⟩ := split_series hu
  obtain ⟨t,X,hX,rfl⟩ := split_series ht
  obtain ⟨z,X,_,rfl⟩ := split_series hX
  obtain ⟨b,Y,hY,rfl⟩ := split_series hv
  obtain ⟨c,Y,_,rfl⟩ := split_series hY
  have hi : x^(s-1)*x^5 = x^(s+4) := by rw [← pow_add];congr 1;omega
  have hh : x^5*(W-φ ((l-a)*d)*x^(s-1)) = 0 := by
    rw [map_mul,map_sub]
    linear_combination -x^2*he+h₃-φ a*h₂-
      ((φ t+x*(φ z+x*X))*y+(φ b+x*(φ c+x*Y)))*f.cross-(φ l-φ a)*φ d*hi
  obtain ⟨Z,hZ,h₀⟩ := f.term
    (sub_mem hw (mul_mem ((series A x).algebraMap_mem _) (pow_mem (series_x _ _) _)))
    hh (by omega : s+5 ≤ s+4+1)
  obtain ⟨p,R,hR,rfl⟩ := split_series hZ
  obtain ⟨v,Q,_,rfl⟩ := split_series hR
  refine ⟨l,d,g,a,b,c+t*l,p+t*d,v+t*g+z*d,⟨f.gen,hs,f.stop,f.cross,h₂,?_⟩,
    f.cut,hd,h₁⟩
  have hi' : x^(s-1)*x^3 = x^(s+2) := by rw [← pow_add];congr 1;omega
  simp only [poly,map_add,map_zero,map_mul]
  rw [map_mul] at h₀
  linear_combination he+φ t*h₁+φ z*h₂+x^3*h₀+φ (l-a)*φ d*hi'+
    (X*y+Y)*f.cross+Q*f.stop

theorem middleSize {B : Type} [CommRing B] (ψ : ℂ →+* B) {X Y : B}
    (hx : X^(s+5) = 0) (hz : X^(4)*Y = 0)
    (hw : X^2*Y^2 = ψ l*(X^3*Y)+ψ d*X^(s+3)+ψ g*X^(s+4))
    (hy : Y^3 = poly ψ X Y s a b t u q p v) :
    BoundSize ψ {X,Y} (s+11) := by
  let len : Fin 3 → ℕ := ![s+5,4,2]
  let col : Fin 3 → B := ![1,Y,Y^2]
  have pure (i : ℕ) : Known ψ X len col (X^i) := by
    by_cases hi : i < s+5
    · exact .pure 0 rfl hi
    rw [pow_eq_zero_of_le (not_lt.mp hi) hx]
    exact .zero
  have mix (i : ℕ) : Known ψ X len col (X^i*Y) := by
    by_cases hi : i < 4
    · exact .word 1 _ hi
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hi)
    rw [pow_add,mul_assoc,hz,mul_zero];exact .zero
  have one : Known ψ X len col (X*Y^2) := by
    simpa only [pow_one] using Known.word (ψ := ψ) (X := X) (col := col)
      (len := len) 2 1 (by simp [len])
  have two : Known ψ X len col (X^2*Y^2) := by
    rw [hw];exact .add (.add (.mul _ (mix _)) (.mul _ (pure _))) (.mul _ (pure _))
  refine columns ψ X Y len col (by simp [Fin.sum_univ_succ,len])
    (.start 0 (Nat.succ_pos _)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^(s+5)*1);rw [hx,zero_mul];exact .zero
    · change Known _ _ _ _ (X^(4)*Y);rw [hz];exact .zero
    exact two
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1);rw [mul_one];exact .start 1 (by simp [len])
  · change Known _ _ _ _ (Y*Y);rw [← sq];exact .start 2 (by simp [len])
  change Known _ _ _ _ (Y*Y^2);rw [← pow_succ',hy]
  exact .add (.add (.add (.add (.add (.add (.mul _ one) (.mul _ (mix _))) (.mul _ two))
    (.mul _ (mix _))) (.mul _ (pure _))) (.mul _ (pure _))) (.mul _ (pure _))

def next (x y : A.carrier) (s : ℕ) (l d g : ℂ) : Jac A :=
  ⟨2*x*y^2-3*φ l*(x^2*y)-(↑s+3)*φ d*x^(s+2)-(↑s+4)*φ g*x^(s+3),
    2*x^2*y-φ l*x^3⟩

def middle (x y : A.carrier) (s : ℕ) (l d g : ℂ) : Flux A :=
  atWord l (x^3*y)+atWord d (x^(s+3))+atWord g (x^(s+4))

abbrev Core (x y : A.carrier) (s : ℕ) (l d g a b u p v : ℂ)
    (F G H : A.carrier →ₗ[ℂ] E) :=
  Null (first x y 3) (next x y s l d g) (cubic x y s a b 0 u ((l-a)*d) p v) F G H

def read (l d g a b u p v : ℂ) (N J V K L U R Z : E) (D : ℂ →+ ℂ) : E :=
  D l • N+D d • J+D g • V+D a • K+D b • L+D u • U+D p • R+D v • Z

theorem Main.lift (f : Main A x y s l d g a b u p v) (hD : Leibniz D)
    (hS : S ∈ maximal A) (_hT : T ∈ maximal A)
    (h₁ : (first x y 3).apply S T = 0)
    (h₂ : (next x y s l d g).apply S T = middle x y s l d g D)
    (h₃ : (cubic x y s a b 0 u ((l-a)*d) p v).apply S T =
      along x y s a b 0 u ((l-a)*d) p v D) :
    Lifts A D := by
  apply binary f.band.gen (e := s+4) f.cut f.dim hD S T
  apply middleSize _ (l := l) (d := d) (g := g) _ (first_eq f.band.xy h₁) _
    (cubic_eq hD f.band.eq h₃)
  · exact Deep.zero f.cut ((Deep.start f.band.gen.left hS).pow _)
  refine TrivSqZeroExt.ext f.rel ?_
  simp only [tau_vel,snd_mul,fst_mul,tau_fst,tau_snd,twF,twS,smul_eq_mul,snd_add,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,vel,Nat.pred_succ,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  simp only [Jac.apply,next,middle,LinearMap.add_apply,atWord_apply] at h₂
  linear_combination h₂

theorem Main.test (f : Main A x y s l d g a b u p v)
    (step : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (F G H : A.carrier →ₗ[ℂ] E),
      Core x y s l d g a b u p v F G H →
      Thin (read l d g a b u p v (G (x^3*y)+d • H (x^(s+2)))
        (G (x^(s+3))+(l-a) • H (x^(s+2))) (G (x^(s+4))) (H (x*y^2)-d • H (x^(s+2)))
        (H (x^2*y)) (H (x^3*y)) (H (x^(s+3))) (H (x^(s+4))))) :
    OneDirection A := by
  apply Obstruction.test (first x y 3) (next x y s l d g)
    (cubic x y s a b 0 u ((l-a)*d) p v)
    0 (middle x y s l d g) (along x y s a b 0 u ((l-a)*d) p v)
    (fun _ hD _ _ ↦ f.lift hD)
  intro E _ _ F G H hk
  apply (step F G H hk).congr
  intro D hD
  simp only [read,middle,along,LinearMap.zero_apply,LinearMap.add_apply,atWord_apply,
    map_add F,map_add G,map_add H,map_zero,push,zero_add,hD (l-a) d,map_sub D,zero_mul]
  module

namespace Main
variable (f : Main A x y s l d g a b u p v) (hk : Core x y s l d g a b u p v F G H)
include f hk

theorem dx :
    G (φ (-l)*(x^3*y)+φ (-(↑s+1)*d)*x^(s+3)+φ (-(↑s+2)*g)*x^(s+4))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply x 0) = 0 := by
  have h₁ : (first x y 3).apply x 0 = 0 := by
    simp only [Jac.apply,first,Nat.cast_ofNat]
    linear_combination 4*f.band.xy
  have h₂ : (next x y s l d g).apply x 0 =
      φ (-l)*(x^3*y)+φ (-(↑s+1)*d)*x^(s+3)+φ (-(↑s+2)*g)*x^(s+4) := by
    simp only [Jac.apply,next,map_mul,map_neg,map_natCast,map_ofNat,map_add,map_one]
    linear_combination 2*f.rel
  simpa only [h₁,h₂,map_zero,zero_add] using hk x 0 f.band.gen.left (zero_mem _)

theorem dy :
    G (φ l*(x^3*y)+φ (2*d)*x^(s+3)+φ (2*g)*x^(s+4))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply 0 y) = 0 := by
  have h₁ : (first x y 3).apply 0 y = 0 := by simp [Jac.apply,first,f.band.xy]
  have h₂ : (next x y s l d g).apply 0 y =
      φ l*(x^3*y)+φ (2*d)*x^(s+3)+φ (2*g)*x^(s+4) := by
    simp only [Jac.apply,next,map_mul,map_ofNat]
    linear_combination 2*f.rel
  simpa only [h₁,h₂,map_zero,zero_add] using hk 0 y (zero_mem _) f.band.gen.right

theorem tilt :
    G (φ (2*a*l+2*b-3*l^2)*(x^3*y)+φ (3*l*d)*x^(s+3)+φ ((2*a-3*l)*g+2*p)*x^(s+4))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply y 0) -
      (4*d) • H ((cubic x y s a b 0 u ((l-a)*d) p v).apply 0 (x^s)) = 0 := by
  let T := -(φ (4*d)*x^s)
  have hl := f.band.long
  have ht : T ∈ maximal A := Submodule.neg_mem _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ f.band.gen.left s (by omega)))
  have h₁ : (first x y 3).apply y T = 0 := by
    simp only [Jac.apply,first,T,map_mul,map_ofNat,Nat.cast_ofNat]
    linear_combination 4*f.band.top
  have h₂ : (next x y s l d g).apply y T =
      φ (2*a*l+2*b-3*l^2)*(x^3*y)+φ (3*l*d)*x^(s+3)+φ ((2*a-3*l)*g+2*p)*x^(s+4) := by
    have he := f.band.one
    simp only [Jac.apply,next,T,map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat] at he ⊢
    linear_combination 2*he+(2*φ a-3*φ l)*f.rel-
      ((↑s+3)*φ d+8*φ d)*f.band.erase (by omega : 4 ≤ s+2)-
      (↑s+4)*φ g*f.band.erase (by omega : 4 ≤ s+3)
  have hh (j : Jac A) : j.apply y T = j.apply y 0-φ (4*d)*j.apply 0 (x^s) := by
    unfold Jac.apply T;ring
  have h := hk y T f.band.gen.right ht
  rw [h₁,h₂,hh,map_zero,zero_add,map_sub H,push,← add_sub_assoc] at h
  exact h

theorem highX (U : A.carrier) :
    G (U*(φ (-(↑s+1)*d)*x^(s+4)))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply (x^2*U) 0) = 0 := by
  have h₁ : (first x y 3).apply (x^2*U) 0 = 0 := by
    simp only [Jac.apply,first,Nat.cast_ofNat];linear_combination 4*x*U*f.band.xy
  have h₂ : (next x y s l d g).apply (x^2*U) 0 = U*(φ (-(↑s+1)*d)*x^(s+4)) := by
    simp only [Jac.apply,next,map_neg,map_add,map_mul,map_one,map_natCast]
    linear_combination 2*U*f.band.top-3*φ l*U*f.band.xy-(↑s+4)*φ g*U*f.band.cut
  simpa only [h₁,h₂,map_zero,zero_add] using hk (x^2*U) 0
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ f.band.gen.left _ (by decide))) (zero_mem _)

theorem highY (U : A.carrier) :
    G (U*(φ (2*d)*x^(s+4)))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply 0 (x*y*U)) = 0 := by
  have h₁ : (first x y 3).apply 0 (x*y*U) = 0 := by
    simp only [Jac.apply,first];linear_combination x*U*f.band.xy
  have h₂ : (next x y s l d g).apply 0 (x*y*U) = U*(φ (2*d)*x^(s+4)) := by
    simp only [Jac.apply,next,map_mul,map_ofNat]
    linear_combination 2*U*f.band.top-φ l*U*f.band.xy
  simpa only [h₁,h₂,map_zero,zero_add] using hk 0 (x*y*U) (zero_mem _)
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ f.band.gen.right))

theorem highSq (U : A.carrier) :
    G (U*(φ (l*d)*x^(s+4)))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply 0 (y^2*U)) = 0 := by
  have h₁ : (first x y 3).apply 0 (y^2*U) = 0 := by
    simp only [Jac.apply,first];linear_combination y*U*f.band.xy
  have h₂ : (next x y s l d g).apply 0 (y^2*U) = U*(φ (l*d)*x^(s+4)) := by
    have hh := f.band.two
    simp only [Jac.apply,next,map_mul,map_add,map_sub] at hh ⊢
    linear_combination 2*U*hh-φ l*U*f.band.top
  simpa only [h₁,h₂,map_zero,zero_add] using hk 0 (y^2*U) (zero_mem _)
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ f.band.gen.right _ (by decide)))

theorem highT (U : A.carrier) :
    G (U*(φ (-l)*x^(s+4)))+
      H ((cubic x y s a b 0 u ((l-a)*d) p v).apply 0 (x^(s+1)*U)) = 0 := by
  have hs := f.band.long
  have h₁ : (first x y 3).apply 0 (x^(s+1)*U) = 0 := by
    simp only [Jac.apply,first];linear_combination U*f.band.cut
  have h₂ : (next x y s l d g).apply 0 (x^(s+1)*U) = U*(φ (-l)*x^(s+4)) := by
    simp only [Jac.apply,next,map_neg]
    linear_combination 2*U*f.band.erase (by omega : 4 ≤ s+3)
  simpa only [h₁,h₂,map_zero,zero_add] using hk 0 (x^(s+1)*U) (zero_mem _)
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ f.band.gen.left _ (by omega)))
end Main

variable {N : E}

structure Rules (s : ℕ) (l d g a b u p v : ℂ) (N J V K L U R Z : E) : Prop where
  X : l • N+((↑s+1)*d) • J+((↑s+2)*g) • V+a • K+(2*b) • L+(3*u) • U+
    ((↑s+3)*p) • R+((↑s+4)*v) • Z = 0
  Y : l • N+(2*d) • J+(2*g) • V+a • K+(2*b) • L+(2*u) • U+(3*p) • R+(3*v) • Z = 0
  G : (2*a*l+2*b-3*l^2) • N+(3*l*d) • J+((2*a-3*l)*g+2*p) • V-(a^2+2*b) • K-
    (a*b) • L+(-(a+3*l)*u+((↑s+2)*(a-l)+8*a-12*l)*d*eta s) • U+
    (-a*p+u*d-12*eta s*d^2) • R+
    (-a*v-(3*u+12*d*eta s)*g-12*d^2*theta s) • Z = 0
  X₁ : ((↑s+1)*d) • V+(a*l+2*b) • U+(((↑s+2)*l-(↑s+1)*a)*d) • R+
    ((↑s+3)*p+a*g) • Z = 0
  Y₁ : (2*d) • V+(a*l+2*b) • U+((3*l-2*a)*d) • R+(3*p+a*g) • Z = 0
  W : (l*d) • V+((a^2+2*b)*l+a*b) • U+((a*l+2*b)*d) • R+
    ((a^2+2*b)*g+a*p+2*u*d) • Z = 0
  T : l • V+b • R+(u-3*d*eta s) • Z = 0
  X₂ : (((↑s+2)*l-(↑s+1)*a)*d) • Z = 0
  Y₂ : ((3*l-2*a)*d) • Z = 0
  W₂ : ((a*l+2*b)*d) • Z = 0
  T₂ : b • Z = 0

set_option maxHeartbeats 3800000 in
theorem Main.rules (f : Main A x y s l d g a b u p v)
    (hk : Core x y s l d g a b u p v F G H) :
    Rules s l d g a b u p v (G (x^3*y)+d • H (x^(s+2)))
      (G (x^(s+3))+(l-a) • H (x^(s+2))) (G (x^(s+4))) (H (x*y^2)-d • H (x^(s+2)))
      (H (x^2*y)) (H (x^3*y)) (H (x^(s+3))) (H (x^(s+4))) := by
  have hX := f.dx hk
  have hY := f.dy hk
  have hG := f.tilt hk
  have h₁ := f.highX hk 1
  have k₁ := f.highY hk 1
  have w₁ := f.highSq hk 1
  have t₁ := f.highT hk 1
  have h₂ := f.highX hk x
  have k₂ := f.highY hk x
  have w₂ := f.highSq hk x
  have t₂ := f.highT hk x
  have hh (c : ℂ) : x*(φ c*x^(s+4)) = 0 := by
    rw [mul_left_comm,← pow_succ',f.band.cut,mul_zero]
  simp only [hh,map_zero,zero_add] at h₂ k₂ w₂ t₂
  rw [mul_right_comm,← sq] at k₂
  rw [mul_comm (y^2)] at w₂
  rw [← pow_succ] at h₂ t₂
  simp only [one_mul,mul_one,dilateX,f.band.dilateY,f.band.tilt,f.band.trans,
    f.band.dxOne,f.band.dyOne,f.band.dxTwo,f.band.dyTwo,f.band.quad,f.band.quadOne,
    f.band.transOne,f.band.transTwo,poly,f.rel,map_add H,map_add G,push,zero_smul,zero_add,
    add_zero,mul_zero,zero_mul,map_zero] at hX hY hG h₁ k₁ w₁ t₁ h₂ k₂ w₂ t₂
  constructor
  · linear_combination (norm := module) -hX
  · linear_combination (norm := module) hY
  · linear_combination (norm := module) hG
  · linear_combination (norm := module) -h₁
  · linear_combination (norm := module) k₁
  · linear_combination (norm := module) w₁
  · linear_combination (norm := module) -t₁
  · linear_combination (norm := module) -h₂
  · linear_combination (norm := module) k₂
  · linear_combination (norm := module) w₂
  linear_combination (norm := module) -t₂
end Middle2
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
