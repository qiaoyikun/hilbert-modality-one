import HilbertModality.BinaryCubicTail
import HilbertModality.BinaryTwoCubicBounds
import HilbertModality.BinaryQuarticPlateau

/-! Direct scalar drop from a plateau of threes of length two or three. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {D : ℂ →+ ℂ} {a b d : ℂ}
local notation (name := phiCDFrame) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}
variable {u v t p q i : ℂ}

namespace Tail
variable {m : ℕ} {S T : A.carrier}

structure Drop (A : LocalModel) (x y : A.carrier) (m s : ℕ) (d : ℂ) : Prop where
  gen : Gen A x y
  long : 2 ≤ s
  small : m = 2 ∨ m = 3
  cut : maximal A^(s+m+2) = ⊥
  dim : finrank ℂ A.carrier = s+3*m+3
  cross : x^(m+1)*y = 0
  top : x^m*y^2 = algebraMap ℂ A.carrier d*x^(s+m+1)

structure Direct (A : LocalModel) (x y : A.carrier) (m s : ℕ)
    (d a b t u q p v : ℂ) : Prop extends Drop A x y m s d where
  eq : y^3 = poly (algebraMap ℂ A.carrier) x y s a b t u q p v

theorem Drop.stop (f : Drop A x y m s d) : x^(s+m+2) = 0 :=
  (f.gen.vanish (e := s+m+1) f.cut).1

theorem Drop.xy (f : Drop A x y m s d) {i : ℕ} (hi : m < i) : x^i*y = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add,mul_assoc,f.cross,mul_zero]

theorem Direct.band (f : Direct A x y m s d a b t u q p v) :
    Band A x y s d a b t u q p v := by
  have hm := f.small
  refine ⟨f.gen,f.long,pow_eq_zero_of_le (by omega : s+m+2 ≤ s+5) f.toDrop.stop,
    f.toDrop.xy (by omega),?_,f.eq⟩
  rcases hm with rfl|rfl
  · have he := f.toDrop.stop
    change x^(s+4) = 0 at he
    rw [he,mul_zero];linear_combination y*f.cross
  exact f.top

theorem Direct.prev (f : Direct A x y m s d a b t u q p v) :
    x^(m-1)*y^3 = φ (a*d+q)*x^(s+m+1) := by
  rcases f.small with rfl|rfl
  · have he := f.toDrop.stop
    change x^(s+4) = 0 at he
    have hh := f.band.one
    rw [f.top,f.cross,he] at hh
    change x^1*y^3 = φ (a*d+q)*x^(s+3)
    rw [map_add,map_mul,pow_one]
    linear_combination hh
  exact f.band.two

theorem Direct.endThird (f : Direct A x y m s d a b t u q p v) : x^m*y^3 = 0 := by
  linear_combination y*f.top+φ d*f.toDrop.xy (by omega : m < s+m+1)

theorem directSize {B : Type} [CommRing B] (ψ : ℂ →+* B) {X Y : B}
    (hm : 2 ≤ m) (hx : X^(s+m+2) = 0) (hz : X^(m+1)*Y = 0)
    (hw : X^m*Y^2 = ψ d*X^(s+m+1)) (hy : Y^3 = poly ψ X Y s a b t u q p v) :
    BoundSize ψ {X,Y} (s+3*m+3) := by
  let len : Fin 3 → ℕ := ![s+m+2,m+1,m]
  let col : Fin 3 → B := ![1,Y,Y^2]
  have pure (i : ℕ) : Known ψ X len col (X^i) := by
    by_cases hi : i < s+m+2
    · exact .pure 0 rfl hi
    rw [pow_eq_zero_of_le (not_lt.mp hi) hx]
    exact .zero
  have mix (i : ℕ) : Known ψ X len col (X^i*Y) := by
    by_cases hi : i < m+1
    · exact .word 1 _ hi
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hi)
    rw [pow_add,mul_assoc,hz,mul_zero];exact .zero
  have one : Known ψ X len col (X*Y^2) := by
    simpa only [pow_one] using Known.word (ψ := ψ) (X := X) (col := col)
      (len := len) 2 1 (by simp [len];omega)
  have two : Known ψ X len col (X^2*Y^2) := by
    rcases eq_or_lt_of_le hm with rfl|hl
    · rw [hw];exact .mul _ (pure _)
    exact .word 2 _ hl
  refine columns ψ X Y len col (by simp [Fin.sum_univ_succ,len];omega)
    (.start 0 (Nat.succ_pos _)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^(s+m+2)*1);rw [hx,zero_mul];exact .zero
    · change Known _ _ _ _ (X^(m+1)*Y);rw [hz];exact .zero
    change Known _ _ _ _ (X^m*Y^2);rw [hw];exact .mul _ (pure _)
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1);rw [mul_one];exact .start 1 (by simp [len])
  · change Known _ _ _ _ (Y*Y);rw [← sq];exact .start 2 (by simp [len];omega)
  change Known _ _ _ _ (Y*Y^2);rw [← pow_succ',hy]
  exact .add (.add (.add (.add (.add (.add (.mul _ one) (.mul _ (mix _))) (.mul _ two))
    (.mul _ (mix _))) (.mul _ (pure _))) (.mul _ (pure _))) (.mul _ (pure _))

def second (x y : A.carrier) (m s : ℕ) (d : ℂ) : Jac A :=
  ⟨↑m*x^(m-1)*y^2-(↑s+↑m+1)*φ d*x^(s+m),2*x^m*y⟩

abbrev Kernel (x y : A.carrier) (m s : ℕ) (d a b t u q p v : ℂ)
    (F G H : A.carrier →ₗ[ℂ] E) :=
  Null (first x y m) (second x y m s d) (cubic x y s a b t u q p v) F G H

theorem Direct.lift (f : Direct A x y m s d a b t u q p v) (hD : Leibniz D)
    (hS : S ∈ maximal A) (_hT : T ∈ maximal A)
    (h₁ : (first x y m).apply S T = 0)
    (h₂ : (second x y m s d).apply S T = atWord d (x^(s+m+1)) D)
    (h₃ : (cubic x y s a b t u q p v).apply S T = along x y s a b t u q p v D) :
    Lifts A D := by
  apply binary f.gen (e := s+m+1) f.cut f.dim hD S T
  have hm := f.small
  apply directSize _ (d := d) (by omega) _ (first_eq f.cross h₁) _ (cubic_eq hD f.eq h₃)
  · exact Deep.zero f.cut ((Deep.start f.gen.left hS).pow _)
  refine TrivSqZeroExt.ext f.top ?_
  simp only [tau_vel,snd_mul,fst_mul,tau_fst,tau_snd,twF,twS,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,vel,Nat.pred_succ,Nat.pred_eq_sub_one,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  simp only [Jac.apply,second,atWord_apply] at h₂
  linear_combination h₂

def reading (d a b t u q p v : ℂ) (J K L M P Q R Z : E) (D : ℂ →+ ℂ) : E :=
  D d • J+D a • K+D b • L+D t • M+D u • P+D q • Q+D p • R+D v • Z

theorem Direct.test (f : Direct A x y m s d a b t u q p v)
    (step : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (F G H : A.carrier →ₗ[ℂ] E),
      Kernel x y m s d a b t u q p v F G H →
      Thin (reading d a b t u q p v (G (x^(s+m+1))) (H (x*y^2)) (H (x^2*y)) (H (x^2*y^2))
        (H (x^3*y)) (H (x^(s+2))) (H (x^(s+3))) (H (x^(s+4))))) :
    OneDirection A := by
  apply Obstruction.test (first x y m) (second x y m s d) (cubic x y s a b t u q p v)
    0 (atWord d (x^(s+m+1))) (along x y s a b t u q p v)
    (fun _ hD _ _ ↦ f.lift hD)
  intro E _ _ F G H hk
  apply (step F G H hk).congr
  intro D _
  simp only [reading,along,LinearMap.zero_apply,LinearMap.add_apply,atWord_apply,
    map_add,map_zero,push,zero_add,add_assoc]

theorem prep (ha : HasHilbert A ([1,2] ++ block 3 m ++ block 1 s)) (hs : 2 ≤ s)
    (hm : m = 2 ∨ m = 3) :
    ∃ x y d, Drop A x y m s d ∧ Ready A x 2 ∧ x^(s+m+1) ≠ 0 := by
  have hd : lastDegree ([1,2] ++ block 3 m ++ block 1 s) = s+m+1 := by
    simp [lastDegree,block];omega
  have hr : layerRank A 3 = 3 := by
    rw [ha.2.2.2];apply Adapt.segment <;> simp
    omega
  have ht : layerRank A (m+1+1) = 1 := by
    rw [ha.2.2.2,← List.append_nil ([1,2] ++ _ ++ _)]
    apply Adapt.segment <;> simp [block]
    omega
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [hd] at hn he
  obtain ⟨x,y,g⟩ := generators ha
  obtain ⟨x,y,g,hx,h⟩ := select g he hn (n := 2) hr.le
  have hp := Scalar.principal g.left hn (d := m+1) ht (Pivot.alive g hn h (by omega))
  obtain ⟨y,g,hy⟩ := Scalar.shear g hp
  have hh := Scalar.in_top g.left (by omega : m+1+1 ≤ s+m+1) (Scalar.powers g hp hy) h
    (mixed g m 2) (by linear_combination y*hy)
  have hu : finrank ℂ (powerSpace A (s+m+1)) = 1 := by
    rw [ha.power_rank]
    rw [show s+m+1 = ([1,2] ++ block 3 m).length+(s-1) by simp [block];omega,
      List.drop_append,block,List.drop_replicate,show s-(s-1) = 1 by omega]
    rfl
  obtain ⟨d,hd'⟩ := proportional hu (Ideal.pow_mem_pow g.left _) h hh
  exact ⟨x,y,d,⟨g,hs,hm,hn,by rw [ha.finrank_sum];simp [block,List.sum_replicate];omega,
    hy,hd'.symm⟩,hx,h⟩

theorem Drop.cubic (f : Drop A x y m s d) (hr : Ready A x 2)
    (hx : x^(s+m+1) ≠ 0) :
    ∃ U ∈ series A x, ∃ V ∈ series A x, ∃ W ∈ series A x,
      y^3 = x*U*y^2+x^2*V*y+x^(s+2)*W := by
  obtain ⟨w,hw,he⟩ := hr.factor (k := 1) (Ideal.pow_mem_pow f.gen.right 3)
  obtain ⟨P,hp,V,hv,U,hu,rfl⟩ := hr.three f.gen f.cut hw
  rw [pow_one] at he
  obtain ⟨i,W,hW,hW',rfl⟩ := series_term f.gen.left f.stop hp
  have hh : x^(m+3+i)*W = 0 := by
    rw [pow_add,pow_add x m 3]
    have hz := f.cross
    rw [pow_succ] at hz
    linear_combination x^m*he+y*f.top+φ d*f.xy (by omega : m < s+m+1)-
      (V*x+U*y)*hz
  rw [hW.mul_left_eq_zero] at hh
  have hs := f.long
  have hi : s-1 ≤ i := by
    by_contra! he
    exact hx (pow_eq_zero_of_le (by omega : m+3+i ≤ s+m+1) hh)
  refine ⟨U,hu,V,hv,x^(i-(s-1))*W,mul_mem (pow_mem (series_x _ _) _) hW',?_⟩
  rw [← mul_assoc (x^(s+2)),← pow_add,show s+2+(i-(s-1)) = i+3 by omega,pow_add]
  linear_combination -he

theorem direct2 (ha : HasHilbert A ([1,2] ++ block 3 2 ++ block 1 s)) (hs : 2 ≤ s) :
    ∃ x y d a b q p, Direct A x y 2 s d a b 0 0 q p 0 := by
  obtain ⟨x,y,d,f,hr,hx⟩ := prep ha hs (.inl rfl)
  obtain ⟨U,hu,V,hv,W,hw,he⟩ := f.cubic hr hx
  obtain ⟨a,T,ht,rfl⟩ := split_series hu
  obtain ⟨t,X,_,rfl⟩ := split_series ht
  obtain ⟨b,Y,_,rfl⟩ := split_series hv
  obtain ⟨q,W,hw',rfl⟩ := split_series hw
  obtain ⟨p,Z,_,rfl⟩ := split_series hw'
  refine ⟨x,y,d,a,b,q,p+t*d,f,?_⟩
  simp only [poly,map_zero,map_add,map_mul]
  linear_combination he+φ t*f.top+(X*y+Y)*f.cross+Z*f.stop

theorem direct3 (ha : HasHilbert A ([1,2] ++ block 3 3 ++ block 1 s)) (hs : 2 ≤ s) :
    ∃ x y d a b t u q p v, Direct A x y 3 s d a b t u q p v := by
  obtain ⟨x,y,d,f,hr,hx⟩ := prep ha hs (.inr rfl)
  obtain ⟨U,hu,V,hv,W,hw,he⟩ := f.cubic hr hx
  obtain ⟨a,t,g,X,rfl⟩ := Four.coefficients3 hu
  obtain ⟨b,Y,hy,rfl⟩ := split_series hv
  obtain ⟨u,Y,_,rfl⟩ := split_series hy
  obtain ⟨q,p,v,Z,rfl⟩ := Four.coefficients3 hw
  refine ⟨x,y,d,a,b,t,u,q,p,v+g*d,f,?_⟩
  simp only [poly,map_zero,map_add,map_mul]
  linear_combination he+φ g*f.top+(X*y+Y)*f.cross+Z*f.stop
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
