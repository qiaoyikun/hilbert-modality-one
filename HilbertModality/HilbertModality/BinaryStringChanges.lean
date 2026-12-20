import HilbertModality.BinaryTwoStrings

/-! Generator changes in the binary table with a single short string. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n s : ℕ} {a b c d : ℂ}
local notation (name := phiBFRes) "φ" => algebraMap ℂ A.carrier

namespace Adapt
open Pivot
variable {i : ℕ} {U V C P T : A.carrier}

def Res (A : LocalModel) (x U : A.carrier) (u : ℂ) : Prop :=
  ∀ z : A.carrier, x*z = 0 → U*z = algebraMap ℂ A.carrier u*z

namespace Res
variable {u v : ℂ}

theorem const (u : ℂ) : Res A x (φ u) u := fun _ _ ↦ rfl

theorem one : Res A x 1 1 := by rw [← map_one φ];exact const 1

theorem zero : Res A x 0 0 := by rw [← map_zero φ];exact const 0

theorem choose (hx : x ∈ maximal A) (hs : U ∈ series A x) (hu : IsUnit U) :
    ∃ u : ℂ, u ≠ 0 ∧ Res A x U u := by
  obtain ⟨u,v,_,rfl⟩ := split_series hs
  refine ⟨u,?_,fun z hz ↦ ?_⟩
  · intro he
    rw [he,map_zero,zero_add] at hu
    exact (show ¬ IsUnit (x*v) from Ideal.mul_mem_right v _ hx) hu
  linear_combination v*hz

theorem mul (hu : Res A x U u) (hv : Res A x V v) : Res A x (U*V) (u*v) := by
  intro z hz
  rw [mul_assoc,hv z hz,mul_left_comm,hu z hz,map_mul]
  ring

theorem pow (hu : Res A x U u) (i : ℕ) : Res A x (U^i) (u^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero];exact one
  | succ i ih => rw [pow_succ,pow_succ];exact ih.mul hu

theorem vanish (i : ℕ) (hi : 0 < i) (U : A.carrier) : Res A x (x^i*U) 0 := by
  intro z hz
  rw [map_zero,zero_mul,mul_right_comm,Narrow.Drop.pow_shift hz hi,zero_mul]

theorem sum (hu : Res A x U u) (hv : Res A x V 0) : Res A x (U+V) u := by
  intro z hz
  rw [add_mul,hu z hz,hv z hz,map_zero,zero_mul,add_zero]

end Res

theorem unit_add (hx : x ∈ maximal A) (hu : IsUnit U) (hi : 0 < i) (V : A.carrier) :
    IsUnit (U+x^i*V) := by
  apply unit_of_close (A := A) hu
  rw [sub_add_eq_sub_sub,sub_self,zero_sub]
  exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hx i hi))

def vel (x S : A.carrier) (i : ℕ) : A.carrier := (i:A.carrier)*x^i.pred*S

theorem vel_zero (x : A.carrier) (i : ℕ) : vel (A := A) x 0 i = 0 := by simp [vel]

theorem vel_add (x U V : A.carrier) (i : ℕ) :
    vel (A := A) x (U+V) i = vel (A := A) x U i+vel (A := A) x V i := mul_add _ _ _

theorem vel_mul (x U V : A.carrier) (i : ℕ) :
    vel (A := A) x (U*V) i = U*vel (A := A) x V i := mul_left_comm _ _ _

theorem vel_next (x U : A.carrier) (i : ℕ) :
    vel (A := A) x U (i+1) = (↑i+1)*x^i*U := by simp [vel]

theorem vel_self (x U : A.carrier) (i : ℕ) :
    vel (A := A) x (U*x) i = ↑i*U*x^i := by
  cases i with
  | zero => simp [vel]
  | succ i => rw [vel_next,pow_succ,Nat.cast_succ];ring

theorem tau_vel (x U : A.carrier) (i : ℕ) :
    tau A x U^i = tau A (x^i) (vel (A := A) x U i) := by
  apply TrivSqZeroExt.ext
  · simp
  simp only [snd_pow,tau_fst,tau_snd,smul_eq_mul,nsmul_eq_mul,vel]
  ring
end Adapt

namespace Strip
open Adapt
variable {w U V C P T : A.carrier} {i : ℕ} {u v t : ℂ}

/-- The strings on $1,y,w$ have lengths $e+1,n+1,1$. -/
structure Base (A : LocalModel) (x y w : A.carrier) (n s : ℕ) (a b : ℂ) : Prop where
  gen : Gen A x y
  big : 3 ≤ n
  cut : maximal A^(n+s+2) = ⊥
  dim : finrank ℂ A.carrier = (n+s+2)+(n+1)+1
  cross : x^(n+1)*y = 0
  kill : x*w = 0
  prod : y*w = algebraMap ℂ A.carrier a*(x^n*y)+algebraMap ℂ A.carrier b*x^(n+s+1)

theorem Base.vanish (f : Base A x y w n s a b) : x^(n+s+2) = 0 :=
  (f.gen.vanish (e := n+s+1) f.cut).1

theorem Base.pure (f : Base A x y w n s a b) (hi : n+s+2 ≤ i) : x^i = 0 :=
  pow_eq_zero_of_le hi f.vanish

theorem Base.mix (f : Base A x y w n s a b) (hi : n < i) : x^i*y = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add,mul_assoc,f.cross,mul_zero]

theorem Base.out (f : Base A x y w n s a b) (hi : 0 < i) : x^i*w = 0 :=
  Narrow.Drop.pow_shift f.kill hi

theorem make (f : Frame A x y (n+1) (n+s+1)) (hn : 3 ≤ n)
    (hd : finrank ℂ A.carrier = (n+s+2)+(n+1)+1) (hc : C ∈ series A x)
    (hv : V ∈ series A x) (hw : w = y^2-x*C*y-x^2*V) (hz : x*w = 0) :
    ∃ a b, Base A x y w n s a b := by
  obtain ⟨h,_,p,hp,q,hq,he⟩ := f.third hc hv hw (m := 1) (by simpa) (le_refl (n+1))
    (le_refl (n+s+2))
  obtain ⟨a,P,_,rfl⟩ := split_series hp
  obtain ⟨b,Q,_,rfl⟩ := split_series hq
  refine ⟨a,b,f.gen,hn,f.cut,hd,f.cross,hz,?_⟩
  have hl := f.cross
  have hh := f.stop
  rw [pow_succ] at hl hh
  linear_combination he+h*hz+P*hl+Q*hh

theorem setup (f : Frame A x y (n+1) (n+s+1)) (hn : 3 ≤ n)
    (hd : finrank ℂ A.carrier = (n+s+2)+(n+1)+1) (hr : layerRank A 3 = 2) :
    ∃ w a b C V, Base A x y w n s a b ∧ C ∈ series A x ∧ V ∈ series A x ∧
      y^2 = w+x*C*y+x^max 2 (s+1)*V := by
  let i := max 2 (s+1)
  have hi : 2 ≤ i := le_max_left _ _
  obtain ⟨C,hc,V,hv,he⟩ := f.quad (m := 1) (by omega) hr hi (by unfold i;omega)
  let w := y^2-x*C*y-x^i*V
  have hw : w = y^2-x*C*y-x^2*(x^(i-2)*V) := by
    rw [← mul_assoc (x^2),← pow_add,Nat.add_sub_of_le hi]
  obtain ⟨a,b,h⟩ := make f hn hd hc (mul_mem (pow_mem (series_x _ _) _) hv) hw (by
    unfold w;rw [pow_one] at he;linear_combination he)
  exact ⟨w,a,b,C,V,h,hc,hv,by unfold w i;ring⟩

theorem Base.coeff (f : Base A x y w n s a b) (hu : Res A x U u) :
    U*(x^n*y) = φ u*(x^n*y) := hu _ (by rw [← mul_assoc,← pow_succ',f.cross])

theorem Base.top (f : Base A x y w n s a b) (hu : Res A x U u) :
    U*x^(n+s+1) = φ u*x^(n+s+1) := hu _ (by rw [← pow_succ',f.vanish])

theorem Base.change (f : Base A x y w n s a b) (hU : IsUnit U) (hV : IsUnit V)
    (hu : Res A x U u) (hv : Res A x V v) (ht : Res A x T t)
    (hc : c*u^n = v^2*a) (hd : d*u^(n+s+1) = v^3*b-v^2*a*t) :
    Base A (U*x) (V*y+x^(s+1)*T) (V^2*w) n s c d := by
  have hg : Gen A (U*x) (V*y+x^(s+1)*T) := by
    convert ((f.gen.scale hV).shear (-(x^s*T))).swap.scale hU |>.swap using 1
    rw [pow_succ];ring
  refine ⟨hg,f.big,f.cut,f.dim,?_,by linear_combination U*V^2*f.kill,?_⟩
  · rw [mul_pow,mul_assoc,mul_add,mul_left_comm _ V,f.cross,← mul_assoc (x^(n+1)),
      ← pow_add,show n+1+(s+1) = n+s+2 by omega,f.vanish]
    ring
  have hh : (U*x)^n*(V*y+x^(s+1)*T) =
      φ (u^n*v)*(x^n*y)+φ (u^n*t)*x^(n+s+1) := by
    rw [← f.coeff ((hu.pow n).mul hv),← f.top ((hu.pow n).mul ht),mul_pow,
      pow_succ x (n+s),pow_add x n]
    ring
  have he : (V*y+x^(s+1)*T)*(V^2*w) =
      φ (v^3*a)*(x^n*y)+φ (v^3*b)*x^(n+s+1) := by
    rw [← f.coeff ((hv.pow 3).mul (Res.const a)),← f.top ((hv.pow 3).mul (Res.const b))]
    linear_combination V^3*f.prod+T*V^2*f.out (i := s+1) (by omega)
  rw [hh,he,mul_pow U x (n+s+1),f.top (hu.pow _),mul_add,
    ← mul_assoc (φ c),← map_mul,
    ← mul_assoc (φ c),← map_mul,← mul_assoc (φ d),← map_mul,← mul_assoc c,← mul_assoc c,hc,hd]
  simp only [map_mul,map_pow,map_sub]
  ring

theorem Base.move (f : Base A x y w n s a b) (hV : IsUnit V)
    (hv : Res A x V 1) (ht : Res A x T t) :
    Base A x (V*y+x^(s+1)*T) (V^2*w) n s a (b-a*t) := by
  simpa only [one_mul] using f.change isUnit_one hV Res.one hv ht
    (c := a) (d := b-a*t) (by simp) (by simp)

theorem Base.shear (f : Base A x y w n s a b) (ht : T ∈ series A x) :
    ∃ b', Base A x (y+x^(s+1)*T) w n s a b' := by
  obtain ⟨t,Q,_,h⟩ := split_series ht
  have hh : Res A x T t := by
    intro z hz
    rw [h];linear_combination Q*hz
  exact ⟨_,by simpa using f.move isUnit_one Res.one hh⟩

theorem Base.scale (f : Base A x y w n s a b) (hs : V ∈ series A x) (hV : IsUnit V) :
    ∃ a' b', Base A x (V*y) (V^2*w) n s a' b' := by
  obtain ⟨v,_,hv⟩ := Res.choose f.gen.left hs hV
  refine ⟨v^2*a,v^3*b,?_⟩
  simpa using f.change isUnit_one hV Res.one hv Res.zero (c := v^2*a) (d := v^3*b)
    (by simp) (by simp)

theorem Base.both (f : Base A x y w n s a b) (hs : U ∈ series A x) (hU : IsUnit U)
    (r : ℕ) (h : a = 0 ∨ b = 0) :
    ∃ c d, Base A (U*x) (U^r*y) ((U^r)^2*w) n s c d ∧ (c = 0 ∨ d = 0) := by
  obtain ⟨u,hu,hr⟩ := Res.choose f.gen.left hs hU
  let c := (u^r)^2*a/u^n
  let d := (u^r)^3*b/u^(n+s+1)
  have hc : c*u^n = (u^r)^2*a := div_mul_cancel₀ _ (pow_ne_zero _ hu)
  have hd : d*u^(n+s+1) = (u^r)^3*b-(u^r)^2*a*0 := by
    simpa using div_mul_cancel₀ ((u^r)^3*b) (pow_ne_zero (n+s+1) hu)
  refine ⟨c,d,by simpa using f.change hU (hU.pow r) hr (hr.pow _) Res.zero hc hd,?_⟩
  rcases h with rfl|rfl <;> simp [c,d]

theorem prune (a b : ℂ) :
    ∃ t : ℂ, a = 0 ∨ b-a*t = 0 := by
  by_cases ha : a = 0
  · exact ⟨0,.inl ha⟩
  exact ⟨b/a,.inr (by field_simp)⟩
end Strip
end HilbertModality.Binary.Lifting
