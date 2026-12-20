import HilbertModality.CyclicIndices

/-! Two normalized slices for the endpoint pairs in embedding dimensions three and four. -/
noncomputable section
namespace HilbertModality.Tower.Aligned
open Module Infinitesimal Three
variable {d k s : ℕ}

def len (k s : ℕ) : Three → ℕ
  | x => k+s
  | y => k
  | z => 1

def tbl (B : Frame (len k s) d) (a : Vec 2) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => a 0 • col B x (k+s-1)
  | y,z | z,y => col B x (k+s-1)
  | z,z => col B y (k-1) + a 1 • col B x (k+s-1)

theorem pure (B : Frame (len k s) d) (a : Vec 2) (i : Three) :
    tbl B a x i = col B i 1 := by cases i <;> rfl

theorem good (hk : 3 ≤ k) (hs : 1 ≤ s) (B : Frame (len k s) d) (a : Vec 2) :
    Valid B (tbl B a) x (fun _ ↦ 0) := by
  have h : Pairs B (tbl B a) := by
    tower_pairs tbl along len
  refine ⟨h,pure B a,h.full (pure B a) ?_,?_,?_⟩
  · tower_triples tbl along len using h.mul
  · tower_layers [tbl]
  intro i t h
  omega

variable {B : Frame (len k s) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 3000000 in
theorem static (hk : 3 ≤ k) (hs' : s = k-2) (v : Velocity (law B (tbl B a)) D) :
    ∀ i, D (a i) = 0 := by
  have hs : 1 ≤ s := by omega
  have h := good hk hs B a
  have gz := congrArg (slot B y 1) (h.stop v z)
  have pz := congrArg (slot B x (k-1)) (h.stop v z)
  have cy := congrArg (slot B y (k-1)) (h.pair v y y)
  have cz := congrArg (slot B y (k-1)) (h.pair v z z)
  have cm := congrArg (slot B y (k-1)) (h.pair v y z)
  have tm := congrArg (slot B x (k+s-1)) (h.pair v y z)
  have ty := congrArg (slot B x (k+s-1)) (h.pair v y y)
  have tz := congrArg (slot B x (k+s-1)) (h.pair v z z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len] at gz pz cy cz cm tm ty tz
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at gz pz cy cz cm tm ty tz
  have hp : slot B x (k-1-1) (change B (tbl B a) v y) = 0 := by linear_combination -cy/2
  rw [pz,add_zero] at cm
  rw [← cm,gz,mul_zero,add_zero,mul_zero,zero_add] at tm
  rw [← cm,add_zero] at ty
  rw [gz,zero_add,show k+s-1-(k-1) = k-1-1 by omega,hp,zero_add] at tz
  have e : (s : ℂ) = k-2 := by rw [hs',Nat.cast_sub (by omega)];norm_num
  rw [e] at tm ty tz
  have ef : slot B y 0 (change B (tbl B a) v y) =
      slot B z 0 (change B (tbl B a) v z) := by linear_combination (2*cz-tm)/3
  rw [ef] at ty tm
  intro i
  fin_cases i
  · change D (a 0) = 0
    linear_combination ty - a 0 * tm
  change D (a 1) = 0
  linear_combination tz - a 1 * tm

theorem poly (B : Frame (len k s) d) (i j : Three) :
    PolyVec (fun a ↦ tbl B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals tower_linear

theorem lower (hk : 3 ≤ k) (hs : s = k-2) : ModalityAtLeast (narrow k s) 2 := by
  have h : Shape (narrow k s) (len k s) (fun _ ↦ 0) := by
    convert Shape.three k s (by omega) using 1
  refine h.lower ?_ x tbl (good hk (by omega)) poly (fun _ _ _ _ ↦ static hk hs)
  simp [narrow,wellFormed,block,List.all_replicate]
end HilbertModality.Tower.Aligned

namespace HilbertModality.Tower.TwoExtra
open Module Infinitesimal Four
variable {d k s : ℕ}

def len (k s : ℕ) : Four → ℕ
  | x => k+s
  | y => k
  | z | w => 1

def tbl (B : Frame (len k s) d) (a : Vec 2) : Four → Four → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y | y,z | z,y | y,w | w,y => col B x (k+s-1)
  | z,z => col B y (k-1)
  | z,w | w,z => a 0 • col B x (k+s-1)
  | w,w => col B y (k-1) + a 1 • col B x (k+s-1)

theorem pure (B : Frame (len k s) d) (a : Vec 2) (i : Four) :
    tbl B a x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1800000 in
theorem good (hk : 3 ≤ k) (hs : 1 ≤ s) (B : Frame (len k s) d) (a : Vec 2) :
    Valid B (tbl B a) x (fun _ ↦ 0) := by
  have h : Pairs B (tbl B a) := by
    tower_pairs tbl along len
  refine ⟨h,pure B a,h.full (pure B a) ?_,?_,?_⟩
  · tower_triples tbl along len using h.mul
  · tower_layers [tbl]
  intro i t h
  omega

variable {B : Frame (len k s) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 6000000 in
theorem static (hk : 3 ≤ k) (hs : 1 ≤ s) (v : Velocity (law B (tbl B a)) D) :
    ∀ i, D (a i) = 0 := by
  have h := good hk hs B a
  have gz := congrArg (slot B y 1) (h.stop v z)
  have pz := congrArg (slot B x (k-1)) (h.stop v z)
  have gw := congrArg (slot B y 1) (h.stop v w)
  have pw := congrArg (slot B x (k-1)) (h.stop v w)
  have cyz := congrArg (slot B y (k-1)) (h.pair v y z)
  have cyw := congrArg (slot B y (k-1)) (h.pair v y w)
  have czz := congrArg (slot B y (k-1)) (h.pair v z z)
  have czw := congrArg (slot B y (k-1)) (h.pair v z w)
  have cww := congrArg (slot B y (k-1)) (h.pair v w w)
  have tyy := congrArg (slot B x (k+s-1)) (h.pair v y y)
  have tyz := congrArg (slot B x (k+s-1)) (h.pair v y z)
  have tyw := congrArg (slot B x (k+s-1)) (h.pair v y w)
  have tzz := congrArg (slot B x (k+s-1)) (h.pair v z z)
  have tzw := congrArg (slot B x (k+s-1)) (h.pair v z w)
  have tww := congrArg (slot B x (k+s-1)) (h.pair v w w)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len] at gz pz gw pw cyz cyw czz czw cww tyy tyz tyw tzz tzw tww
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at gz pz gw pw cyz cyw czz czw cww tyy tyz tyw tzz tzw tww
  rw [pz,add_zero] at cyz
  rw [pw,add_zero] at cyw
  have hzw : slot B z 0 (change B (tbl B a) v z) =
      slot B w 0 (change B (tbl B a) v w) := by linear_combination (cww-czz)/2
  simp only [hzw,gz,gw,← cyz,← cyw,zero_add,add_zero,mul_zero] at tyy tyz tyw tzz tzw tww
  have hz : slot B w 0 (change B (tbl B a) v z) = 0 := by
    linear_combination (tyw-tyz-czw)/2
  rw [hz,zero_add] at czw
  simp only [hz,← czw,zero_add,add_zero,mul_zero] at tyz tzz tzw tww
  rw [tzz,zero_add] at tww
  intro i
  fin_cases i
  · change D (a 0) = 0
    linear_combination tzw - a 0 * (2*tyz-tyy)
  change D (a 1) = 0
  linear_combination tww - a 1 * (2*tyz-tyy)

theorem poly (B : Frame (len k s) d) (i j : Four) :
    PolyVec (fun a ↦ tbl B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals tower_linear

abbrev hilbert (k s : ℕ) := [1,4] ++ block 2 (k-1) ++ block 1 s

theorem lower (hk : 3 ≤ k) (hs : 1 ≤ s) : ModalityAtLeast (hilbert k s) 2 := by
  have h : Shape (hilbert k s) (len k s) (fun _ ↦ 0) := by
    intro t
    simp only [hilbert,Four.sum,len,List.drop_append_eq_append_drop,
      List.length_append,List.sum_append,List.drop_succ_cons,blocksum,firstsum]
    simp [block]
    omega
  refine h.lower ?_ x tbl (good hk hs) poly (fun _ _ _ _ ↦ static hk hs)
  simp [hilbert,wellFormed,block,List.all_replicate]
end HilbertModality.Tower.TwoExtra
