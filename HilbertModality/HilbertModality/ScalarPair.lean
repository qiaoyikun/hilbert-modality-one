import HilbertModality.CyclicIndices

/-! Four diagonal products with a common quadratic direction and a scalar endpoint. -/
noncomputable section
namespace HilbertModality.Tower.ScalarPair
open Module Infinitesimal Six
variable {d s : ℕ}

def len (s : ℕ) : Six → ℕ
  | x => s+2
  | _ => 1

def weight : Six → ℕ
  | t => 1
  | _ => 0

def tbl (B : Frame (len s) d) (a : Vec 2) : Six → Six → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B t 0
  | z,z => col B t 0 + col B x (s+1)
  | w,w => col B t 0 + a 0 • col B x (s+1)
  | u,u => col B t 0 + a 1 • col B x (s+1)
  | _,_ => 0

theorem pure (B : Frame (len s) d) (a : Vec 2) (i : Six) :
    tbl B a x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1600000 in
theorem good (hs : 1 ≤ s) (B : Frame (len s) d) (a : Vec 2) :
    Valid B (tbl B a) x weight := by
  have h : Pairs B (tbl B a) := by
    tower_pairs tbl along len
  refine ⟨h,pure B a,h.full (pure B a) ?_,?_,?_⟩
  · have he (i j r) (hi : i ≠ x) (hj : j ≠ x) (hr : r ≠ x) :
        law B (tbl B a) (tbl B a i j) (col B r 0) = 0 := by
      have ht : tbl B a t r = 0 := by cases r <;> first | contradiction | rfl
      have hr' : col B r (s+1+1) = 0 := by
        apply col_out;cases r <;> first | contradiction | simp [len]
      cases i <;> cases j <;> try contradiction
      all_goals
        simp only [tbl,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,h.mul,
          ht,pure,shift_col,hr',map_zero,LinearMap.zero_apply,smul_zero,zero_add]
    intro i j r hi hj hr _
    rw [Triple,he i j r hi hj hr,h.comm,he j r i hj hr hi]
  · intro i j
    cases i <;> cases j <;>
      simp (disch := simp only [len];omega) only [tbl,weight,col_out,Submodule.zero_mem]
    all_goals
      repeat' first
        | apply Submodule.add_mem
        | apply Submodule.smul_mem _
        | apply deep
        | simp only [weight]
        | omega
  intro i b hb
  cases i <;> simp only [weight] at hb <;> try omega
  obtain rfl : b = 0 := by omega
  exact h.pair_mem y y

variable {B : Frame (len s) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 4000000 in
theorem static (hs : 1 ≤ s) (v : Velocity (law B (tbl B a)) D) : ∀ i, D (a i) = 0 := by
  have h := good hs B a
  have ry := congrArg (slot B x (s+1)) (h.pair v y y)
  have cz := congrArg (slot B t 0) (h.pair v z z)
  have rz := congrArg (slot B x (s+1)) (h.pair v z z)
  have cw := congrArg (slot B t 0) (h.pair v w w)
  have rw := congrArg (slot B x (s+1)) (h.pair v w w)
  have cu := congrArg (slot B t 0) (h.pair v u u)
  have ru := congrArg (slot B x (s+1)) (h.pair v u u)
  simp only [tbl,h.diff,h.expand,Six.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len,Nat.cast_zero,zero_smul] at ry cz rz cw rw cu ru
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at ry cz rz cw rw cu ru
  intro i
  fin_cases i
  · change D (a 0) = 0
    linear_combination rw - ry - a 0 * (rz-ry-cz+cw)
  change D (a 1) = 0
  linear_combination ru - ry - a 1 * (rz-ry-cz+cu)

theorem poly (B : Frame (len s) d) (i j : Six) :
    PolyVec (fun a ↦ tbl B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals tower_linear

theorem lower (hs : 1 ≤ s) : ModalityAtLeast ([1,5,2] ++ block 1 s) 2 := by
  have h : Shape ([1,5,2] ++ block 1 s) (len s) weight := by
    intro b
    rw [Six.sum,List.drop_append_eq_append_drop,List.sum_append,blocksum]
    cases b with
    | zero => simp [len,weight];omega
    | succ b => simp [len,weight,firstsum];omega
  refine h.lower ?_ x tbl (good hs) poly (fun _ _ _ _ ↦ static hs)
  simp [wellFormed,block,List.all_replicate]
end HilbertModality.Tower.ScalarPair
