import HilbertModality.CyclicGeneration

/-! A two-parameter binary family with two in degree four and a scalar tail. -/
noncomputable section
namespace HilbertModality.Tower.TwoOne
open Module Infinitesimal Four
variable {d t : ℕ}

def len (t : ℕ) : Four → ℕ
  | x => t+5
  | y => 4
  | z => 2
  | w => 1

def weight : Four → ℕ
  | x | y => 0
  | z => 1
  | w => 2

def tbl (B : Frame (len t) d) (a : Vec 2) : Four → Four → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B z 0 + col B x (t+2)
  | y,z | z,y => col B w 0 + col B y 2
  | y,w | w,y => a 0 • col B y 3 + a 1 • col B x (t+4) - col B x (t+4)
  | z,z => a 0 • col B y 3 + a 1 • col B x (t+4)
  | _,_ => 0

theorem pure (B : Frame (len t) d) (a : Vec 2) (i : Four) :
    tbl B a x i = col B i 1 := by cases i <;> rfl

theorem pairs (B : Frame (len t) d) (a : Vec 2) : Pairs B (tbl B a) := by
  tower_pairs tbl along len

variable {B : Frame (len t) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 3000000 in
theorem good (B : Frame (len t) d) (a : Vec 2) : Valid B (tbl B a) x weight := by
  have h := pairs B a
  refine ⟨h,pure B a,h.full (pure B a) ?_,?_,?_⟩
  · intro i j r hi hj hr hir
    cases i <;> cases j <;> cases r <;> try contradiction
    all_goals
      simp only [Triple,tbl,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,h.mul,
        shift_col,Nat.reduceAdd,map_sub,LinearMap.sub_apply,map_zero,LinearMap.zero_apply]
    all_goals
      simp (disch := simp only [len];omega) only
        [col_out,smul_zero,zero_add,add_zero,sub_zero,sub_add_cancel,
          show 2+(t+2) = t+4 by omega]

  · tower_layers [tbl, weight]
  have hz : col B z 0 ∈ powerFromOne (law B (tbl B a)) 1 := by
    have hv := Submodule.sub_mem _ (h.pair_mem y y)
      (h.column_mem (pure B a) x (by omega : 1 ≤ t+2))
    simpa only [tbl,add_sub_cancel_right] using hv
  intro i b ht
  cases i <;> simp only [weight] at ht <;> try omega
  · obtain rfl : b = 0 := by omega
    exact hz
  have hv : tbl B a y z ∈ powerFromOne (law B (tbl B a)) (b+1) := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl
    · exact h.pair_mem _ _
    rw [← h.base]
    exact product_mem _ _ hz
  have hh := Submodule.sub_mem _ hv (h.column_mem (pure B a) y (by omega : b+1 ≤ 2))
  simpa only [tbl,add_sub_cancel_right] using hh

theorem poly (B : Frame (len t) d) (i j : Four) :
    PolyVec (fun a ↦ tbl B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals
    repeat' first
      | apply PolyVec.const
      | apply PolyVec.add
      | apply PolyVec.sub
      | apply PolyVec.smul (PolyOn.coord id _)

set_option maxHeartbeats 5000000 in
theorem static (v : Velocity (law B (tbl B a)) D) : ∀ i, D (a i) = 0 := by
  have h := good B a
  have ya := congrArg (slot B x 4) (h.stop v y)
  have za := congrArg (slot B y 3) (h.stop v z)
  have zb := congrArg (slot B x (t+4)) (h.stop v z)
  have zc := congrArg (slot B x 3) (h.stop v z)
  have wa := congrArg (slot B y 3) (h.stop v w)
  have wb := congrArg (slot B x (t+4)) (h.stop v w)
  have ua := congrArg (slot B y 1) (h.pair v y y)
  have ub := congrArg (slot B x (t+2)) (h.pair v y y)
  have uc := congrArg (slot B z 0) (h.pair v y y)
  have pa := congrArg (slot B y 2) (h.pair v y z)
  have pb := congrArg (slot B x (t+3)) (h.pair v y z)
  have qa := congrArg (slot B y 3) (h.pair v z z)
  have qb := congrArg (slot B x (t+4)) (h.pair v z z)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at ya za zb zc wa wb ua ub uc pa pb qa qb
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at ya za zb zc wa wb ua ub uc pa pb qa qb
  simp [ya] at ua
  simp [ua] at za
  simp [za] at wa wb
  simp [wa,zc,uc] at pa
  simp [wb,za,ua] at pb
  have hx : slot B x 0 (change B (tbl B a) v x) = 0 := by
    apply mul_left_cancel₀ (show (t:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero t)
    rw [mul_zero]
    linear_combination ub-zb-pa
  have hy : slot B y 0 (change B (tbl B a) v y) = 0 := by
    linear_combination (zb-ub+((t:ℂ)+3)*hx)/2
  intro i
  fin_cases i
  · simpa [hx,hy,uc,ua] using qa
  simpa [hx,hy,uc,za,pb] using qb

theorem lower (t : ℕ) : ModalityAtLeast ([1,2,3,4,2] ++ block 1 (t+1)) 2 := by
  have h : Shape ([1,2,3,4,2] ++ block 1 (t+1)) (len t) weight := by
    intro i
    simp only [Four.sum,List.drop_append_eq_append_drop,
      List.length_append,List.sum_append,List.drop_succ_cons,blocksum,firstsum]
    rcases i with _|_|_|_|i <;> simp [block,len,weight] <;> omega
  refine h.lower ?_ x tbl good poly (fun _ _ _ _ ↦ static)
  simp [wellFormed,block,List.all_replicate]
end HilbertModality.Tower.TwoOne
