import HilbertModality.CyclicOpen

/-! A two-parameter family with a drop from three to two in degree five. -/
noncomputable section
namespace HilbertModality.Tower.ThreeTwo
open Module Infinitesimal Four
variable {d t s : ℕ}

def len (t s : ℕ) : Four → ℕ
  | x => t+s+5
  | y => t+5
  | z => 3
  | w => 1

def weight : Four → ℕ
  | x | y => 0
  | z => 1
  | w => 2

def tbl (B : Frame (len t s) d) (a : Vec 2) : Four → Four → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B z 0 + col B y 1
  | y,z | z,y => col B w 0 + col B x (t+s+3)
  | y,w | w,y => a 0 • col B z 2 + a 1 • col B y (t+4)
  | z,z => a 0 • col B z 2 + a 1 • col B y (t+4) +
      col B y (t+s+4) - col B x (t+s+4)
  | _,_ => 0

theorem pure (B : Frame (len t s) d) (a : Vec 2) (i : Four) :
    tbl B a x i = col B i 1 := by cases i <;> rfl

theorem pairs (B : Frame (len t s) d) (a : Vec 2) : Pairs B (tbl B a) := by
  tower_pairs tbl along len

variable {B : Frame (len t s) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 3000000 in
theorem good (B : Frame (len t s) d) (a : Vec 2) : Valid B (tbl B a) x weight := by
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
          add_zero,show 1+(t+s+3) = t+s+4 by omega]

  · tower_layers [tbl, weight]
  have hz : col B z 0 ∈ powerFromOne (law B (tbl B a)) 1 := by
    have hv := Submodule.sub_mem _ (h.pair_mem y y)
      (h.column_mem (pure B a) y (by omega : 1 ≤ 1))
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
  have hh := Submodule.sub_mem _ hv (h.column_mem (pure B a) x (by omega : b+1 ≤ t+s+3))
  simpa only [tbl,add_sub_cancel_right] using hh

theorem poly (B : Frame (len t s) d) (i j : Four) :
    PolyVec (fun a ↦ tbl B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals
    repeat' first
      | apply PolyVec.const
      | apply PolyVec.add
      | apply PolyVec.sub
      | apply PolyVec.smul (PolyOn.coord id _)

set_option maxHeartbeats 5000000 in
theorem low (ha : a 0 ≠ 0) (v : Velocity (law B (tbl B a)) D) :
    slot B x 0 (change B (tbl B a) v x) = 0 ∧
    slot B y 0 (change B (tbl B a) v x) = 0 ∧
    slot B x 0 (change B (tbl B a) v y) = 0 ∧
    slot B y 0 (change B (tbl B a) v y) = 0 ∧
    slot B z 0 (change B (tbl B a) v z) = 0 := by
  have h := good B a
  have zx := congrArg (slot B x 4) (h.stop v z)
  have zy := congrArg (slot B y 4) (h.stop v z)
  have wz := congrArg (slot B z 2) (h.stop v w)
  have wx := congrArg (slot B x (t+s+4)) (h.stop v w)
  have ax := congrArg (slot B x 1) (h.pair v y y)
  have ay := congrArg (slot B y 1) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bz := congrArg (slot B z 1) (h.pair v y z)
  have bx := congrArg (slot B x (t+s+3)) (h.pair v y z)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at zx zy wz wx ax ay az bz bx
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at zx zy wz wx ax ay az bz bx
  simp [zx] at ax
  simp [ax,zy] at bz
  simp [bz,ha] at wz
  simp [zy,ax,wz] at ay
  simp [wz,ay] at az
  have hx : slot B x 0 (change B (tbl B a) v x) = 0 := by
    apply mul_left_cancel₀ (show (t:ℂ)+s+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero (t+s))
    rw [mul_zero]
    simp [wx,ay,az] at bx
    rw [ay]
    linear_combination bx
  exact ⟨hx,wz,ax,by simpa [hx] using ay.symm,by simpa [← ay,hx] using az⟩

set_option maxHeartbeats 4000000 in
theorem static (ha : a 0 ≠ 0) (v : Velocity (law B (tbl B a)) D) : ∀ i, D (a i) = 0 := by
  have h := good B a
  obtain ⟨hx,hy,hu,hv,hz⟩ := low ha v
  have da := congrArg (slot B z 2) (h.pair v z z)
  have db := congrArg (slot B y (t+4)) (h.pair v z z)
  have ws := congrArg (slot B y (t+4)) (h.stop v w)
  have yzs := congrArg (slot B y (t+3)) (h.pair v y z)
  have za := congrArg (slot B x 4) (h.stop v z)
  have zs := congrArg (slot B x (t+4)) (h.pair v y w)
  have w0 := congrArg (slot B z 1) (h.stop v w)
  have w1 := congrArg (slot B z 2) (h.stop v w)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at da db ws yzs za zs w0 w1
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hx,hy,hu,hv,hz]
    at da db ws yzs za zs w0 w1
  have hz' (i) (hi : i ≤ 1) : slot B z i (change B (tbl B a) v w) = 0 := by
    interval_cases i <;> assumption
  simp (disch := omega) only [hz',ite_self] at zs
  intro i
  fin_cases i
  · simpa [za] using da
  change D (a 1) = 0
  linear_combination db+a 0*yzs-a 0*ws+zs

theorem lower (t s : ℕ) : ModalityAtLeast ([1,2,3,4,3] ++ block 2 (t+1) ++ block 1 s) 2 := by
  have h : Shape ([1,2,3,4,3] ++ block 2 (t+1) ++ block 1 s) (len t s) weight := by
    intro i
    simp only [Four.sum,List.drop_append_eq_append_drop,
      List.length_append,List.sum_append,List.drop_succ_cons,blocksum,firstsum]
    rcases i with _|_|_|_|i <;> simp [block,len,weight] <;> omega
  refine h.generic ?_ x tbl good poly (fun _ _ ha _ _ _ ↦ static ha)
  simp [wellFormed,block,List.all_replicate]
end HilbertModality.Tower.ThreeTwo
