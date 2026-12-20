import HilbertModality.CyclicIndices

/-! The two independent coefficients in weight eight beyond the quartic cutoff. -/
noncomputable section
namespace HilbertModality.Tower.Quadruple
open Module Infinitesimal Four
variable {d e : ℕ}

def len (e : ℕ) : Four → ℕ
  | x | y => e
  | z => e-1
  | w => e-2

def weight : Four → ℕ
  | x | y => 0
  | z => 1
  | w => 2

/-- The last three entries reduce $y^4,y^5,y^6$ using a relation of weight eight. -/
def tbl (B : Frame (len e) d) (a : Vec 2) : Four → Four → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B z 0
  | y,z | z,y => col B w 0
  | y,w | w,y | z,z => col B z 4 + a 0 • col B y 6 + a 1 • col B x 7
  | z,w | w,z => col B w 4 + a 0 • col B z 6 + a 1 • col B y 8
  | w,w => col B z 8 + a 0 • col B y 10 + a 1 • col B x 11 +
      a 0 • col B w 6 + a 1 • col B z 8

theorem pure (B : Frame (len e) d) (a : Vec 2) (i : Four) :
    tbl B a x i = col B i 1 := by cases i <;> rfl

theorem pairs (B : Frame (len e) d) (a : Vec 2) : Pairs B (tbl B a) := by
  tower_pairs tbl along len

variable {B : Frame (len e) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 3000000 in
theorem good (B : Frame (len e) d) (a : Vec 2) : Valid B (tbl B a) x weight := by
  have h := pairs B a
  refine ⟨h,pure B a,h.full (pure B a) ?_,?_,?_⟩
  · intro i j r hi hj hr hir
    cases i <;> cases j <;> cases r <;> try contradiction
    all_goals
      simp only [Triple,tbl,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,h.mul,
        shift_col,Nat.reduceAdd]
  · tower_layers [tbl, weight]
  intro i t ht
  cases i <;> simp only [weight] at ht <;> try omega
  · obtain rfl : t = 0 := by omega
    exact h.pair_mem y y
  rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl
  · exact h.pair_mem y z
  have hv := product_mem _ (col B y 0) (h.pair_mem y y)
  change law B (tbl B a) (col B y 0) (col B z 0) ∈ _ at hv
  rw [h.base] at hv
  exact hv

theorem poly (B : Frame (len e) d) (i j : Four) :
    PolyVec (fun a ↦ tbl B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals tower_linear

set_option maxHeartbeats 4000000 in
theorem static (he : 8 ≤ e) (v : Velocity (law B (tbl B a)) D) : ∀ i, D (a i) = 0 := by
  have h := good B a
  have sy := congrArg (slot B y 2) (h.pair v y y)
  have sz := congrArg (slot B z 0) (h.pair v y y)
  have sx := congrArg (slot B x 3) (h.pair v y y)
  have tw := congrArg (slot B w 2) (h.pair v z z)
  have tz := congrArg (slot B z 4) (h.pair v z z)
  have ty := congrArg (slot B y 6) (h.pair v z z)
  have tx := congrArg (slot B x 7) (h.pair v z z)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len] at sy sz sx tw tz ty tx
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at sy sz sx tw tz ty tx
  intro i
  fin_cases i
  · change D (a 0) = 0
    linear_combination ty+tw/2+a 0*sz/2-3*a 0*tz/2-3*a 0*sx
  change D (a 1) = 0
  linear_combination tx-sx+a 0*sy/2+a 0*tw/4-2*a 1*tz-4*a 1*sx

theorem lower (he : 8 ≤ e) : ModalityAtLeast ([1,2,3,4] ++ block 4 (e-3)) 2 := by
  have h : Shape ([1,2,3,4] ++ block 4 (e-3)) (len e) weight := by
    intro t
    simp only [Four.sum,List.drop_append_eq_append_drop,
      List.length_append,List.sum_append,List.drop_succ_cons,blocksum,firstsum]
    rcases t with _|_|_|t <;> simp [block,len,weight] <;> omega
  refine h.lower ?_ x tbl good poly (fun _ _ _ _ ↦ static he)
  simp [wellFormed,block,List.all_replicate]
end HilbertModality.Tower.Quadruple
