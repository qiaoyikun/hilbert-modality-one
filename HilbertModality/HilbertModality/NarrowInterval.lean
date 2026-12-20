import HilbertModality.EndpointPairs
import HilbertModality.NarrowTables

/-! Two independent parameters throughout the interior interval of the narrow family. -/
noncomputable section
namespace HilbertModality.Tower.Interior
open Module Infinitesimal Three
variable {d k s r : ℕ}

def len (k s : ℕ) : Three → ℕ
  | x => k+s
  | y => k
  | z => 1

def tbl (r : ℕ) (B : Frame (len k s) d) (a : Vec 2) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B y r + a 0 • col B x (2*r-1) + col B x (2*r)
  | y,z | z,y => a 1 • col B x (k+s-1)
  | z,z => col B y (k-1)

theorem pure (r : ℕ) (B : Frame (len k s) d) (a : Vec 2) (i : Three) :
    tbl r B a x i = col B i 1 := by cases i <;> rfl

theorem good (hr : 3 ≤ r) (hk : r+2 ≤ k) (hs : r ≤ s) (ht : s+3 ≤ 2*r)
    (B : Frame (len k s) d) (a : Vec 2) :
    Valid B (tbl r B a) x (fun _ ↦ 0) := by
  have h : Pairs B (tbl r B a) := by
    tower_pairs tbl along len
  refine ⟨h,pure r B a,h.full (pure r B a) ?_,?_,?_⟩
  · tower_triples tbl along len using h.mul
  · tower_layers [tbl]
  intro i t h
  omega

variable {B : Frame (len k s) d} {a : Vec 2} {D : ℂ →+ ℂ}

set_option maxHeartbeats 3000000 in
theorem cuts (hr : 3 ≤ r) (hk : r+2 ≤ k) (hs : r ≤ s) (ht : s+3 ≤ 2*r)
    (v : Velocity (law B (tbl r B a)) D) :
    (∀ i ≤ s, slot B x i (change B (tbl r B a) v y) = 0) ∧
    (∀ i < k-2, slot B y i (change B (tbl r B a) v z) = 0) ∧
    (∀ i < k+s-2, slot B x i (change B (tbl r B a) v z) = 0) := by
  have h := good hr hk hs ht B a
  have gy (i) (hi : i < k-2) : slot B y i (change B (tbl r B a) v z) = 0 := by
    have hy := congrArg (slot B y (i+1)) (h.stop v z)
    simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
      map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
      slot_col,shift_zero,smul_eq_mul,len] at hy
    simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
      at hy
    exact hy
  refine ⟨?_,gy,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with he|hi
    · subst i
      have hy := congrArg (slot B x (k+s-1)) (h.pair v z z)
      simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
        map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
        slot_col,shift_zero,smul_eq_mul,len] at hy
      simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
        at hy
      rw [gy 0 (by omega),show k+s-1-(k-1) = s by omega] at hy
      simpa using hy
    have hy := congrArg (slot B x (k+i)) (h.stop v y)
    simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
      map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
      slot_col,shift_zero,smul_eq_mul,len] at hy
    simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
      at hy
    simpa using hy
  intro i hi
  have hz := congrArg (slot B x (i+1)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len] at hz
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at hz
  exact hz

set_option maxHeartbeats 6000000 in
theorem static (hr : 3 ≤ r) (hk : r+2 ≤ k) (hs : r ≤ s) (ht : s+3 ≤ 2*r)
    (v : Velocity (law B (tbl r B a)) D) : ∀ i, D (a i) = 0 := by
  have h := good hr hk hs ht B a
  obtain ⟨py,gy,pz⟩ := cuts hr hk hs ht v
  have cr := congrArg (slot B y r) (h.pair v y y)
  have cr' := congrArg (slot B y (r+1)) (h.pair v y y)
  have tr := congrArg (slot B x (2*r-1)) (h.pair v y y)
  have tr' := congrArg (slot B x (2*r)) (h.pair v y y)
  have cz := congrArg (slot B y (k-1)) (h.pair v z z)
  have tz := congrArg (slot B x (k+s-1)) (h.pair v y z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len] at cr cr' tr tr' cz tz
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,py,gy,pz]
    at cr cr' tr tr' cz tz
  rw [show 2*r-(2*r-1) = 1 by omega] at tr'
  have hx : slot B x 0 (change B (tbl r B a) v x) = 0 := by
    linear_combination tr' - 2 * a 0 * cr' - 2 * cr
  rw [hx,mul_zero] at cr
  rw [hx,← cr,mul_zero,zero_add] at cz
  have hz : slot B z 0 (change B (tbl r B a) v z) = 0 := by
    linear_combination -cz/2
  intro i
  fin_cases i
  · simpa only [hx,← cr,mul_zero,zero_add,add_zero] using tr
  simpa only [hx,hz,← cr,mul_zero,zero_add,add_zero] using tz

theorem poly (r : ℕ) (B : Frame (len k s) d) (i j : Three) :
    PolyVec (fun a ↦ tbl r B a i j) := by
  cases i <;> cases j <;> simp only [tbl]
  all_goals tower_linear

theorem lower (hs : 3 ≤ s) (ht : s + 7 ≤ 2*k) : ModalityAtLeast (narrow k s) 2 := by
  let r := min (k-2) s
  have hr : 3 ≤ r := by unfold r;omega
  have hk : r+2 ≤ k := by unfold r;omega
  have hu : r ≤ s := by unfold r;omega
  have hv : s+3 ≤ 2*r := by unfold r;omega
  have h : Shape (narrow k s) (len k s) (fun _ ↦ 0) := by
    convert Shape.three k s (by omega) using 1
  refine h.lower ?_ x (tbl r) (good hr hk hu hv) (poly r)
    (fun _ _ _ _ ↦ static hr hk hu hv)
  simp [narrow,wellFormed,block,List.all_replicate]

theorem exact_range (hk : 3 ≤ k) (h : exactTwoRange k s = true) :
    ModalityAtLeast (narrow k s) 2 := by
  simp only [exactTwoRange,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with (h|h)|h
  · exact Aligned.lower hk (by omega)
  · exact Aligned.lower hk (by omega)
  exact lower h.1 h.2

/-- Both bounds on every member of the range in Theorem 11.4. -/
theorem exact (hk : 3 ≤ k) (h : exactTwoRange k s = true) :
    ModalityExactly (narrow k s) 2 :=
  ⟨exact_range hk h,Narrow.exactRange k s hk h⟩
end HilbertModality.Tower.Interior
