import HilbertModality.TernaryTwoRates
import HilbertModality.BinaryThreeLower

/-! The two shortest tables complete the ternary case with two cubic outputs. -/
noncomputable section
namespace HilbertModality.Tower.EndZero
open Module Infinitesimal Four
variable {d : ℕ}

def len : Four → ℕ
  | x => 3
  | y => 3
  | z | w => 1

def weight : Four → ℕ
  | w => 1
  | _ => 0

theorem shape : Shape (TernaryTwo.row 3 0) len weight := by
  intro i
  simp only [TernaryTwo.row,Four.sum,List.drop_succ_cons,List.drop_append_eq_append_drop,
    List.length_append,List.sum_append,blocksum,firstsum]
  rcases i with _|_|_|_|i <;> simp [block,len,weight]

def tbl (B : Frame len d) (p q : ℂ) : Four → Four → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B w 0 + col B x 1
  | y,z | z,y => 0
  | z,z => col B x 2 + q • col B y 2
  | y,w | w,y => p • col B y 2
  | _,_ => 0

theorem tbl_pure (B : Frame len d) (p q : ℂ) (i : Four) :
    tbl B p q x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem tbl_good
    (B : Frame len d) (p q : ℂ) : Valid B (tbl B p q) x weight := by
  have h : Pairs B (tbl B p q) := by
    tower_pairs tbl along len
  have hp := tbl_pure B p q
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples tbl along len using h.mul
  · tower_layers [tbl, weight]
  intro i u hu
  cases i <;> simp only [weight] at hu <;> try omega
  obtain rfl : u = 0 := by omega
  simpa only [tbl,add_sub_cancel_right] using Submodule.sub_mem _ (h.pair_mem y y)
    (h.column_mem hp x (le_refl 1))

variable {B : Frame len d} {D : ℂ →+ ℂ} {p q : ℂ}

set_option maxHeartbeats 4200000 in
theorem vel (hp : p ≠ 0) (ht : p ≠ 8)
    (v : Velocity (law B (tbl B p q)) D) : D p = 0 ∧ D q = 0 := by
  have h := tbl_good B p q
  have ax := congrArg (slot B x 1) (h.pair v y y)
  have ay := congrArg (slot B y 1) (h.pair v y y)
  have az := congrArg (slot B w 0) (h.pair v y y)
  have bx := congrArg (slot B x 2) (h.pair v y w)
  have by' := congrArg (slot B y 2) (h.pair v y w)
  have cx := congrArg (slot B x 2) (h.pair v z z)
  have cy := congrArg (slot B y 2) (h.pair v z z)
  have sx := congrArg (slot B x 2) (h.stop v w)
  have sy := congrArg (slot B y 2) (h.stop v w)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.zero_apply,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at ax ay az bx by' cx cy sx sy
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at ax ay az bx by' cx cy sx sy
  rw [sx] at ax by'
  rw [az] at by'
  have hx : slot B y 0 (change B _ v x) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hp (sub_ne_zero.mpr ht))
    rw [mul_zero]
    linear_combination -2*(bx+sy)-p*(ay-sy)
  have hy : slot B x 0 (change B _ v y) = 0 := by
    apply mul_left_cancel₀ hp
    rw [mul_zero]
    rw [hx] at bx sy
    linear_combination bx+sy
  rw [hx,hy] at cx
  rw [hx] at cy
  constructor
  · linear_combination by'-p*ax
  linear_combination cy-q*cx+q*ax/2

theorem lower : ModalityAtLeast (TernaryTwo.row 3 0) 2 := by
  refine shape.generic ?_ x (fun B a ↦ tbl B (8*a 0) (a 1))
    (fun B a ↦ tbl_good B _ _) ?_ ?_
  · decide
  · intro d B i j
    cases i <;> cases j <;> simp only [tbl]
    all_goals
      repeat' first
        | apply PolyVec.const
        | apply PolyVec.add
        | apply PolyVec.smul (PolyOn.coord id _)
        | apply PolyVec.smul ((PolyOn.const id 8).mul (.coord id 0))
  intro d B a ha h1 D _ v i
  have he : 8*a 0 ≠ 8 := by
    intro h
    exact h1 (mul_left_cancel₀ (show (8:ℂ) ≠ 0 by norm_num) (by rwa [mul_one]))
  obtain ⟨hp,hq⟩ := vel (mul_ne_zero (by norm_num) ha) he v
  fin_cases i
  · have h := congrArg D (show 8 • a 0 = 8*a 0 by rw [nsmul_eq_mul];norm_num)
    rw [map_nsmul,hp,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact hq
end HilbertModality.Tower.EndZero

namespace HilbertModality.Tower.EndOne
open Module Infinitesimal Four
variable {d : ℕ}

def len : Four → ℕ
  | x => 4
  | y => 3
  | z | w => 1

def weight : Four → ℕ
  | w => 1
  | _ => 0

theorem shape : Shape (TernaryTwo.row 3 1) len weight := by
  intro i
  simp only [TernaryTwo.row,Four.sum,List.drop_succ_cons,List.drop_append_eq_append_drop,
    List.length_append,List.sum_append,blocksum,firstsum]
  rcases i with _|_|_|_|i <;> simp [block,len,weight]

def tbl (B : Frame len d) (p q : ℂ) : Four → Four → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B w 0
  | y,z | z,y => col B y 2 + p • col B x 3
  | z,z => col B w 0 + q • col B x 3
  | _,_ => 0

theorem tbl_pure (B : Frame len d) (p q : ℂ) (i : Four) :
    tbl B p q x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem tbl_good
    (B : Frame len d) (p q : ℂ) : Valid B (tbl B p q) x weight := by
  have h : Pairs B (tbl B p q) := by
    tower_pairs tbl along len
  have hp := tbl_pure B p q
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples tbl along len using h.mul
  · tower_layers [tbl, weight]
  intro i u hu
  cases i <;> simp only [weight] at hu <;> try omega
  obtain rfl : u = 0 := by omega
  exact h.pair_mem y y

variable {B : Frame len d} {D : ℂ →+ ℂ} {p q : ℂ}

set_option maxHeartbeats 4200000 in
theorem vel
    (v : Velocity (law B (tbl B p q)) D) : D p = 0 ∧ D q = 0 := by
  have h := tbl_good B p q
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have ax := congrArg (slot B x 3) (h.pair v y y)
  have az := congrArg (slot B w 0) (h.pair v y y)
  have bz := congrArg (slot B w 0) (h.pair v y z)
  have by' := congrArg (slot B y 2) (h.pair v y z)
  have bx := congrArg (slot B x 3) (h.pair v y z)
  have cz := congrArg (slot B w 0) (h.pair v z z)
  have cy := congrArg (slot B y 2) (h.pair v z z)
  have cx := congrArg (slot B x 3) (h.pair v z z)
  have sx := congrArg (slot B x 2) (h.stop v z)
  have sy := congrArg (slot B y 1) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Four.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.zero_apply,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at ay ax az bz by' bx cz cy cx sx sy
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at ay ax az bz by' bx cz cy cx sx sy
  have ht : slot B z 0 (change B _ v y) = 0 := by simpa [sy] using bz.symm
  simp only [ht,sy,sx] at ay ax by' bx cy cx
  constructor
  · linear_combination bx+(ay-cy)/2-2*p*by'-p*(az-cz)/2
  linear_combination cx-ax-2*q*by'

theorem lower : ModalityAtLeast (TernaryTwo.row 3 1) 2 := by
  refine shape.generic ?_ x (fun B a ↦ tbl B (a 0) (a 1))
    (fun B a ↦ tbl_good B _ _) ?_ ?_
  · decide
  · intro d B i j
    cases i <;> cases j <;> simp only [tbl]
    all_goals tower_linear
  intro d B a ha h1 D _ v i
  obtain ⟨hp,hq⟩ := vel v
  fin_cases i
  · exact hp
  exact hq
end HilbertModality.Tower.EndOne

namespace HilbertModality.Tower.TernaryTwo
open Module Infinitesimal Three
variable {d k s : ℕ}

variable {B : Frame (len k s) d} {D : ℂ →+ ℂ} {p q : ℂ}

theorem lower (hk : 3 ≤ k) (s) : ModalityAtLeast (row k s) 2 := by
  by_cases h : 5 ≤ k
  · by_cases hs : s = 0
    · exact endingLower h hs
    exact positiveLower h (by omega)
  by_cases hl : k-1 ≤ s
  · exact longLower hk hl
  by_cases h4 : k = 4
  · by_cases hs : s = 2
    · exact sixLower h4 hs
    exact shortLower h4 (by omega)
  rw [show k = 3 by omega]
  have hs : s ≤ 1 := by omega
  interval_cases s
  · exact EndZero.lower
  exact EndOne.lower

end HilbertModality.Tower.TernaryTwo

namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {k d : ℕ}

theorem ternary_twos (ha : Admissible H) (hn : embDim H = 3)
    (hm : coeff H 2 = 3) (hb : coeff H 3 = 2) : ModalityAtLeast H 2 := by
  obtain ⟨t,s,he⟩ := tail_after_two ha (by decide) hb
  have hl : 2 ≤ lastDegree H := by
    by_contra! h
    rw [beyond (by omega : lastDegree H < 3)] at hb
    contradiction
  rw [take_three ha hl,hn,hm] at he
  rw [he]
  exact Tower.TernaryTwo.lower (by omega : 3 ≤ t+3) s

end HilbertModality.Rows
