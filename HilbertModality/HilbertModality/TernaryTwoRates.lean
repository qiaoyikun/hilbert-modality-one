import HilbertModality.TernaryTwoTables

/-! The two independent parameters for long blocks and their short specializations. -/
noncomputable section
namespace HilbertModality.Tower.TernaryTwo
open Module Infinitesimal Three
variable {d k s : ℕ} {B : Frame (len k s) d} {D : ℂ →+ ℂ} {p q c t : ℂ}

set_option maxHeartbeats 3200000 in
theorem positive (hk : 5 ≤ k) (hs : 1 ≤ s) (hD : Leibniz D) (hp : p ≠ 0)
    (v : Velocity (law B (large B 1 0 p q)) D) :
    slot B y 0 (change B _ v y) = 2*slot B x 0 (change B _ v x) ∧
      slot B x (s+1) (change B _ v y) = 0 := by
  have h := large_good hk B 1 0 p q
  have w := congrArg (slot B y 2) (h.pair v y y)
  have t := congrArg (slot B x (k-1)) (h.pair v y z)
  have i := congrArg (slot B y 3) (h.stop v z)
  have a := congrArg (slot B x (s+3)) (h.pair v y y)
  have j := congrArg (slot B x (s+4)) (h.stop v z)
  simp only [large,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at w t i a j
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at w t i a j
  rw [show k-1-(k-2) = 1 by omega] at t
  rw [i,t.resolve_left hp] at w
  constructor
  · linear_combination -w
  rw [j] at a
  simpa using a

set_option maxHeartbeats 3200000 in
theorem ending (hk : 5 ≤ k) (hs : s = 0) (hD : Leibniz D)
    (v : Velocity (law B (large B 0 1 p q)) D) :
    slot B y 0 (change B _ v y) = 2*slot B x 0 (change B _ v x) ∧
      slot B x (s+1) (change B _ v y) = 0 := by
  have h := large_good hk B 0 1 p q
  have w := congrArg (slot B y 2) (h.pair v y y)
  have a := congrArg (slot B x 3) (h.pair v y y)
  have i := congrArg (slot B y 3) (h.stop v z)
  have j := congrArg (slot B x 4) (h.stop v z)
  simp only [large,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at w a i j
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one,hs]
    at w a i j
  rw [i] at w
  rw [j] at a
  constructor
  · linear_combination -a/2
  rw [show s+1 = 1 by omega]
  linear_combination -w/2

set_option maxHeartbeats 3500000 in
theorem parameters (hk : 5 ≤ k)
    (v : Velocity (law B (large B c t p q)) D)
    (hf : slot B y 0 (change B _ v y) = 2*slot B x 0 (change B _ v x) ∧
      slot B x (s+1) (change B _ v y) = 0) : D p = 0 ∧ D q = 0 := by
  have h := large_good hk B c t p q
  have u := congrArg (slot B z 1) (h.pair v y y)
  have r := congrArg (slot B y (k-2)) (h.pair v y z)
  have a := congrArg (slot B x (k+s-1)) (h.pair v y z)
  have hq := congrArg (slot B y (k-1)) (h.pair v z z)
  have i := congrArg (slot B y 3) (h.stop v z)
  have b := congrArg (slot B y (k-2)) (h.stop v z)
  have j := congrArg (slot B x (k-1)) (h.stop v z)
  simp only [large,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at u r a hq i b j
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at u r a hq i b j
  have hz : slot B z 0 (change B _ v z) = 3*slot B x 0 (change B _ v x) := by
    rw [hf.1] at u
    linear_combination u
  rw [show k+s-1-(k-2) = s+1 by omega,show k+s-1-(s+3) = k-2-2 by omega,
    b,hf.1,hf.2,hz] at a
  have hx : ((k:ℂ)-5)*slot B x 0 (change B _ v x) = 0 := by
    by_cases hs : s = 0
    · simp only [hs,Nat.cast_zero] at a
      linear_combination a
    have he : (k+s-5:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k+s ≠ 5 by omega))
    rw [(mul_eq_zero.mp (show (k+s-5:ℂ)*slot B x 0 (change B _ v x) = 0 by
      linear_combination a)).resolve_left he,mul_zero]
  rw [show k-2-1 = k-1-2 by omega,b,j,hz] at r
  rw [show k-1-(k-2) = 1 by omega,i,hz,hf.1] at hq
  constructor
  · linear_combination r-p*hx
  linear_combination hq-q*hx

set_option maxHeartbeats 3200000 in
theorem short_vel (hk : k = 4) (hs : s ≤ 1)
    (v : Velocity (law B (short B p q)) D) : D p = 0 ∧ D q = 0 := by
  have h := short_good hk hs B p q
  have u := congrArg (slot B y 2) (h.pair v y y)
  have w := congrArg (slot B y 2) (h.pair v y z)
  have r := congrArg (slot B y 2) (h.pair v z z)
  have a := congrArg (slot B x 3) (h.pair v y y)
  have b := congrArg (slot B x 3) (h.pair v y z)
  have c := congrArg (slot B x 3) (h.pair v z z)
  have xz := congrArg (slot B x 3) (h.stop v z)
  have yz := congrArg (slot B y 2) (h.stop v z)
  simp only [short,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at u w r a b c xz yz
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hk]
    at u w r a b c xz yz
  simp [xz] at w
  simp [← w,yz] at a b c
  constructor
  · linear_combination a-p*(4*b-2*r)/3
  linear_combination c+u/2-2*q*(b+r)/3

set_option maxHeartbeats 3200000 in
theorem six_vel (hk : k = 4) (hs : s = 2)
    (v : Velocity (law B (six B p q)) D) : D p = 0 ∧ D q = 0 := by
  have h := six_good hk hs B p q
  have u := congrArg (slot B y 2) (h.pair v y y)
  have b := congrArg (slot B x 4) (h.pair v y z)
  have c := congrArg (slot B y 3) (h.pair v y z)
  have w := congrArg (slot B x 5) (h.pair v z z)
  have sx := congrArg (slot B x 5) (h.stop v y)
  have sy := congrArg (slot B y 3) (h.stop v z)
  have sz := congrArg (slot B x 4) (h.stop v z)
  simp only [six,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at u b c w sx sy sz
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hk,hs]
    at u b c w sx sy sz
  simp only [sx,sy,sz] at u b c w
  constructor
  · linear_combination c-p*(b-u)
  linear_combination w-2*q*(b-u)

set_option maxHeartbeats 3200000 in
theorem long_vel (hk : 3 ≤ k) (hs : k-1 ≤ s)
    (v : Velocity (law B (long B p q)) D) : D p = 0 ∧ D q = 0 := by
  have h := long_good hk hs B p q
  have u := congrArg (slot B x (k+s-2)) (h.pair v y y)
  have v' := congrArg (slot B x (k+s-2)) (h.pair v y z)
  have w := congrArg (slot B x (k+s-2)) (h.pair v z z)
  have a := congrArg (slot B y (k-1)) (h.pair v y y)
  have b := congrArg (slot B y (k-1)) (h.pair v y z)
  have c := congrArg (slot B y (k-1)) (h.pair v z z)
  have sx := congrArg (slot B x (k+s-1)) (h.stop v y)
  have sy := congrArg (slot B x (k+(k-2))) (h.stop v y)
  have sz := congrArg (slot B x k) (h.stop v z)
  have st := congrArg (slot B y 2) (h.stop v z)
  simp only [long,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len]
    at u v' w a b c sx sy sz st
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at u v' w a b c sx sy sz st
  rw [show k+s-1-k = k+s-2-(k-1) by omega] at sx
  rw [show k-2 = k-1-1 by omega] at sy sz
  have hy : slot B z 0 (change B _ v y) = 0 := by simpa [sx,st] using v'.symm
  simp only [hy,sx,sy,sz,st] at a b c u w
  constructor
  · linear_combination b-p*a-p*(w-u)/2
  linear_combination c-q*a-q*(w-u)

theorem uniform (hk : 3 ≤ k)
    (f : ∀ {d}, Frame (len k s) d → Vec 2 → Three → Three → Vec d)
    (hv : ∀ {d} (B : Frame (len k s) d) a, Valid B (f B a) x weight)
    (hp : ∀ {d} (B : Frame (len k s) d) i j, PolyVec (fun a ↦ f B a i j))
    (ht : ∀ {d} (B : Frame (len k s) d) (a : Vec 2), a 0 ≠ 0 → a 0 ≠ 1 →
      ∀ D, Leibniz D → Velocity (law B (f B a)) D → ∀ i, D (a i) = 0) :
    ModalityAtLeast (row k s) 2 := by
  refine (shape hk s).generic ?_ x f hv hp ht
  simp [row,block,wellFormed,List.all_replicate]

theorem positiveLower (hk : 5 ≤ k) (hs : 1 ≤ s) :
    ModalityAtLeast (row k s) 2 := by
  refine uniform (by omega) (fun B a ↦ large B 1 0 (a 0) (a 1))
    (fun B a ↦ large_good hk B 1 0 _ _) ?_ ?_
  · intro d B i j
    cases i <;> cases j <;> simp only [large]
    all_goals tower_linear
  intro d B a ha _ D hD v i
  obtain ⟨hp,hq⟩ := parameters hk v (positive hk hs hD ha v)
  fin_cases i
  · exact hp
  exact hq

theorem endingLower (hk : 5 ≤ k) (hs : s = 0) :
    ModalityAtLeast (row k s) 2 := by
  refine uniform (by omega) (fun B a ↦ large B 0 1 (a 0) (a 1))
    (fun B a ↦ large_good hk B 0 1 _ _) ?_ ?_
  · intro d B i j
    cases i <;> cases j <;> simp only [large]
    all_goals tower_linear
  intro d B a _ _ D hD v i
  obtain ⟨hp,hq⟩ := parameters hk v (ending hk hs hD v)
  fin_cases i
  · exact hp
  exact hq

theorem shortLower (hk : k = 4) (hs : s ≤ 1) :
    ModalityAtLeast (row k s) 2 := by
  refine uniform (by omega) (fun B a ↦ short B (a 0) (a 1))
    (fun B a ↦ short_good hk hs B _ _) ?_ ?_
  · intro d B i j
    cases i <;> cases j <;> simp only [short]
    all_goals tower_linear
  intro d B a _ _ D _ v i
  obtain ⟨hp,hq⟩ := short_vel hk hs v
  fin_cases i
  · exact hp
  exact hq

theorem sixLower (hk : k = 4) (hs : s = 2) :
    ModalityAtLeast (row k s) 2 := by
  refine uniform (by omega) (fun B a ↦ six B (a 0) (a 1))
    (fun B a ↦ six_good hk hs B _ _) ?_ ?_
  · intro d B i j
    cases i <;> cases j <;> simp only [six]
    all_goals tower_linear
  intro d B a _ _ D _ v i
  obtain ⟨hp,hq⟩ := six_vel hk hs v
  fin_cases i
  · exact hp
  exact hq

theorem longLower (hk : 3 ≤ k) (hs : k-1 ≤ s) :
    ModalityAtLeast (row k s) 2 := by
  refine uniform (by omega) (fun B a ↦ long B (a 0) (a 1))
    (fun B a ↦ long_good hk hs B _ _) ?_ ?_
  · intro d B i j
    cases i <;> cases j <;> simp only [long]
    all_goals tower_linear
  intro d B a _ _ D _ v i
  obtain ⟨hp,hq⟩ := long_vel hk hs v
  fin_cases i
  · exact hp
  exact hq
end HilbertModality.Tower.TernaryTwo
