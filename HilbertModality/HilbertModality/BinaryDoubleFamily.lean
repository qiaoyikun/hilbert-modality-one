import HilbertModality.CyclicOpen

/-! Double tangent table, shifted coefficient bounds and endpoint equations for row B. -/
noncomputable section
namespace HilbertModality.Tower.BinaryCubic
open Module Infinitesimal Three
variable {d k s r n : ℕ}

def len (k s : ℕ) : Three → ℕ
  | x => k+s
  | y => k
  | z => 1

def weight : Three → ℕ
  | z => 1
  | _ => 0

def tbl (r n : ℕ) (B : Frame (len k s) d) (l m A C : ℂ) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B z 0 + (col B y r + l • col B x n + m • col B x (n+1))
  | y,z | z,y => A • col B y (k-1) + C • col B x (k+s-1)
  | z,z => A • (l • col B x (k-1+n))

theorem pure (r n) (B : Frame (len k s) d) (l m A C : ℂ) (i : Three) :
    tbl r n B l m A C x i = col B i 1 := by cases i <;> rfl

theorem good (hk : 4 ≤ k) (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : s ≤ n)
    (B : Frame (len k s) d) (l m A C : ℂ) : Valid B (tbl r n B l m A C) x weight := by
  have h : Pairs B (tbl r n B l m A C) := by
    tower_pairs tbl along len
  have hp := pure r n B l m A C
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples tbl along len using h.mul
  · tower_layers [tbl, weight]
  intro i t ht
  cases i <;> simp only [weight] at ht <;> try omega
  obtain rfl : t = 0 := by omega
  have hv := Submodule.sub_mem _ (h.pair_mem y y) (Submodule.add_mem _
    (Submodule.add_mem _ (h.column_mem hp y (by omega : 1 ≤ r))
      (Submodule.smul_mem _ l (h.column_mem hp x (by omega : 1 ≤ n))))
    (Submodule.smul_mem _ m (h.column_mem hp x (by omega : 1 ≤ n+1))))
  simpa only [tbl,add_sub_cancel_right] using hv

section
variable {B : Frame (len k s) d} {D : ℂ →+ ℂ} {l m A C : ℂ}

def row (k s : ℕ) := [1,2,3] ++ block 2 (k-2) ++ block 1 s

theorem shape (hk : 4 ≤ k) (s) : Shape (row k s) (len k s) weight := by
  intro i
  simp only [row,Three.sum,List.drop_append_eq_append_drop,List.length_append,
    List.sum_append,List.drop_succ_cons,blocksum,firstsum]
  rcases i with _|_|i <;> simp [block,len,weight] <;> omega

theorem lower (hk : 4 ≤ k) (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : s ≤ n)
    {f g h l : Vec 2 → ℂ} (hf : PolyOn id f) (hg : PolyOn id g)
    (hh : PolyOn id h) (hl : PolyOn id l)
    (ht : ∀ {d} (B : Frame (len k s) d) (a : Vec 2), a 0 ≠ 0 → a 0 ≠ 1 →
      ∀ D, Leibniz D → Velocity (law B (tbl r n B (f a) (g a) (h a) (l a))) D →
        ∀ i, D (a i) = 0) : ModalityAtLeast (row k s) 2 := by
  refine (shape hk s).generic ?_ x (fun B a ↦ tbl r n B (f a) (g a) (h a) (l a))
    (fun B a ↦ good hk hs hr hn B _ _ _ _) ?_ ht
  · simp [row,block,wellFormed,List.all_replicate]
  intro d B i j
  cases i <;> cases j <;> simp only [tbl]
  all_goals
    repeat' first
      | apply PolyVec.const
      | apply PolyVec.add
      | apply PolyVec.smul hf
      | apply PolyVec.smul hg
      | apply PolyVec.smul hh
      | apply PolyVec.smul hl

variable (hk : 4 ≤ k) (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : s ≤ n)
variable (v : Velocity (law B (tbl r n B l m A C)) D)
include hk hs hr hn

theorem py (i) (hi : i+1 < s ∨ i < s ∧ s < n) :
    slot B x i (change B (tbl r n B l m A C) v y) = 0 := by
  have h := good hk hs hr hn B l m A C
  have hh := congrArg (slot B x (k+i)) (h.stop v y)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at hh
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at hh
  simpa using hh

theorem gz (i) (hi : i < k-2) :
    slot B y i (change B (tbl r n B l m A C) v z) = 0 := by
  have h := good hk hs hr hn B l m A C
  have hh := congrArg (slot B y (i+1)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at hh
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at hh
  simpa using hh

theorem pz (i) (hi : i < k+s-2) :
    slot B x i (change B (tbl r n B l m A C) v z) = 0 := by
  have h := good hk hs hr hn B l m A C
  have hh := congrArg (slot B x (i+1)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at hh
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub]
    at hh
  simpa using hh

end

variable {B : Frame (len k s) d} {D : ℂ →+ ℂ} {l m A C : ℂ}

variable (hk : 4 ≤ k) (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : s ≤ n)
variable (v : Velocity (law B (tbl r n B l m A C)) D)
include hk hs hr hn

set_option maxHeartbeats 1200000 in
theorem edge :
    D A = (2*slot B y 0 (change B (tbl r n B l m A C) v y) -
      (k-1:ℂ)*slot B x 0 (change B (tbl r n B l m A C) v x))*A := by
  have h := good hk hs hr hn B l m A C
  have p := py hk hs hr hn v
  have g := gz hk hs hr hn v
  have q := pz hk hs hr hn v
  have sz := congrArg (slot B z 0) (h.pair v y y)
  have la := congrArg (slot B y (k-1)) (h.pair v y z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at sz la
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,g,p,q]
    at sz la
  linear_combination la+A*sz

set_option maxHeartbeats 1500000 in
theorem tip (hn' : s < n)
    (ha : A = 0 ∨ s+1 < n ∧ slot B x s (change B (tbl r n B l m A C) v y) = 0) :
    D C = (3*slot B y 0 (change B (tbl r n B l m A C) v y) -
      ((k:ℂ)+s)*slot B x 0 (change B (tbl r n B l m A C) v x))*C := by
  have h := good hk hs hr hn B l m A C
  have p := py hk hs hr hn v
  have g := gz hk hs hr hn v
  have q := pz hk hs hr hn v
  have sz := congrArg (slot B z 0) (h.pair v y y)
  have la := congrArg (slot B x (k+s-1)) (h.pair v y z)
  have hy := congrArg (slot B y (k-1)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at sz la hy
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,g,p,q]
    at sz la hy
  rw [show k+s-1-(k-1) = s by omega] at la
  rcases ha with hA|⟨ht,hv⟩
  · simp [hA] at hy
    have he (i) (hi : i ≤ k-2) : slot B y i (change B (tbl r n B l m A C) v z) = 0 := by
      rcases hi.eq_or_lt with h|h
      · rwa [show i = k-1-1 by omega]
      exact g _ h
    simp (disch := omega) [he,hA] at la
    linear_combination la+C*sz
  simp (disch := omega) [if_neg,g,hv] at la
  linear_combination la+C*sz
end HilbertModality.Tower.BinaryCubic
