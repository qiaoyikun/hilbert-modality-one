import HilbertModality.CyclicPowers

/-! Coefficient formulas for products and first-order generator changes. -/
noncomputable section
namespace HilbertModality.Tower
open Module Infinitesimal
variable {ι : Type} {ℓ w : ι → ℕ} {d n : ℕ} {B : Frame ℓ d} {C : ι → ι → Vec d}

def slot (B : Frame ℓ d) (i : ι) (a : ℕ) : Vec d →ₗ[ℂ] ℂ :=
  if h : a < ℓ i then B.coord ⟨i,a,h⟩ else 0

theorem slot_fin (i : ι) (a : Fin (ℓ i)) : slot B i a.val = B.coord ⟨i,a⟩ := dif_pos a.isLt

theorem slot_out {i : ι} (h : ℓ i ≤ n) (x : Vec d) : slot B i n x = 0 := by
  rw [slot,dif_neg (not_lt.mpr h)];rfl

theorem slot_col [DecidableEq ι] (B : Frame ℓ d) (i j : ι) (n m : ℕ) :
    slot B i n (col B j m) = if j = i ∧ m = n ∧ n < ℓ i then 1 else 0 := by
  by_cases hi : n < ℓ i
  · by_cases hj : m < ℓ j
    · rw [slot,dif_pos hi,col,dif_pos hj,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
      by_cases he : j = i
      · subst j;simp [hi]
      simp [he]
    rw [col_out B (not_lt.mp hj),map_zero,if_neg]
    rintro ⟨rfl,rfl,hh⟩
    exact hj hh
  rw [slot_out (not_lt.mp hi)]
  simp [hi]

theorem slot_shift (B : Frame ℓ d) (i : ι) (n a : ℕ) (x : Vec d) :
    slot B i n (shift B a x) = if a ≤ n ∧ n < ℓ i then slot B i (n-a) x else 0 := by
  classical
  split
  · rename_i h
    suffices he : (slot B i n).comp (shift B a) = slot B i (n-a) from DFunLike.congr_fun he x
    apply B.ext
    rintro ⟨j,b⟩
    rw [LinearMap.comp_apply,← col_fin,shift_col,slot_col,slot_col]
    congr 1
    apply propext
    exact and_congr_right fun _ ↦ by omega
  rename_i h
  suffices he : (slot B i n).comp (shift B a) = 0 from DFunLike.congr_fun he x
  apply B.ext
  rintro ⟨j,b⟩
  rw [LinearMap.comp_apply,← col_fin,shift_col,slot_col,if_neg (by omega)]
  rfl

def spread (B : Frame ℓ d) (x : Vec d) (i : ι) : End ℂ (Vec d) :=
  ∑ a : Fin (ℓ i), slot B i a.val x • shift B a.val

theorem Pairs.expand [Fintype ι] (h : Pairs B C) (i : ι) (n : ℕ) (x : Vec d) :
    law B C (col B i n) x = ∑ j, spread B x j (shift B n (C i j)) := by
  conv_lhs => rw [← B.sum_repr x,map_sum]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [spread,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_smul,LinearMap.smul_apply,slot_fin,Basis.coord_apply,← shift_add]
  rw [← col_fin,h.mul,Nat.add_comm a.val]

theorem slot_spread [DecidableEq ι] (B : Frame ℓ d) (i : ι) (n : ℕ) (x : Vec d)
    (j k : ι) (a : ℕ) : slot B i n (spread B x j (col B k a)) =
      if k = i ∧ a ≤ n ∧ n < ℓ i then slot B j (n-a) x else 0 := by
  simp only [spread,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    smul_eq_mul,shift_col,slot_col]
  split
  · rename_i h
    by_cases hj : n-a < ℓ j
    · rw [Fintype.sum_eq_single (⟨n-a,hj⟩ : Fin (ℓ j))]
      · simp only [if_pos (show k = i ∧ (n-a)+a = n ∧ n < ℓ i from
          ⟨h.1,Nat.sub_add_cancel h.2.1,h.2.2⟩),mul_one]
      intro b hb
      rw [if_neg (fun he ↦ hb (Fin.ext (show b.val = n-a by omega))),mul_zero]
    rw [slot_out (not_lt.mp hj)]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (by omega),mul_zero]
  rename_i h
  apply Finset.sum_eq_zero
  intro b _
  rw [if_neg (fun he ↦ h ⟨he.1,by omega,he.2.2⟩),mul_zero]

variable {p : ι} {D : ℂ →+ ℂ}

theorem Pairs.velocity (h : Pairs B C) (hp : ∀ i, C p i = col B i 1)
    (v : Velocity (law B C) D) (i : ι) (a : ℕ) :
    v.op (col B i a) =
      shift B a (v.op (col B i 0)) +
        (a : ℂ) • law B C (col B i (a-1)) (v.op (col B p 0)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he : col B i (a+1) = law B C (col B p 0) (col B i a) := by
      rw [h.pure hp,shift_col,Nat.zero_add,Nat.add_comm 1]
    conv_lhs => rw [he,v.product,h.comm,h.pure hp,ih,map_add,map_smul,← shift_add,
      ← h.shift_left,shift_col]
    simp only [Nat.zero_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    cases a with
    | zero => simp [add_comm]
    | succ a =>
      rw [Nat.add_sub_cancel,Nat.add_comm 1 a,Nat.add_comm 1 (a+1)]
      abel

def change (B : Frame ℓ d) (C : ι → ι → Vec d) (v : Velocity (law B C) D) (i : ι) :=
  v.op (col B i 0)

theorem Pairs.relation (h : Pairs B C) (v : Velocity (law B C) D) (i j : ι) :
    v.op (C i j) =
      law B C (col B j 0) (change B C v i) + law B C (col B i 0) (change B C v j) := by
  rw [← h.base,v.product,h.comm]
  rfl

theorem Pairs.cut (h : Pairs B C) (hp : ∀ i, C p i = col B i 1)
    (v : Velocity (law B C) D) (i : ι) :
    shift B (ℓ i) (change B C v i) +
      (ℓ i : ℂ) • law B C (col B i (ℓ i-1)) (change B C v p) = 0 := by
  unfold change
  rw [← h.velocity hp,col_out B le_rfl,map_zero]

theorem Valid.diff (h : Valid B C p w) (v : Velocity (law B C) D) (i : ι) (a : ℕ) :
    v.op (col B i a) =
      shift B a (change B C v i) +
        (a : ℂ) • law B C (col B i (a-1)) (change B C v p) :=
  h.velocity h.pure v i a

theorem Valid.pair (h : Valid B C p w) (v : Velocity (law B C) D) (i j : ι) :
    v.op (C i j) =
      law B C (col B j 0) (change B C v i) + law B C (col B i 0) (change B C v j) :=
  h.relation v i j

theorem Valid.stop (h : Valid B C p w) (v : Velocity (law B C) D) (i : ι) :
    shift B (ℓ i) (change B C v i) +
      (ℓ i : ℂ) • law B C (col B i (ℓ i-1)) (change B C v p) = 0 :=
  h.cut h.pure v i
end HilbertModality.Tower
