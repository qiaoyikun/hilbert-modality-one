import HilbertModality.BinaryDoubleFamily

/-! Coefficients at the leading and next orders, including the two scaling resonances. -/
noncomputable section
namespace HilbertModality.Tower.BinaryCubic
open Module Infinitesimal Three
variable {d k s r n : ℕ} {B : Frame (len k s) d} {D : ℂ →+ ℂ} {l m A C : ℂ}

section
variable (hk : 4 ≤ k) (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : s ≤ n)
variable (v : Velocity (law B (tbl r n B l m A C)) D)
include hk hs hr hn

set_option maxHeartbeats 700000 in
theorem lead (hn' : n+1 = 2*r) (hs' : r ≤ s)
    (hk' : r+2 ≤ k) (ht : r+2 < k ∨ A = 0) :
    slot B y 0 (change B (tbl r n B l m A C) v y) =
      r*slot B x 0 (change B (tbl r n B l m A C) v x) ∧ D l = 0 := by
  have h := good hk hs hr hn B l m A C
  have p := py hk hs hr hn v
  have g := gz hk hs hr hn v
  have q := pz hk hs hr hn v
  have h1 := congrArg (slot B y r) (h.pair v y y)
  have h2 := congrArg (slot B x n) (h.pair v y y)
  have h3 := congrArg (slot B y (k-1)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at h1 h2 h3
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,g,p,q]
    at h1 h2 h3
  have hz : slot B y r (change B (tbl r n B l m A C) v z) = 0 := by
    rcases hk'.eq_or_lt with h|h
    · rw [show k-1-1 = r by omega] at h3
      simpa [ht.resolve_left (not_lt_of_ge h.ge)] using h3
    exact g r (by omega)
  rw [hz] at h1
  have he : (n:ℂ)+1 = 2*r := by exact_mod_cast hn'
  constructor
  · linear_combination -h1
  linear_combination h2-2*l*h1-l*slot B x 0 (change B (tbl r n B l m A C) v x)*he

end

set_option maxHeartbeats 850000 in
theorem off (hs : 1 ≤ s) (hk : k = 2*s+3)
    (hD : Leibniz D)
    (v : Velocity (law B (tbl k (k-2) B 1 0 A C)) D) : D A = 0 ∧ D C = 0 := by
  have h4 : 4 ≤ k := by omega
  have h2 : 2 ≤ k := by omega
  have hn : s ≤ k-2 := by omega
  have h := good h4 hs h2 hn B 1 0 A C
  have p := py h4 hs h2 hn v
  have g := gz h4 hs h2 hn v
  have q := pz h4 hs h2 hn v
  have h1 := congrArg (slot B y (s+1)) (h.pair v y y)
  have h2 := congrArg (slot B x (k-2)) (h.pair v y y)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at h1 h2
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,g,p,q,hD.one]
    at h1 h2
  have ha := edge h4 hs (by omega) hn v
  have hc := tip h4 hs (by omega) hn v (by omega)
    (.inr ⟨by omega,by linear_combination -h1/2⟩)
  have he : (k:ℂ) = 2*s+3 := by exact_mod_cast hk
  constructor
  · linear_combination ha-A*h2
  linear_combination hc-3*C*h2/2+C*slot B x 0 (change B (tbl k (k-2) B 1 0 A C) v x)*he/2

theorem off_lower (hs : 1 ≤ s) (hk : k = 2*s+3) : ModalityAtLeast (row k s) 2 := by
  apply lower (by omega) hs (by omega : 2 ≤ k) (by omega : s ≤ k-2)
    (PolyOn.const id 1) (PolyOn.const id 0) (PolyOn.coord id 0) (PolyOn.coord id 1)
  intro d B a _ _ D hD v i
  have h := off hs hk hD v
  fin_cases i
  · exact h.1
  exact h.2

theorem scaled (hr : 2 ≤ r) (hk : r+2 ≤ k) (hs : r ≤ s) (he : k+s = 3*r) :
    ModalityAtLeast (row k s) 2 := by
  let n := 2*r-1
  have hn : n+1 = 2*r := by unfold n;omega
  have h4 : 4 ≤ k := by omega
  have h1 : 1 ≤ s := by omega
  have hi : s ≤ n := by omega
  apply lower h4 h1 hr hi (PolyOn.coord id 0) (PolyOn.const id 0)
    (PolyOn.const id 0) (PolyOn.coord id 1)
  intro d B a _ _ D _ v i
  obtain ⟨hx,hl⟩ := lead h4 h1 hr hi v hn hs hk (.inr rfl)
  fin_cases i
  · exact hl
  change D (id a 1) = 0
  have hw : (k:ℂ)+s = 3*r := by exact_mod_cast he
  rw [tip h4 h1 hr hi v (by omega) (.inl rfl),hw,hx]
  ring

theorem five (hs : 2 ≤ s) (hu : s ≤ 3) : ModalityAtLeast (row 5 s) 2 := by
  have h1 : 1 ≤ s := by omega
  apply lower (by decide) h1 (by decide : 2 ≤ 2) hu (PolyOn.coord id 0) (PolyOn.const id 0)
    (PolyOn.coord id 1) (PolyOn.const id 0)
  intro d B a _ _ D _ v i
  obtain ⟨hx,hl⟩ := lead (by decide) h1 (by decide) hu v (by decide) hs
    (by decide) (.inl (by decide))
  fin_cases i
  · exact hl
  change D (id a 1) = 0
  rw [edge (by decide) h1 (by decide) hu v,hx]
  push_cast
  ring

variable (hk : 4 ≤ k) (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : s ≤ n)
variable (v : Velocity (law B (tbl r n B l m A C)) D)
include hk hs hr hn

set_option maxHeartbeats 1100000 in
theorem next_coeff (hn' : n+1 = 2*r) (hs' : r ≤ s) (hr' : 3 ≤ r)
    (hk' : r+3 ≤ k) (ht : r+3 < k ∨ A = 0) :
    D m = -slot B x 0 (change B (tbl r n B l m A C) v x)*m -
      (1+4*l)*slot B x r (change B (tbl r n B l m A C) v y) := by
  have h := good hk hs hr hn B l m A C
  have p := py hk hs hr hn v
  have g := gz hk hs hr hn v
  have q := pz hk hs hr hn v
  have h1 := congrArg (slot B y (r+1)) (h.pair v y y)
  have h2 := congrArg (slot B x (n+1)) (h.pair v y y)
  have h3 := congrArg (slot B y (k-1)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    slot_col,shift_zero,smul_eq_mul,len]
    at h1 h2 h3
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,g,p,q]
    at h1 h2 h3
  have hz : slot B y (r+1) (change B (tbl r n B l m A C) v z) = 0 := by
    rcases hk'.eq_or_lt with h|h
    · rw [show k-1-1 = r+1 by omega] at h3
      simpa [ht.resolve_left (not_lt_of_ge h.ge)] using h3
    exact g _ (by omega)
  rw [hz] at h1
  rw [show n+1-r = r by omega] at h2
  have he : (n:ℂ)+1 = 2*r := by exact_mod_cast hn'
  have hl := (lead hk hs hr hn v hn' hs' (by omega) (.inl (by omega))).1
  let u := change B (tbl r n B l m A C) v x
  linear_combination h2-2*l*h1+2*m*hl-(l*slot B x 1 u+m*slot B x 0 u)*he
end HilbertModality.Tower.BinaryCubic
