import HilbertModality.CubicDropFamily
import HilbertModality.QuarticObstructions

/-! Infinitesimal obstructions at short endings of binary cubic strings. -/
noncomputable section
namespace HilbertModality.Tower.CubicDrop
open Module Infinitesimal Three
variable {d m b s : ℕ} {B : Frame (len m b s) d} {D : ℂ →+ ℂ} {d₀ h₀ p q : ℂ}

set_option maxHeartbeats 1800000 in
theorem short (hm : 2 ≤ m) (hb : b ≤ 1) (hs : s ≤ 1) (hu : 1 ≤ b+s) (hD : Leibniz D)
    (hp : p ≠ 0) (hb' : 0 < b → 6+2*(m:ℂ)-m*p ≠ 0)
    (hs' : b = 0 → 2*(m:ℂ)+4-(m-1:ℂ)*p ≠ 0)
    (v : Velocity (law B (tbl 1 1 2 3 B 0 1 h₀ p 0 0)) D) :
    D h₀ = 0 ∧ D p = 0 := by
  have fit : Fits m b s 1 1 2 3 := by constructor <;> omega
  have h := good fit B 0 1 h₀ p 0 0
  have ax := congrArg (slot B x 1) (h.pair v y y)
  have ay := congrArg (slot B y 1) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bx := congrArg (slot B x 2) (h.pair v y z)
  have by' := congrArg (slot B y 2) (h.pair v y z)
  have bz := congrArg (slot B z 1) (h.pair v y z)
  have sx := congrArg (slot B x (m+1)) (h.stop v z)
  have sy := congrArg (slot B y (m+1)) (h.stop v z)
  have xx := congrArg (slot B x (m+b+1)) (h.stop v y)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax ay az bx by' bz sx sy xx
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax ay az bx by' bz sx sy xx
  have hx : slot B x 0 (change B (tbl 1 1 2 3 B 0 1 h₀ p 0 0) v x) =
      slot B y 0 (change B (tbl 1 1 2 3 B 0 1 h₀ p 0 0) v y) := by
    linear_combination (ax-sx)/2
  have hy : slot B y 0 (change B (tbl 1 1 2 3 B 0 1 h₀ p 0 0) v x) = 0 := by
    rw [sx,mul_zero,zero_add] at bx
    by_cases h : 0 < b
    · simp only [if_pos h] at sy
      apply mul_left_cancel₀ (mul_ne_zero hp (hb' h))
      rw [mul_zero]
      linear_combination 2*bx+p*ay+(2-p)*sy
    simp only [if_pos (by omega : 0 < s),show b = 0 by omega,Nat.cast_zero] at xx
    apply mul_left_cancel₀ (hs' (by omega))
    rw [mul_zero]
    linear_combination bx+ay+(2-p)*xx
  simp [hy,sx] at bx
  have hz : slot B x 0 (change B (tbl 1 1 2 3 B 0 1 h₀ p 0 0) v y) = 0 := by
    rw [hy,add_zero] at ay
    have hty : slot B y 1 (change B (tbl 1 1 2 3 B 0 1 h₀ p 0 0) v z) = 0 := by
      by_cases hh : 0 < b
      · simpa [hh,hy] using sy
      have hv : slot B x 0 (change B (tbl 1 1 2 3 B 0 1 h₀ p 0 0) v y) = 0 := by
        simpa [show 0 < s by omega,hy] using xx
      linear_combination ay+2*hv
    linear_combination (hty-ay)/2
  simp [hy,hz] at ay
  rw [hx,hy,ay,sx,az] at by'
  rw [hx,hy,ay,hz] at bz
  constructor
  · linear_combination bz
  linear_combination by'

theorem small (hm : 2 ≤ m) (hb : b ≤ 1) (hs : s ≤ 1) (hu : 1 ≤ b+s) :
    ModalityAtLeast (row m b s) 2 := by
  let t : ℕ := if b = 0 then 2*m+4 else 6+2*m
  let u : ℕ := if b = 0 then m-1 else m
  have ht : (t:ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by unfold t;split <;> omega)
  have hv : (u:ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by unfold u;split <;> omega)
  apply lower (by constructor <;> omega : Fits m b s 1 1 2 3) (PolyOn.const id 0)
    (.const id 1) (.coord id 1) ((PolyOn.const id ((t:ℂ)/u)).mul (.coord id 0))
    (.const id 0) (.const id 0)
  intro d B a ha h1 D hD v i
  let p := (t:ℂ)/u * a 0
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero ht hv) ha
  have he : (u:ℂ)*p = t*a 0 := by unfold p;field_simp
  have hf : (t:ℂ)-u*p ≠ 0 := by
    rw [he]
    simpa only [mul_sub,mul_one] using
      (mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm h1)) : (t:ℂ)*(1-a 0) ≠ 0)
  have hg : 0 < b → 6+2*(m:ℂ)-m*p ≠ 0 := by intro h;simpa [t,u,h.ne'] using hf
  have hh : b = 0 → 2*(m:ℂ)+4-(m-1:ℂ)*p ≠ 0 := by
    intro h;simpa [t,u,h,Nat.cast_sub (show 1 ≤ m by omega)] using hf
  obtain ⟨hq,hr⟩ := short hm hb hs hu hD hp hg hh v
  fin_cases i
  · have hw := congrArg D he
    rw [hD u p,hD t (a 0),Binary.Four.leib_nat hD t,Binary.Four.leib_nat hD u,hr] at hw
    exact (mul_eq_zero.mp (show (t:ℂ)*D (a 0) = 0 by simpa using hw.symm)).resolve_left ht
  exact hq

set_option maxHeartbeats 2200000 in
theorem proportional (hm : 2 ≤ m) (hb : b ≤ 3) (hs : s ≤ 3)
    (he : 4 ≤ m+b) (hf : 5 ≤ m+b+s) (hw : 3 ≤ b+s) (hu : b+s ≤ 4) (hD : Leibniz D)
    (v : Velocity (law B (tbl 2 3 4 5 B 0 1 0 p 0 q)) D) :
    D p = 0 ∧ D q = 0 := by
  have fit : Fits m b s 2 3 4 5 := by constructor <;> omega
  have h := good fit B 0 1 0 p 0 q
  have ax := congrArg (slot B x 3) (h.pair v y y)
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bx := congrArg (slot B x 5) (h.pair v y z)
  have by' := congrArg (slot B y 4) (h.pair v y z)
  have bz := congrArg (slot B z 2) (h.pair v y z)
  have sx := congrArg (slot B x (m+3)) (h.stop v z)
  have sy := congrArg (slot B y (m+2)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax ay az bx by' bz sx sy
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax ay az bx by' bz sx sy
  have hy : slot B y 2 (change B (tbl 2 3 4 5 B 0 1 0 p 0 q) v z) = 0 := by
    by_cases he' : 2 < m
    · simp only [if_pos he'] at bz
      linear_combination (ay-2*bz)/3
    exact sy (by omega)
  rw [sx] at ax
  rw [sx,az] at by'
  rw [az,hy] at bx
  constructor
  · linear_combination by'-p*ax
  rw [hy] at ay
  linear_combination bx-(3*q/2)*ax+(p/2)*ay

set_option maxHeartbeats 2400000 in
theorem longTwo (hm : 3 ≤ m) (hb : 3 ≤ b) (hs : s ≤ 1) (hD : Leibniz D)
    (v : Velocity (law B (tbl 2 3 (b+1) (b+2) B 0 d₀ 1 1 0 q)) D) :
    D d₀ = 0 ∧ D q = 0 := by
  have fit : Fits m b s 2 3 (b+1) (b+2) := by constructor <;> omega
  have h := good fit B 0 d₀ 1 1 0 q
  have ax := congrArg (slot B x 3) (h.pair v y y)
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bx := congrArg (slot B x (b+2)) (h.pair v y z)
  have by' := congrArg (slot B y (b+1)) (h.pair v y z)
  have bz := congrArg (slot B z 2) (h.pair v y z)
  have sx := congrArg (slot B x (m+3)) (h.stop v z)
  have sy := congrArg (slot B y (m+2)) (h.stop v z)
  have sz := congrArg (slot B x (m+b)) (h.stop v z)
  have sw := congrArg (slot B y (m+(b-1))) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax ay az bx by' bz sx sy sz sw
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax ay az bx by' bz sx sy sz sw
  rw [sy] at ay bz
  rw [sx] at ax
  rw [sz,az,sw] at bx by'
  constructor
  · linear_combination ax-2*d₀*bz+d₀*ay
  linear_combination bx-q*by'-q*bz+((1+q)/2)*ay

set_option maxHeartbeats 2400000 in
theorem endTwo (hm : 3 ≤ m) (ht : b+s = 2) (hbs : b = 0 ∨ b = 2)
    (hu : 4 ≤ m+b) (hD : Leibniz D)
    (v : Velocity (law B (tbl 2 3 4 5 B 0 0 1 p 0 q)) D) :
    D p = 0 ∧ D q = 0 := by
  have fit : Fits m b s 2 3 4 5 := by constructor <;> omega
  have h := good fit B 0 0 1 p 0 q
  have ax := congrArg (slot B x 3) (h.pair v y y)
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bx := congrArg (slot B x 5) (h.pair v y z)
  have by' := congrArg (slot B y 4) (h.pair v y z)
  have bz := congrArg (slot B z 2) (h.pair v y z)
  have sx := congrArg (slot B x (m+b+2)) (h.stop v y)
  have sy := congrArg (slot B y (m+2)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax ay az bx by' bz sx sy
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax ay az bx by' bz sx sy
  have hy : slot B x 1 (change B (tbl 2 3 4 5 B 0 0 1 p 0 q) v y) = 0 := by
    rcases hbs with hb | hb
    · exact sx (by omega)
    linear_combination (sy (by omega) - ay)/2
  simp [hy] at ay
  rw [hy,ay] at bz
  rw [hy,az,ax] at bx
  rw [ay,az,ax] at by'
  constructor
  · linear_combination by'-2*p*bz
  linear_combination bx-3*q*bz
end HilbertModality.Tower.CubicDrop
