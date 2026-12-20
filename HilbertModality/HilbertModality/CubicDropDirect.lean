import HilbertModality.CubicDropEnds

/-! The direct drop and a second-order comparison in the two-step case. -/
noncomputable section
namespace HilbertModality.Tower.CubicDrop
open Module Infinitesimal Three
variable {d m b s : ℕ} {B : Frame (len m b s) d} {D : ℂ →+ ℂ} {d₀ p q : ℂ}

set_option maxHeartbeats 2400000 in
theorem longTail (hm : 3 ≤ m) (hs : 3 ≤ s) (hb : b ≤ 1) (hD : Leibniz D)
    (v : Velocity (law B (tbl 2 s 4 (s+2) B 0 d₀ 1 p 0 q)) D) :
    D q = q * ((3-(s:ℂ)) * slot B x 0 (change B _ v x)) ∧
      (4 ≤ m+b → D p = 0) ∧ D d₀ = d₀ * ((3-(s:ℂ)) * slot B x 0 (change B _ v x)) := by
  have fit : Fits m b s 2 s 4 (s+2) := by constructor <;> omega
  have h := good fit B 0 d₀ 1 p 0 q
  have ax := congrArg (slot B x s) (h.pair v y y)
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bx := congrArg (slot B x (s+2)) (h.pair v y z)
  have by' := congrArg (slot B y 4) (h.pair v y z)
  have bz := congrArg (slot B z 2) (h.pair v y z)
  have sx := congrArg (slot B x (m+s)) (h.stop v z)
  have sy := congrArg (slot B x (m+b+2)) (h.stop v y)
  have sz := congrArg (slot B x (m+3)) (h.stop v z)
  have sw := congrArg (slot B x (m+b+1+(s-2))) (h.stop v y)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax ay az bx by' bz sx sy sz sw
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax ay az bx by' bz sx sy sz sw
  simp [sy] at ay
  rw [sy,ay] at bz
  rw [sx] at ax
  rw [sw,sx,az,ay] at bx
  refine ⟨?_,?_,?_⟩
  · linear_combination bx-3*q*bz
  · intro hk
    simp (disch := omega) [if_pos,sz,ay,az] at by'
    linear_combination by'-2*p*bz
  linear_combination ax-2*d₀*bz

set_option maxHeartbeats 3500000 in
theorem second (hm : m = 2) (hb : 4 ≤ b) (hs : s = 1) (hD : Leibniz D)
    (v : Velocity (law B (tbl 2 b (b+1) (b+3) B 0 1 0 p 1 q)) D) :
    D p = 0 ∧ D q = 0 := by
  have fit : Fits m b s 2 b (b+1) (b+3) := by constructor <;> omega
  have h := good fit B 0 1 0 p 1 q
  have ax := congrArg (slot B x b) (h.pair v y y)
  have a1 := congrArg (slot B x (b+1)) (h.pair v y y)
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have at' := congrArg (slot B y 3) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have a2 := congrArg (slot B z 1) (h.pair v y y)
  have bx := congrArg (slot B x (b+3)) (h.pair v y z)
  have by' := congrArg (slot B y (b+1)) (h.pair v y z)
  have b1 := congrArg (slot B y (b+2)) (h.pair v y z)
  have sx := congrArg (slot B x (m+b)) (h.stop v z)
  have s1 := congrArg (slot B x (m+(b+1))) (h.stop v z)
  have sy := congrArg (slot B y (m+2)) (h.stop v z)
  have st := congrArg (slot B y (m+3)) (h.stop v z)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax a1 ay at' az a2 bx by' b1 sx s1 sy st
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax a1 ay at' az a2 bx by' b1 sx s1 sy st
  rw [sx] at ax
  rw [s1] at a1
  rw [sy] at ay
  rw [st] at at'
  rw [sx,az] at by'
  rw [s1,az,a2] at b1
  rw [az,st] at bx
  constructor
  · linear_combination by'-p*ax
  have hx : slot B x 0 (change B _ v x) = 0 := by
    linear_combination b1-p*a1-ax
  rw [hx] at ax bx
  linear_combination bx-(3*q/2)*ax+(p/2)*at'+ay/2

theorem proportionalLower (hm : 2 ≤ m) (hb : b ≤ 3) (hs : s ≤ 3)
    (he : 4 ≤ m+b) (hf : 5 ≤ m+b+s) (hw : 3 ≤ b+s) (hu : b+s ≤ 4) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 3 4 5 := by constructor <;> omega
  apply lower fit (PolyOn.const id 0) (.const id 1) (.const id 0)
    (.coord id 0) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hp,hq⟩ := proportional hm hb hs he hf hw hu hD v
  fin_cases i
  · exact hp
  exact hq

theorem longTwoLower (hm : 3 ≤ m) (hb : 3 ≤ b) (hs : s ≤ 1) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 3 (b+1) (b+2) := by constructor <;> omega
  apply lower fit (PolyOn.const id 0) (.coord id 0) (.const id 1)
    (.const id 1) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hp,hq⟩ := longTwo hm hb hs hD v
  fin_cases i
  · exact hp
  exact hq

theorem endTwoLower (hm : 3 ≤ m) (ht : b+s = 2) (hbs : b = 0 ∨ b = 2)
    (hu : 4 ≤ m+b) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 3 4 5 := by constructor <;> omega
  apply lower fit (PolyOn.const id 0) (.const id 0) (.const id 1)
    (.coord id 0) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hp,hq⟩ := endTwo hm ht hbs hu hD v
  fin_cases i
  · exact hp
  exact hq

theorem secondLower (hm : m = 2) (hb : 4 ≤ b) (hs : s = 1) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 b (b+1) (b+3) := by constructor <;> omega
  apply lower fit (PolyOn.const id 0) (.const id 1) (.const id 0)
    (.coord id 0) (.const id 1) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hp,hq⟩ := second hm hb hs hD v
  fin_cases i
  · exact hp
  exact hq
end HilbertModality.Tower.CubicDrop
