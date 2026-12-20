import HilbertModality.CubicDropDirect
import HilbertModality.BinaryTwoLower
import HilbertModality.BinaryPairBound

/-! Two independent parameters for every remaining binary first defect. -/
noncomputable section
namespace HilbertModality.Tower.CubicDrop
open Module Infinitesimal Three
variable {d m b s : ℕ} {B : Frame (len m b s) d} {D : ℂ →+ ℂ} {d₀ p q : ℂ}

set_option maxHeartbeats 3000000 in
theorem interior (hm : 2 ≤ m) (hb : 2 ≤ b) (hs : 2 ≤ s) (hD : Leibniz D)
    (v : Velocity (law B (tbl 2 (s+1) (b+2) (b+s+1) B 1 d₀ 0 p 0 q)) D) :
    D d₀ = d₀ * (2-s:ℂ) * slot B x 0 (change B _ v x) ∧
      D p = p * (2-b:ℂ) * slot B x 0 (change B _ v x) ∧
      D q = q * (4-b-s:ℂ) * slot B x 0 (change B _ v x) := by
  have fit : Fits m b s 2 (s+1) (b+2) (b+s+1) := by constructor <;> omega
  have h := good fit B 1 d₀ 0 p 0 q
  have ax := congrArg (slot B x (s+1)) (h.pair v y y)
  have ay := congrArg (slot B y 2) (h.pair v y y)
  have az := congrArg (slot B z 0) (h.pair v y y)
  have bx := congrArg (slot B x (b+s+1)) (h.pair v y z)
  have by' := congrArg (slot B y (b+2)) (h.pair v y z)
  have sx := congrArg (slot B x (m+(s+1))) (h.stop v z)
  have sy := congrArg (slot B y (m+2)) (h.stop v z)
  have sz := congrArg (slot B x (m+(b+1))) (h.stop v z)
  have sw := congrArg (slot B y (m+b)) (h.stop v z)
  have ty := congrArg (slot B x (m+b+2)) (h.stop v y)
  have tw := congrArg (slot B x (m+b+1+(s-1))) (h.stop v y)
  simp only [tbl,h.diff,h.expand,Three.sum,v.scalar,map_add,map_smul,shift_col,
    map_zero,LinearMap.smul_apply,LinearMap.add_apply,slot_spread,slot_shift,
    map_sub,LinearMap.sub_apply,
    slot_col,shift_zero,smul_eq_mul,len,square,cubic,form]
    at ax ay az bx by' sx sy sz sw ty tw
  simp (disch := omega) [if_pos,if_neg,Nat.sub_add_cancel,Nat.cast_sub,hD.one]
    at ax ay az bx by' sx sy sz sw ty tw
  rw [show m+b+s-(m+b+1) = s-1 by omega] at tw
  rw [show b+s-(b+1) = s-1 by omega] at bx
  rw [sy,ty] at ay
  rw [sx,tw] at ax
  rw [tw,az,sw] at bx
  rw [sw,sz,az] at by'
  refine ⟨?_,?_,?_⟩
  · linear_combination ax-2*d₀*ay
  · linear_combination by'-2*p*ay
  linear_combination bx-3*q*ay

theorem longTailLower (hm : 3 ≤ m) (hs : 3 ≤ s) (hb : b ≤ 1) (he : 4 ≤ m+b) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 s 4 (s+2) := by constructor <;> omega
  apply lower fit (PolyOn.const id 0) (.const id 1) (.const id 1)
    (.coord id 0) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hq,hp,hd⟩ := longTail hm hs hb hD v
  rw [hD.one,one_mul] at hd
  fin_cases i
  · exact hp he
  rw [← hd,mul_zero] at hq
  exact hq

theorem threeLower (hm : m = 3) (hs : s = 3) (hb : b = 0) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 s 4 (s+2) := by constructor <;> omega
  apply lower fit (PolyOn.const id 0) (.coord id 0) (.const id 1)
    (.const id 0) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hq,_,hd⟩ := longTail hm.ge hs.ge (by omega) hD v
  simp [hs] at hd hq
  fin_cases i
  · exact hd
  exact hq

theorem interiorLower (hm : 2 ≤ m) (hb : 2 ≤ b) (hs : 2 ≤ s) (ht : s ≠ 2) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 (s+1) (b+2) (b+s+1) := by constructor <;> omega
  apply lower fit (PolyOn.const id 1) (.const id 1) (.const id 0)
    (.coord id 0) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hd,hp,hq⟩ := interior hm hb hs hD v
  rw [hD.one,one_mul,eq_comm] at hd
  have hu : (2-s:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm ht)
  rw [(mul_eq_zero.mp hd).resolve_left hu,mul_zero] at hp hq
  fin_cases i
  · exact hp
  exact hq

theorem interiorTwoLower (hm : 2 ≤ m) (hb : 2 ≤ b) (hs : s = 2) :
    ModalityAtLeast (row m b s) 2 := by
  have fit : Fits m b s 2 (s+1) (b+2) (b+s+1) := by constructor <;> omega
  apply lower fit (PolyOn.const id 1) (.coord id 0) (.const id 0)
    (.const id 1) (.const id 0) (.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hd,hp,hq⟩ := interior hm hb hs.ge hD v
  simp [hs] at hd
  rw [hD.one,one_mul,eq_comm] at hp
  rw [show (4-b-s:ℂ) = 2-b by rw [hs];push_cast;ring,mul_assoc,hp,mul_zero] at hq
  fin_cases i
  · exact hd
  exact hq

theorem complement (hm : 2 ≤ m) (he : 0 < b+s ∨ 5 ≤ m)
    (ho : cRange m b s ≠ true) : ModalityAtLeast (row m b s) 2 := by
  simp [cRange] at ho
  by_cases hi : 2 ≤ b ∧ 2 ≤ s
  · by_cases h2 : s = 2
    · exact interiorTwoLower hm hi.1 h2
    exact interiorLower hm hi.1 hi.2 h2
  by_cases hi' : b ≤ 1 ∧ s ≤ 1
  · exact small hm hi'.1 hi'.2 (by omega)
  by_cases hs : 3 ≤ s
  · by_cases hu : 4 ≤ m+b
    · exact longTailLower (by omega) hs (by omega) hu
    exact threeLower (by omega) (by omega) (by omega)
  by_cases hc : 3 ≤ m ∧ 3 ≤ b
  · exact longTwoLower hc.1 hc.2 (by omega)
  by_cases hb : 4 ≤ b
  · exact secondLower (by omega) hb (by omega)
  by_cases hw : b+s = 2
  · exact endTwoLower (by omega) hw (by omega) (by omega)
  exact proportionalLower hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end HilbertModality.Tower.CubicDrop

namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {k d : ℕ}

theorem tail_after_three (ha : Admissible H) (hk : 3 ≤ k) (hm : coeff H k = 3) :
    ∃ t b s, H = H.take k ++ block 3 (t+1) ++ block 2 b ++ block 1 s := by
  obtain ⟨d,hd,he,hp,hi⟩ := terminal_segment ha (by omega) hm hk (by decide)
  have ht := take_segment (by omega) he (by omega) hp
  rw [show d+1-k = d-k+1 by omega] at ht
  refine ⟨d-k,?_⟩
  rw [← ht]
  rcases he.eq_or_lt with h|h
  · exact ⟨0,0,by rw [h,take_end (by omega)];simp [block]⟩
  have hu := pos ha.wellFormed (by omega : 0 < d+1) h
  by_cases hq : coeff H (d+1) = 2
  · obtain ⟨t,s,hf⟩ := tail_after_two ha (by omega) hq
    exact ⟨_,_,hf⟩
  refine ⟨0,(H.drop (d+1)).length,?_⟩
  rw [show block 2 0 = [] by rfl,List.append_nil]
  exact one_tail ha (by omega) (by omega)

theorem Defect.binary_three (h : Defect H 3) (hn : embDim H = 2)
    (hp : coeff H 3 = 3) (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  obtain ⟨t,b,s,he⟩ := tail_after_three h.adm (by decide) hp
  have h2 := h.full 2 (by decide) (by decide)
  rw [hn] at h2
  rw [take_three h.adm (by have := h.len;omega),hn,h2] at he
  change H = [1,2,3] ++ block 3 (t+1) ++ block 2 b ++ block 1 s at he
  have hh : H = [1,2] ++ block 3 (t+2) ++ block 2 b ++ block 1 s := by
    rw [he]
    simp only [block,List.replicate_succ  (n := t+1),List.cons_append,List.nil_append]
  rw [hh]
  apply Tower.CubicDrop.complement (by omega)
  · by_contra! hlt
    have hf : f8 H = true := by
      rw [he,show b = 0 by omega,show s = 0 by omega]
      simp [f8,block]
      omega
    apply h.outside
    simp only [FiniteTemplate,finiteTests,List.any_cons,hf,Bool.true_or,Bool.or_true]
  intro hc
  apply ho
  apply one_rows_split.mpr
  right;right;left
  rw [hh]
  simpa [rowC,block,List.count_replicate] using hc

theorem Defect.binary_done (h : Defect H d) (hn : embDim H = 2) (hd : 3 ≤ d)
    (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  by_cases hu : 5 ≤ d
  · exact h.binary_next hn hu ho
  by_cases h4 : d = 4
  · subst d
    exact h.binary_four hn ho
  have ht : d = 3 := by omega
  subst d
  have he := h.len
  have hp := pos h.adm.wellFormed (by decide : 0 < 3) he.le
  have hh := h.small
  have h2 := h.full 2 (by decide) (by decide)
  rw [hn,binary_monomials] at hh h2
  interval_cases hs : coeff H 3
  · exact (h.outside (f5_tail h.adm he.le hn h2 hs)).elim
  · exact h.binary_two hn hs ho
  exact h.binary_three hn hs ho
end HilbertModality.Rows
