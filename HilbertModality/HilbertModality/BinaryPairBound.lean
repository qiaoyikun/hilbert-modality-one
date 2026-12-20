import HilbertModality.BinarySeveral
import HilbertModality.HigherShort

/-! Two surviving rays, and all later first defects in two variables. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {d : ℕ}

namespace Flat
open Lex
variable {b j : ℕ}

def g (d : ℕ) (s : Vec 2) (i : ℕ) : Row :=
  if i = 0 then point (Line.pt 0 2) d
  else s 0 • point (Line.pt 0 2) d + s 1 • point Repeat.q d

theorem box_g (d s i) : InBox 2 d (g d s i) := by
  rw [g]
  split
  · exact InBox.point (Line.active _ _)
  exact ((InBox.point (Line.active _ _)).smul _).add ((InBox.point (Line.active 0 3)).smul _)

theorem poly_g (d i a) : PolyOn id fun s ↦ g d s i a := by
  by_cases h : i = 0
  · simp only [g,if_pos h];exact PolyOn.const _ _
  simp only [g,if_neg h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((PolyOn.coord _ _).mul (.const _ _)).add ((PolyOn.coord _ _).mul (.const _ _))

def testWord (k l : ℕ) := l ::ₘ 0 ::ₘ 1 ::ₘ pure 0 k

def val (s : Vec 2) (i j l : ℕ) :=
  if i = 0 then (1:ℂ) else s 0 + s 1 * (Repeat.q j * Repeat.q l * 2)

theorem atG (s k i) (hj : j < 2) {l : ℕ} (hl : l < 2) :
    g (k+4) s i (j ::ₘ testWord k l) = val s i j l := by
  have hc : (j ::ₘ testWord k l).card = k+4 := by simp [testWord]
  have he (p : Point) : point p (k+4) (j ::ₘ testWord k l) =
      p j * (p l * (p 0 * (p 1 * p 0 ^ k))) := by
    rw [point_at _ hc,testWord,ev_cons,ev_cons,ev_cons,ev_cons,ev_pure]
  simp only [g,val]
  split <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he] <;>
    interval_cases j <;> interval_cases l <;>
    norm_num [Line.pt,Line.t,Repeat.q,axis]

theorem two (h : Defect H d) (hn : embDim H = 2)
    (hb : coeff H d = 2) (he : coeff H (d+1) = 2) (hd : 4 ≤ d) : ModalityAtLeast H 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hf := Repeat.fan h hn hd hb he (by decide) (fun _ hi ↦ axis_active hi)
    (fun q _ ↦ Frame.diffAxis q)
  have hm := h.prev
  rw [hn] at hm
  have ed (x) : Edit (lex H) (k+4) 2 (g (k+4) x) :=
    InBox.edit h.depth (lex_cover (by omega) hm) (fun _ _ ↦ box_g _ _ _)
  apply hf.power_bound ed (poly_g _) (by rw [lex_first,hn]) (fun _ hi ↦ axis_active hi)
    (Nat.sub_pos_of_lt (hf.level (by decide : 0 < 2)))
  intro s t B C u A hA hh
  obtain ⟨a,ha,h0⟩ := hh 0
  obtain ⟨b,hb,h1⟩ := hh 1
  let v : Point := fun i ↦ if i = 0 then a else b
  have hv (i) (hi : i < 2) : act A (axis i) = v i • axis i := by
    interval_cases i
    · exact h0
    exact h1
  have eqn (i j l : ℕ) (hi : i < 2) (hj : j < 2) (hl : l < 2) (hij : j ≠ i) :
      v i ^ height H i * val s i j l =
        v j * v l * v 0 * v 1 * v 0 ^ k * val t i j l := by
    have hf' : fits 2 (j ::ₘ testWord k l) := by
      simp [fits,testWord,hj,hl]
      exact (mem_box.mp (axis_box k (by decide : 0 < 2))).2
    have hz (r) (hr : r < 2) : ev (axis r) (testWord k l) = 0 := by
      interval_cases r <;> simp [testWord,ev_cons,axis]
    have hs := hf.single (ed t) (ed s) hi hA (hv i hi) (by simp [testWord]) hz j
      (if_neg hij) (by omega)
    rw [diagonal_pull le_rfl hv hf' (box_g _ _ _).bound,atG _ _ _ hj hl,atG _ _ _ hj hl] at hs
    simpa only [testWord,ev_cons,ev_pure,mul_assoc] using hs
  have e₀ := eqn 0 1 0 (by decide) (by decide) (by decide) (by decide)
  have e₁ := eqn 0 1 1 (by decide) (by decide) (by decide) (by decide)
  have e₂ := eqn 1 0 0 (by decide) (by decide) (by decide) (by decide)
  have e₃ := eqn 1 0 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [v,val,Repeat.q,Line.pt,Line.t,axis] at e₀ e₁ e₂ e₃
  have hab : a = b := by
    apply mul_left_cancel₀ (show b*a*b*a^k ≠ 0 from mul_ne_zero
      (mul_ne_zero (mul_ne_zero hb ha) hb) (pow_ne_zero _ ha))
    linear_combination e₁ - e₀
  subst b
  have hh : a ^ height H 0 = a ^ (k+4) := by rw [e₀];ring
  have heq (i) : a ^ height H 1 * s i = a ^ (k+4) * t i := by
    fin_cases i
    · change a ^ height H 1 * s 0 = a ^ (k+4) * t 0
      linear_combination 2*e₂-e₃
    change a ^ height H 1 * s 1 = a ^ (k+4) * t 1
    linear_combination (e₃-e₂)/2
  exact fun i ↦ scale_pow ha (hf.level (by decide : 0 < 2)) hh (heq i)
end Flat

theorem Defect.binary_next (h : Defect H d) (hn : embDim H = 2)
    (hd : 5 ≤ d) (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  have ht := h.small
  have hm := h.prev
  rw [hn,binary_monomials] at ht
  rw [hn] at hm
  have he := h.len
  have hp := pos h.adm.wellFormed (show 0 < d by omega) he.le
  have hu := down h.adm (show 0 < d by omega) (by omega)
  by_cases h5 : 5 ≤ coeff H d
  · exact h.high_tail (.inr ⟨rfl,by omega⟩) hd h5
  by_cases hx : coeff H (d+1) < coeff H d
  · by_cases hq : coeff H (d+1) ≤ 2
    · exact drop_two h.adm (by omega) he.le le_rfl hn.ge (.inr hd) hm hq (by omega)
        hx (by rw [binary_monomials];omega) (by omega)
    apply cut_rank h.adm (by omega) he le_rfl hn.ge hm (by omega) (by omega) hx.le
      (by rw [binary_monomials];omega)
    rw [binary_monomials,show coeff H d = 4 by omega,show coeff H (d+1) = 3 by omega]
    omega
  by_cases hh : 3 ≤ coeff H d
  · exact Flat.three h hn rfl (by omega) (by omega) hh (by omega)
  by_cases h₂ : coeff H d = 2
  · exact Flat.two h hn h₂ (by omega) (by omega)
  by_cases h6 : 6 ≤ d
  · exact plateau_two h.adm (by omega) he le_rfl hn.ge hm (by omega) (by omega) (.inr h6)
      (by omega)
  exfalso
  have : d = 5 := by omega
  subst d
  have h₅ := one_tail h.adm (by decide : 0 < 5) (by omega)
  rw [take_next (by omega : 4 ≤ lastDegree H) (by omega),take_four h.adm (by omega),
    h.full 2 (by decide) (by decide),h.full 3 (by decide) (by decide),
    h.full 4 (by decide) (by decide),hn] at h₅
  apply ho
  apply one_rows_split.mpr
  refine .inr (.inr (.inr (.inl ?_)))
  simp only [rowD,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact .inl (.inr ⟨by rw [List.length_drop];unfold lastDegree at he;omega,h₅⟩)
end HilbertModality.Rows
