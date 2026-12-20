import HilbertModality.FanParameters

/-! Recovering two parameters from the first two transverse moments. -/
noncomputable section
namespace HilbertModality.Rows.Vertical
open Module Fibers TopLayer Lex
variable {H : HF} {k n : ℕ} {A : Subst n} {a c : ℂ} {s t : Vec 2}

def pt (x y : ℂ) := axis 2 + x • axis 0 + y • axis 1

def form (k : ℕ) (s : Vec 2) (i : ℕ) : Row :=
  if i = 0 then
    point (pt 1 1) (k+2) + point (pt (-1) (-1)) (k+2)
  else (1-s 0-s 1) • point (pt 1 0) (k+2) + s 0 • point (pt 1 1) (k+2) +
    s 1 • point (pt 1 (-1)) (k+2)

theorem box_form (k s i) : InBox 3 (k+2) (form k s i) := by
  have p (x y) : InBox 3 (k+2) (point (pt x y) (k+2)) :=
    InBox.point (((axis_active (by decide : 2 < 3)).add ((axis_active (by decide)).smul x)).add
      ((axis_active (by decide)).smul y))
  rw [form]
  split
  · exact (p _ _).add (p _ _)
  exact (((p _ _).smul _).add ((p _ _).smul _)).add ((p _ _).smul _)

theorem poly (k i w) : PolyOn id fun s ↦ form k s i w := by
  by_cases hi : i = 0
  · simp only [form,if_pos hi];exact PolyOn.const _ _
  simp only [form,if_neg hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((((PolyOn.const _ _).sub (PolyOn.coord _ _)).sub (PolyOn.coord _ _)).mul
    (PolyOn.const _ _)).add ((PolyOn.coord _ _).mul (PolyOn.const _ _)) |>.add
    ((PolyOn.coord _ _).mul (PolyOn.const _ _))

def word (k j l : ℕ) := j ::ₘ l ::ₘ pure 2 k

theorem atWord (k j l x y) : point (pt x y) (k+2) (word k j l) = pt x y j * pt x y l := by
  rw [point_at _ (show (word k j l).card = k+2 by simp [word]),word,ev_cons,ev_cons,ev_pure]
  have ht : pt x y 2 = 1 := by simp [pt,axis]
  rw [ht,one_pow,mul_one]

def Both (H : HF) (k : ℕ) (A : Subst n) (s t : Vec 2) (a c : ℂ) : Prop :=
  (∀ j l, j ≠ 1 → c ^ height H 0 * form k s 0 (word k j l) =
    pull A (word k j l) (form k t 0)) ∧
  (∀ j l, j ≠ 0 → a ^ height H 1 * form k s 1 (word k j l) =
    pull A (word k j l) (form k t 1))

section
variable (h : Both H k A s t a c)
variable (h0 : act A (axis 0) = a • axis 0) (h1 : act A (axis 1) = c • axis 1)

include h0 h1
theorem atPull (k j l x y) :
    pull A (word k j l) (point (pt x y) (k+2)) =
      (act A (axis 2) j + x * (a * axis 0 j) + y * (c * axis 1 j)) *
      (act A (axis 2) l + x * (a * axis 0 l) + y * (c * axis 1 l)) *
      (act A (axis 2) 2)^k := by
  rw [pull_point _ _ (by simp [word]),word,ev_cons,ev_cons,ev_pure,pt,act_add,act_add,
    act_smul,act_smul,h0,h1]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show axis 0 2 = 0 from if_neg (by decide),
    show axis 1 2 = 0 from if_neg (by decide),mul_zero,add_zero,mul_assoc]

include h
theorem first_values (j) :
    c ^ height H 0 * axis 2 j =
      act A (axis 2) 2 * act A (axis 2) j * (act A (axis 2) 2)^k := by
  have hh := h.1 2 j (by decide)
  simp only [form,↓reduceIte,Pi.add_apply,atWord,pull_add,atPull h0 h1] at hh
  simp only [pt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show axis 0 2 = 0 from if_neg (by decide),show axis 1 2 = 0 from if_neg (by decide),
    show axis 2 2 = 1 from if_pos rfl] at hh
  linear_combination hh/2

theorem ternary_scales (hc : c ≠ 0) :
    ∃ e : ℂ, e ≠ 0 ∧ act A (axis 2) = e • axis 2 ∧ c ^ height H 0 = e*e*e^k := by
  let e := act A (axis 2) 2
  have he := first_values h h0 h1 2
  rw [show axis 2 2 = 1 from if_pos rfl,mul_one] at he
  have he' : e ≠ 0 := by
    intro hz
    unfold e at hz
    rw [hz,zero_mul,zero_mul] at he
    exact pow_ne_zero _ hc he
  refine ⟨e,he',?_,he⟩
  funext j
  have hh := first_values h h0 h1 j
  rw [he] at hh
  rw [Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (mul_ne_zero he' (pow_ne_zero k he'))
  unfold e
  linear_combination -hh

end

theorem recover (h : Both H k A s t a c) (hn : 3 ≤ n)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (h0 : act A (axis 0) = a • axis 0) (h1 : act A (axis 1) = c • axis 1) : s = t := by
  obtain ⟨e,he,h2,_⟩ := ternary_scales h h0 h1 hc
  let v : Point := fun i ↦ if i = 0 then a else if i = 1 then c else e
  have diag (i) (hi : i < 3) : act A (axis i) = v i • axis i := by
    interval_cases i
    · exact h0
    · exact h1
    exact h2
  have hw (j l i) (hj : j < 3) (hl : l < 3) :
      pull A (word k j l) (form k t i) = v j * v l * e^k * form k t i (word k j l) := by
    have hf : fits 3 (word k j l) := by
      simp [fits,word,hj,hl]
      exact (mem_box.mp (axis_box k (by decide : 2 < 3))).2
    rw [diagonal_pull hn diag hf (box_form _ _ _).bound,word,ev_cons,ev_cons,ev_pure,
      show v 2 = e from rfl,← mul_assoc]
  have hu := h.1 0 0 (by decide)
  have hv := h.1 0 1 (by decide)
  rw [hw _ _ _ (by decide) (by decide)] at hu hv
  simp only [form,↓reduceIte,Pi.add_apply,atWord] at hu hv
  norm_num [pt,v,axis] at hu hv
  have hac : a = c := by
    apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero k he))
    linear_combination hv - hu
  have u0 := h.2 2 2 (by decide)
  have u1 := h.2 2 0 (by decide)
  have u2 := h.2 2 1 (by decide)
  have u3 := h.2 1 1 (by decide)
  rw [hw _ _ _ (by decide) (by decide)] at u0 u1 u2 u3
  simp only [form,if_neg (by decide : 1 ≠ 0),Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    atWord] at u0 u1 u2 u3
  norm_num [pt,v,axis] at u0 u1 u2 u3
  have hae : a = e := by
    apply mul_left_cancel₀ (mul_ne_zero he (pow_ne_zero k he))
    linear_combination u0 - u1
  rw [← hac,hae] at u2 u3
  rw [hae] at u0
  have hh := mul_ne_zero (mul_ne_zero he he) (pow_ne_zero k he)
  funext i
  fin_cases i
  · apply mul_left_cancel₀ hh
    change e*e*e^k * s 0 = e*e*e^k * t 0
    linear_combination (u2+u3)/2 - s 0 * u0
  apply mul_left_cancel₀ hh
  change e*e*e^k * s 1 = e*e*e^k * t 1
  linear_combination (u3-u2)/2 - s 1 * u0
end HilbertModality.Rows.Vertical
