import HilbertModality.FrameResult
import HilbertModality.DefectReduced
import HilbertModality.GapResult

/-! Binary plateaux starting in deficient degree at least four. -/
noncomputable section
namespace HilbertModality.Rows.Repeat
open TopLayer Lex
variable {H : HF} {d b i j : ℕ} {p : ℕ → Point}

def weight (s i : ℕ) : ℂ := if i = 0 then 1 else s

def q := Line.pt 0 3

def corr (d s i : ℕ) : Row := weight s i • point q d

def data (H : HF) (p : ℕ → Point) (d s : ℕ) := rays H (lex H) (d-1) p (corr d s)

theorem bound (d s i) : Bounded 2 (corr d s i) := by
  intro a ha
  rw [corr,Pi.smul_apply,(show Active 2 q from Line.active _ _).bound d a ha,smul_zero]

theorem fan (h : Defect H d) (hn : embDim H = 2) (hd : 4 ≤ d)
    (hb : coeff H d = b) (he : coeff H (d+1) = b) (hs : b ≤ 3)
    (hp : ∀ j, j < b → Active 2 (p j))
    (hl : ∀ l, l ≤ b → Distinct (fun i : Fin l ↦ p i.val)) :
    Fan H (lex H) (d-1) d b p := by
  have hh := h.prev
  rw [hn] at hh
  refine ⟨h.adm,h.depth,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)],by omega,
    he.ge,lex_layered h.adm _,?_,hl⟩
  intro i hi
  exact in_box (lex_cover (by omega) hh) (point_support _ _) ((hp _ hi).bound _)

theorem edit (h : Defect H d) (hn : embDim H = 2) (b s) : Edit (lex H) d b (corr d s) := by
  have hh := h.prev;have := h.depth
  rw [hn] at hh
  refine ⟨fun _ _ ↦ (point_support _ _).smul _,?_⟩
  intro i _ j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  exact in_box (lex_cover (by omega) hh)
    (((point_support q (k+1)).smul (weight s i)).shifted _) ((bound (k+1) s i).shifted _)

theorem mark (h : Defect H d) (hn : embDim H = 2) (hr : Fan H (lex H) (d-1) d b p)
    (hp : ∀ j, j < b → Active 2 (p j))
    (he : ∀ s t, ∀ B : Model H (data H p d s), ∀ C : Model H (data H p d t),
      ∀ u : Arrow B C, ∀ A : Subst 2, u.Has A →
      (∀ i : Fin b, ∃ c : ℂ, c ≠ 0 ∧ act A (p i.val) = c • p i.val) → s = t) :
    ModalityAtLeast H 1 := by
  let Q := fun (_ : ℕ) (i : Fin b) ↦ p i.val
  have hl : lex H 1 = plain (box 2 1) := by rw [lex_first,hn]
  refine labeled (data H p d) (fun s ↦ hr.valid (edit h hn b s)) (fun _ ↦ hr.first hl _)
    (fun s B ↦ hr.letters (edit h hn b s) hl B) Q (fun _ i ↦ hp _ i.isLt) Q ?_ he
  intro s t B C u A hu i
  exact hr.mark (edit h hn b t) (edit h hn b s) hl hu i.isLt (hp _ i.isLt)

theorem pair (h : Defect H 4) (hn : embDim H = 2) (hb : coeff H 4 = 2)
    (he : coeff H 5 = 2) : ModalityAtLeast H 1 := by
  have hp (j) (hj : j < 2) := axis_active hj
  have hr := fan h hn le_rfl hb he (by decide) hp (fun l _ ↦ Frame.diffAxis l)
  apply mark h hn hr hp
  intro s t B C u A hu hm
  obtain ⟨a,ha,h0⟩ := hm 0
  obtain ⟨b,hb,h1⟩ := hm 1
  let v : Point := fun i ↦ if i = 0 then a else b
  have hv (i) (hi : i < 2) : act A (axis i) = v i • axis i := by
    interval_cases i
    · exact h0
    exact h1
  have eqn (i) (hi : i < 2) (j l : ℕ) (hj : j < 2) (hl : l < 2) (hd : j ≠ i) :
      v i ^ height H i * (weight s i * (q j * q l * 2)) =
        v j * v l * v 0 * v 1 * (weight t i * (q j * q l * 2)) := by
    have hm := Frame.pair (by decide : 0 < 2) (by decide : 1 < 2) (by decide)
      (show fits 2 0 by simp [fits])
    have hw (k) (_ : k < 2) : ev (axis k) (l ::ₘ {0,1}) = 0 := by
      rw [ev_cons,show ev (axis k) {0,1} = 0 from hm.2 k,mul_zero]
    have hx := hr.single (edit h hn 2 t) (edit h hn 2 s) hi hu (hv _ hi)
      (by simp) hw j (by simp [axis,hd]) (by decide)
    have hf : fits 2 (j ::ₘ l ::ₘ {0,1}) := by simp [fits,hj,hl]
    rw [diagonal_pull le_rfl hv hf (bound _ _ _)] at hx
    have hq0 : q 0 = 1 := by norm_num [q,Line.pt,Line.t,axis]
    have hq1 : q 1 = 2 := by norm_num [q,Line.pt,Line.t,axis]
    simp [corr,point,atDeg,ev,hq0,hq1] at hx
    simpa only [mul_assoc] using hx
  have e0 := eqn 0 (by decide) 1 1 (by decide) (by decide) (by decide)
  have e1 := eqn 0 (by decide) 1 0 (by decide) (by decide) (by decide)
  have e2 := eqn 1 (by decide) 0 0 (by decide) (by decide) (by decide)
  norm_num [v,weight,q,Line.pt,Line.t,axis] at e0 e1 e2
  have hab : a = b := by
    apply mul_left_cancel₀ (show b*a*b ≠ 0 from mul_ne_zero (mul_ne_zero hb ha) hb)
    linear_combination e0 - e1
  subst b
  have hh : a ^ height H 0 = a ^ 4 := by linear_combination e0
  apply scale_nat (e := height H 1) (r := 4) ha (hr.level (by decide : 0 < 2)) hh
  linear_combination e2 / 2

def w (d i : ℕ) : W := i ::ₘ 0 ::ₘ 1 ::ₘ pure 0 (d-4)

theorem len (hd : 4 ≤ d) (i) : (w d i).card = d-1 := by simp [w];omega

theorem fitsW (d) (hi : i < 2) (hj : j < 2) : fits 2 (j ::ₘ w d i) := by
  have hp := (mem_box.mp (axis_box (d-4) (by decide : 0 < 2))).2
  simp [fits,w,hi,hj]
  exact hp

theorem common (d) (l) (hl : l < 3) :
    ev (Line.pt 0 l) (w d 0) = (1:ℂ) * ev (Line.pt 0 l) (w d 1) := by
  interval_cases l <;> norm_num [Line.pt,Line.t,w,ev_cons,axis]

theorem read (hd : 4 ≤ d) (s i j l) :
    corr d s i (j ::ₘ w d l) = weight s i * (q j * q l * 2) := by
  have h0 : q 0 = 1 := by norm_num [q,Line.pt,Line.t,axis]
  have h1 : q 1 = 2 := by norm_num [q,Line.pt,Line.t,axis]
  have hc : (j ::ₘ w d l).card = d := by rw [Multiset.card_cons,len hd];omega
  rw [corr,Pi.smul_apply,point_at _ hc]
  simp [w,ev_cons,h0,h1,mul_assoc]

theorem triple (h : Defect H d) (hn : embDim H = 2) (hd : 4 ≤ d) (hb : coeff H d = 3)
    (he : coeff H (d+1) = 3) : ModalityAtLeast H 1 := by
  have hp (j) (_ : j < 3) := Line.active 0 j
  have hr := fan h hn hd hb he le_rfl hp (fun l _ ↦ Line.distinct 0 l)
  apply mark h hn hr hp
  intro s t B C u A hu hm
  obtain ⟨c,hc,ha⟩ := Gap.rigid hm
  have hh (i j) (hi : i < 3) (hj : j < 2) (hz : Line.pt 0 i j = 0) :
      c ^ height H i * weight s i = c ^ d * weight t i := by
    obtain ⟨v,hv⟩ := hr.compare hi hu (line_scalar ha i) (edit h hn 3 t) (edit h hn 3 s)
      (len hd 0) (len hd 1) (common d)
    specialize hv j (by omega)
    have hq (l) (hl : l < 2) :
        pull A (j ::ₘ w d l) (corr d t i) = c ^ d * (weight t i * (q j * q l * 2)) := by
      rw [scalar_pull le_rfl ha (fitsW d hl hj) (bound _ _ _),Multiset.card_cons,len hd,
        Nat.sub_add_cancel (by omega),read hd]
    rw [hq 0 (by decide),hq 1 (by decide),hz,zero_mul,add_zero,one_mul,one_mul,
      read hd,read hd] at hv
    have h2 : q 1 = 2 := by norm_num [q,Line.pt,Line.t,axis]
    have h1 : q 0 = 1 := by norm_num [q,Line.pt,Line.t,axis]
    rw [h1,h2] at hv
    have hj' : q j ≠ 0 := by interval_cases j <;> norm_num [h1,h2]
    apply mul_right_cancel₀ hj'
    linear_combination -hv / 2
  have h0 := hh 0 0 (by decide) (by decide) (by norm_num [Line.pt,axis])
  have h1 := hh 1 1 (by decide) (by decide) (by norm_num [Line.pt,Line.t,axis])
  simp [weight] at h0 h1
  exact scale_nat hc (hr.level (by decide : 0 < 3)) h0 h1
end HilbertModality.Rows.Repeat
