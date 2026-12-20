import HilbertModality.EndpointPowers
import HilbertModality.RepeatLower
import HilbertModality.GapPencil

/-! The binary graph construction with at least three surviving rays. -/
noncomputable section
namespace HilbertModality.Rows.Flat
open Module Fibers TopLayer Lex
variable {H : HF} {n d : ℕ} {b i j : ℕ} {s : Vec 2}

def p := LineVar.pt ![-1]

def weight (s : Vec 2) (i : ℕ) : ℂ := if i = 0 then 1 else if i = 1 then s 0 else s 1

def f (d : ℕ) (s : Vec 2) (i : ℕ) : Row := weight s i • point Repeat.q d

theorem poly (d i a) : PolyOn id fun s ↦ f d s i a := by
  have h : PolyOn id fun s ↦ weight s i := by
    by_cases h : i = 0
    · simp only [weight,h,↓reduceIte];exact PolyOn.const _ _
    by_cases hh : i = 1
    · simp only [weight,h,hh,↓reduceIte];exact PolyOn.coord _ _
    simp only [weight,if_neg h,if_neg hh];exact PolyOn.coord _ _
  exact h.mul (PolyOn.const _ _)

theorem frame (h : Defect H d) (hn : embDim H = 2)
    (hb : coeff H d = b) (he : b ≤ coeff H (d+1)) (ht : b ≤ d) (hu : b ≤ 4) :
    Fan H (lex H) (d-1) d b p := by
  have hh := h.prev
  have := h.depth
  rw [hn] at hh
  refine ⟨h.adm,h.depth,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)],by omega,
    he,lex_layered h.adm _,?_,?_⟩
  · intro i _
    exact in_box (lex_cover (by omega) hh) (point_support _ _) ((LineVar.active _ i).bound _)
  intro q hq
  have hg : ![-1] ∈ LineVar.good 1 4 :=
    Gap.Pencil.good (x := ![-1,0]) (by norm_num [Gap.Pencil.domain]) le_rfl
  exact LineVar.apart hg (by omega)

theorem rigid {n : ℕ} {A : Subst n} (hb : 3 ≤ b)
    (hh : ∀ i : Fin b, ∃ c : ℂ, c ≠ 0 ∧ act A (p i.val) = c • p i.val) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i < 2, act A (axis i) = c • axis i := by
  apply Gap.rigid
  intro i
  have h := hh (i.castLE hb)
  change ∃ c : ℂ, c ≠ 0 ∧ act A (p i.val) = c • p i.val at h
  fin_cases i <;> norm_num [Line.pt,Line.t,p,LineVar.pt,LineVar.posn] at h ⊢ <;> exact h

def w (d i : ℕ) := binaryWord (d-1) i

theorem common (hb : 3 ≤ b) (hu : b ≤ 4) (hd : b < d) (j) (hj : j < b) :
    ev (p j) (w d 1) = (1:ℂ) * ev (p j) (w d (b-1)) := by
  have h₁ : d-1-1 ≠ 0 := by omega
  have h₂ : d-1-(b-1) ≠ 0 := by omega
  have h₃ : b-1 ≠ 0 := by omega
  have hj4 : j ≤ 3 := by omega
  interval_cases j
  · norm_num [w,binary_ev,p,LineVar.pt,axis,h₁,h₂]
  · norm_num [w,binary_ev,p,LineVar.pt,LineVar.posn,axis,h₃]
  · norm_num [w,binary_ev,p,LineVar.pt,LineVar.posn,axis]
  rw [show b = 4 by omega]
  norm_num [w,binary_ev,p,LineVar.pt,LineVar.posn,axis]

theorem eqn {c : ℂ} {A : Subst 2} (ha : ∀ j, j < 2 → act A (axis j) = c • axis j)
    (hd : i ≤ d-1) (hx : 0 < d) (l) (hj : j < 2) :
    f d s l (j ::ₘ w d i) = weight s l * (Repeat.q j * 2^i) ∧
    pull A (j ::ₘ w d i) (f d s l) = c^d * (weight s l * (Repeat.q j * 2^i)) := by
  have h : (j ::ₘ w d i).card = d := by rw [Multiset.card_cons,w,binary_card hd];omega
  have ht : fits 2 (j ::ₘ w d i) := by simp [fits,hj,w];exact binary_fits _ _
  have hy : InBox 2 d (f d s l) := (InBox.point (Line.active 0 3)).smul _
  rw [scalar_pull le_rfl ha ht hy.bound,h,f,Pi.smul_apply,smul_eq_mul,point_at _ h,
    ev_cons,w,binary_ev,show Repeat.q 0 = 1 by norm_num [Repeat.q,Line.pt,Line.t,axis],
    show Repeat.q 1 = 2 by norm_num [Repeat.q,Line.pt,Line.t,axis],one_pow,one_mul]
  exact ⟨rfl,rfl⟩

theorem three (h : Defect H d) (hn : embDim H = 2)
    (hb : coeff H d = b) (he : b ≤ coeff H (d+1)) (ht : b < d)
    (hl : 3 ≤ b) (hu : b ≤ 4) : ModalityAtLeast H 2 := by
  have hf := frame h hn hb he ht.le hu
  have hm := h.prev
  rw [hn] at hm
  have ed (x) : Edit (lex H) d b (f d x) :=
    InBox.edit h.depth (lex_cover (by omega) hm)
      (fun _ _ ↦ (InBox.point (Line.active 0 3)).smul _)
  apply hf.power_bound ed (poly d) (by rw [lex_first,hn]) (fun i _ ↦ LineVar.active _ i)
    (Nat.sub_pos_of_lt (hf.level (by omega : 0 < b)))
  intro s t B C u A hA hh
  obtain ⟨c,hc,ha⟩ := rigid hl hh
  have hw : (2:ℂ)^1 - 2^(b-1) ≠ 0 := by interval_cases b <;> norm_num
  have hi (i : ℕ) (hi : i < 3) :
      c ^ height H i * weight s i = c ^ d * weight t i := by
    have hpi : act A (p i) = c • p i := by
      interval_cases i <;> norm_num [p,LineVar.pt,LineVar.posn,act_add,
        ha 0 (by decide),ha 1 (by decide),smul_add]
    obtain ⟨v,hv⟩ := hf.compare (w := w d 1) (v := w d (b-1)) (hi.trans_le hl) hA hpi (ed t) (ed s)
      (binary_card (by omega : 1 ≤ d-1)) (binary_card (by omega : b-1 ≤ d-1))
      (common hl hu ht)
    have eq (j) (hj : j < 2) :
        (c ^ height H i * weight s i - c ^ d * weight t i) *
          ((2:ℂ)^1 - 2^(b-1)) * Repeat.q j = p i j * v := by
      have h' := hv j (by omega)
      rw [(eqn ha (by omega : 1 ≤ d-1) (by omega) i hj).1,
        (eqn ha (by omega : b-1 ≤ d-1) (by omega) i hj).1,
        (eqn ha (by omega : 1 ≤ d-1) (by omega) i hj).2,
        (eqn ha (by omega : b-1 ≤ d-1) (by omega) i hj).2] at h'
      linear_combination h'
    have h0 := eq 0 (by decide)
    have h1 := eq 1 (by decide)
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ hw
    rw [zero_mul]
    rw [show Repeat.q 0 = 1 by norm_num [Repeat.q,Line.pt,Line.t,axis],mul_one] at h0
    rw [show Repeat.q 1 = 2 by norm_num [Repeat.q,Line.pt,Line.t,axis]] at h1
    interval_cases i <;>
      simp only [p,LineVar.pt,LineVar.posn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,
        ↓reduceIte,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,
        show (1:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 1 by decide] at h0 h1
    · exact h0
    · linear_combination h1/2
    linear_combination h1-h0
  have hz := hi 0 (by decide)
  simp [weight] at hz
  intro i
  fin_cases i
  · exact scale_pow hc (hf.level (by omega : 0 < b)) hz (hi 1 (by decide))
  exact scale_pow hc (hf.level (by omega : 0 < b)) hz (hi 2 (by decide))
end HilbertModality.Rows.Flat
