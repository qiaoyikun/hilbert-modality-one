import HilbertModality.FanScale
import HilbertModality.MixedResult
import HilbertModality.GapResult

/-! The ternary case with three binary quadrics and three cubic outputs. -/
noncomputable section
namespace HilbertModality.Rows.Triple
open Lex TopLayer
variable {H : HF} {i s t : ℕ}

structure Shape (H : HF) : Prop where
  adm : Admissible H
  first : embDim H = 3
  second : coeff H 2 = 3
  third : coeff H 3 = 3

def base (H : HF) : System := place (lex H) 2 (plain (box 2 2))

def weight (H : HF) (s i : ℕ) : ℂ :=
  if i = 0 ∨ (i = 1 ∧ height H 0 ≠ height H 1) then 1 else s

def correction (H : HF) (s i : ℕ) := weight H s i • Mixed.pair 0

def data (H : HF) (s : ℕ) := rays H (base H) 2 (Line.pt 0) (correction H s)

theorem van (H : HF) (j) (x) (hx : x ∈ base H 2) : x (j ::ₘ {2}) = 0 := by
  rw [base,place,if_pos rfl] at hx
  exact (box_mem hx).2 _ fun h ↦ lt_irrefl 2 (h 2 (by simp))

section
variable (h : Shape H)
include h
theorem low : base H 1 = plain (box 3 1) := by
  rw [base,place,if_neg (by decide),lex_first,h.first]

theorem fan : Fan H (base H) 2 2 3 (Line.pt 0) := by
  refine ⟨h.adm,le_rfl,le_rfl,by decide,h.third,le_rfl,h.third.ge,?_,?_,
    fun q _ ↦ Line.distinct 0 q⟩
  · apply lex_insert (n := 3) h.adm le_rfl h.first.ge
    · have he : coeff H 2 = (box 2 2).card := by
        rw [h.second,← Fintype.card_coe,box_count,binary_monomials]
      rw [he]
      exact plain_size (fun _ ha ↦ (mem_box.mp ha).1)
    intro x hx
    exact ⟨(box_mem hx).1,fun a ha ↦ (box_mem hx).2 a
      (fun he ↦ ha fun i hi ↦ (he _ hi).trans (by decide))⟩
  intro i _
  exact in_box (n := 2) (by simp [base,place]) (point_support _ _) ((Line.active _ _).bound _)

theorem edit (s) : Edit (base H) 2 3 (correction H s) := by
  have hy : Supported 2 (Mixed.pair 0) ∧ Bounded 3 (Mixed.pair 0) := Mixed.bounded 0 0
  refine ⟨fun _ _ ↦ hy.1.smul _,?_⟩
  intro i _ j
  rw [correction,map_smul]
  exact Submodule.smul_mem _ _ (in_box (k := 1) (low h).ge
    (hy.1.shifted _) (hy.2.shifted _))

end

section
variable {B : Model H (data H s)} {C : Model H (data H t)}
variable {u : Arrow B C} {A : Subst 3} {c : ℂ}
variable (h : Shape H)

theorem pullZ (ha : ∀ j, j < 2 → act A (axis j) = c • axis j) (j : ℕ) :
    pull A (j ::ₘ {2}) (correction H t i) =
      c * A 2 2 * correction H t i (j ::ₘ {2}) := by
  have hx (i : Fin 3) (hi : i.val < 2) (j) :
      A j i = if j = i.val then c else 0 := by
    rw [← act_axis A i,ha _ hi,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_one,mul_zero]
  rw [show j ::ₘ {2} = ({j,2} : W) from rfl,correction,pull_coeff,Mixed.pullPair A j 2 0]
  norm_num [Mixed.pair,delta,Stem.two_eq,hx 0 (by decide),hx 1 (by decide)]
  split_ifs <;> ring

include h
theorem ratio (hu : u.Has A) (ha : ∀ j, j < 2 → act A (axis j) = c • axis j)
    (hi : i < 3) :
    c ^ height H i * weight H s i = c * A 2 2 * weight H t i := by
  have hz (j) (_ : j < 3) : ev (Line.pt 0 j) {2} = (0 : ℂ) * ev (Line.pt 0 j) {2} := by
    rw [zero_mul]
    change Line.pt 0 j 2 * 1 = 0
    rw [(Line.active 0 j) 2 le_rfl,zero_mul]
  obtain ⟨z,he⟩ := (fan h).compare hi hu (line_scalar ha i) (edit h t) (edit h s)
    (by simp) (by simp) hz
  have hh (j) := he j (fun _ x hx ↦ by rw [van H j x hx,zero_mul])
  have h0 := hh 0
  have h1 := hh 1
  rw [pullZ ha] at h0 h1
  simp only [zero_mul,sub_zero,correction,Pi.smul_apply,smul_eq_mul] at h0 h1
  norm_num [Mixed.pair,delta,Stem.two_eq,Mixed.coeffs,Line.t] at h0 h1
  interval_cases i <;> norm_num [Line.pt,Line.t,axis] at h0 h1
  · exact h0
  · linear_combination h1 / 2
  linear_combination h1 - h0

end

variable {B : Model H (data H s)} {C : Model H (data H t)}
variable {u : Arrow B C} {A : Subst 3} {c : ℂ}
variable (h : Shape H)

include h
theorem same (hu : u.Has A) (hc : c ≠ 0)
    (ha : ∀ j, j < 2 → act A (axis j) = c • axis j) : s = t := by
  have h0 := ratio h hu ha (by decide : 0 < 3)
  have h1 := ratio h hu ha (by decide : 1 < 3)
  have h2 := ratio h hu ha (by decide : 2 < 3)
  norm_num [weight] at h0 h2
  rw [← h0] at h1 h2
  by_cases he : height H 0 = height H 1
  · simpa [weight,he,hc] using h1
  simp [weight,he] at h1
  have hh := (fan h).index (by decide : 1 < 3)
  have hh' := le_height (show 0 < coeff H (height H 1) by omega)
  exact scale_nat hc (by omega : height H 1 < height H 0) h1.symm h2

theorem lower : ModalityAtLeast H 1 := by
  let p := fun (_ : ℕ) (i : Fin 3) ↦ Line.pt 0 i.val
  have hl := low h
  have hr := fan h
  refine labeled (data H) (fun s ↦ hr.valid (edit h s)) (fun _ ↦ hr.first hl _)
    (fun s B ↦ hr.letters (edit h s) hl B) p
    (fun _ _ ↦ (Line.active _ _).mono (by decide)) p ?_ ?_
  · intro s t B C u A hu i
    exact hr.mark (edit h t) (edit h s) hl hu i.isLt ((Line.active _ _).mono (by decide))
  intro s t B C u A hu hm
  obtain ⟨c,hc,ha⟩ := Gap.rigid hm
  exact same h hu hc ha
end HilbertModality.Rows.Triple
