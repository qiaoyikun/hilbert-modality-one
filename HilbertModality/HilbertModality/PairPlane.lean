import HilbertModality.PairBase

noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {H : HF} {k q : ℕ} {a : W}
variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Subst 3}

theorem relation {p} (hp : p ∈ hull rows 2) : p {0,1} = p {0,2} := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    have hx : ({0,2} : W) ∈ box 3 2 := mem_box.mpr ⟨by simp,by simp⟩
    have hh : norm {0,2} = {0,1} := by simp [norm,cut]
    rw [(base_normal (by decide : 1 < 2) hp).normed _ hx,hh]
  | zero => rfl
  | add _ _ _ _ hx hy => simp only [Pi.add_apply,hx,hy]
  | smul _ _ _ hx => simp only [Pi.smul_apply,hx]

structure Action (u : Arrow B C) (A : Subst 3) : Prop where
  has : u.Has A
  valid : Valid H R
  first : R 1 = plain (box 3 1)
  second : R 2 = rows 2
  target : S 2 = rows 2
  sourceLetters : B.letters 3
  targetLetters : C.letters 3

section
variable (h : Action u A)
include h

theorem send {p : Point} (hp : Active 3 p) (hq : p 0 = 0 ∨ p 1 = p 2) :
    act A p 0 * (act A p 1 - act A p 2) = 0 := by
  have hm : point p 2 ∈ reads S := by
    apply hull_read (k := 2) (by decide)
    rw [hull,h.target]
    exact (Normal.axis hp hq _).mem (by decide)
  obtain ⟨f,hf,he⟩ := u.transport h.has h.valid (by decide : 0 < 2) hm
    (fun a ha ↦ point_support _ _ _ ha.ne')
  rw [h.second] at hf
  have he' (i : ℕ) : f {0,i} = act A p 0 * act A p i := by
    rw [← he _ (by simp),pull_point A _ (by simp)]
    simp [ev]
  rw [mul_sub,← he' 1,← he' 2,relation hf,sub_self]

def diff (A : Subst 3) (j : Fin 3) := A 1 j - A 2 j

theorem diff_ne : ∃ j, diff A j ≠ 0 := by
  obtain ⟨F,hF⟩ := u.inv.matrix h.targetLetters h.sourceLetters
  have he := Arrow.reverse_act hF h.has h.first (axis_active (by decide : 1 < 3))
  by_contra! hz
  have hh (j) : A 1 j = A 2 j := sub_eq_zero.mp (hz j)
  have hx : act A (act (sub F) (axis 1)) 1 = act A (act (sub F) (axis 1)) 2 := by
    simp only [act,hh]
  rw [he] at hx
  simp [axis] at hx

omit h in
theorem one_side {a b x y : ℂ} (ha : a*x = 0) (hb : b*y = 0)
    (hh : (a+b)*(x+y) = 0) : (a = 0 ∧ b = 0) ∨ (x = 0 ∧ y = 0) := by
  rcases mul_eq_zero.mp ha with ha|ha <;> rcases mul_eq_zero.mp hb with hb|hb <;>
    simp [ha,hb] at hh ⊢ <;> tauto

theorem planes :
    ((A 0 1 = 0 ∧ A 0 2 = 0) ∨ (diff A 1 = 0 ∧ diff A 2 = 0)) ∧
    ((A 0 0 = 0 ∧ A 0 1 + A 0 2 = 0) ∨
     (diff A 0 = 0 ∧ diff A 1 + diff A 2 = 0)) := by
  have hl (j : Fin 3) : A 0 j * diff A j = 0 := by
    have hh : axis j.val 0 = 0 ∨ axis j.val 1 = axis j.val 2 := by
      fin_cases j <;> simp [axis]
    simpa only [diff,act_axis A j] using send h (axis_active j.isLt) hh
  have hx := axis_active (by decide : 0 < 3)
  have hy := axis_active (by decide : 1 < 3)
  have hz := axis_active (by decide : 2 < 3)
  have hm := send h (hy.add hz) (by simp [axis])
  have hn := send h (hx.add (hy.add hz)) (by simp [axis])
  have hc (j : Fin 3) : act A (axis j.val) = fun i ↦ A i j := funext (act_axis A j)
  simp only [act_add,Pi.add_apply] at hm hn
  have he₀ : act A (axis 0) = fun i ↦ A i 0 := hc 0
  have he₁ : act A (axis 1) = fun i ↦ A i 1 := hc 1
  have he₂ : act A (axis 2) = fun i ↦ A i 2 := hc 2
  rw [he₁,he₂] at hm
  rw [he₀,he₁,he₂] at hn
  have h₁ : (A 0 1 + A 0 2) * (diff A 1 + diff A 2) = 0 := by
    unfold diff;linear_combination hm
  have h₂ : (A 0 0 + (A 0 1 + A 0 2)) * (diff A 0 + (diff A 1 + diff A 2)) = 0 := by
    unfold diff;linear_combination hn
  exact ⟨one_side (hl 1) (hl 2) h₁,one_side (hl 0) h₁ h₂⟩

end

def Straight (A : Subst 3) : Prop :=
  A 0 1 = 0 ∧ A 0 2 = 0 ∧ diff A 0 = 0 ∧ diff A 1 + diff A 2 = 0
def Swap (A : Subst 3) : Prop :=
  A 0 0 = 0 ∧ A 0 1 + A 0 2 = 0 ∧ diff A 1 = 0 ∧ diff A 2 = 0

variable (h : Action u A)
include h
theorem branches : Straight A ∨ Swap A := by
  obtain ⟨j,hj⟩ := h.has.row h.first (by decide : 0 < 3)
  obtain ⟨l,hl⟩ := diff_ne h
  obtain ⟨h₁,h₂⟩ := planes h
  rcases h₁ with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases h₂ with ⟨hc,hd⟩|⟨hc,hd⟩
  · fin_cases j <;> simp [ha,hb,hc] at hj
  · exact .inl ⟨ha,hb,hc,hd⟩
  · exact .inr ⟨hc,hd,ha,hb⟩
  fin_cases l <;> simp [ha,hb,hc] at hl

structure Mark (A : Subst 3) (q : ℕ) : Prop where
  entries : ∀ i j (l : Fin 3), l.val < q → A i l ≠ 0 → A j l ≠ 0 → i = j ∧ i < q

theorem mark (hk : 2 ≤ k)
    (hr : R k = points axis k q) (hs : S k = points axis k q) : Mark A q :=
  ⟨fun _ _ _ hl hi hj ↦ Arrow.marked h.has h.valid hk hr hs hl hi hj⟩

theorem mono (hm : Mark A 3) (i : Fin 3) :
    ∃ j : Fin 3, A i.val j ≠ 0 ∧ ∀ l, l ≠ j → A i.val l = 0 := by
  choose f hf using fun i : Fin 3 ↦ h.has.row h.first i.isLt
  have hi : Function.Injective f := by
    intro i j he
    have hx := hf i
    rw [he] at hx
    exact Fin.ext (hm.entries _ _ _ (f j).isLt hx (hf j)).1
  refine ⟨f i,hf i,fun l hl ↦ ?_⟩
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hi l
  exact not_ne_iff.mp fun he ↦ hl (congrArg f
    (Fin.ext (hm.entries _ _ _ (f j).isLt (hf j) he).1))

theorem last_row (hq : 2 ≤ q) (hu : q ≤ 3) (hm : Mark A q) :
    ∃ j : Fin 3, ∀ l, l ≠ j → A 2 l = 0 := by
  rcases hu.eq_or_lt with rfl|hu
  · obtain ⟨j,_,hj⟩ := mono h hm 2
    exact ⟨j,hj⟩
  refine ⟨2,fun l hl ↦ ?_⟩
  have hl' : l.val < q := by have hne : l.val ≠ 2 := fun e ↦ hl (Fin.ext e);omega
  exact not_ne_iff.mp fun hh ↦ by have := (hm.entries 2 2 l hl' hh hh).2;omega
end HilbertModality.Rows.Pair
