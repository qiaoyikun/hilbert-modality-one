import HilbertModality.LineLower
import HilbertModality.BendCompare

noncomputable section
namespace HilbertModality.Rows
open TopLayer
variable {H : HF} {R S : System} {n : ℕ} {A F : Subst n}
variable {B : Model H R} {C : Model H S} {u : Arrow B C}

theorem pull_inverse (hf : ∀ j : Fin n, act A (act F (axis j.val)) = axis j.val)
    {a : W} (ha : fits n a) (p : Row) :
    pull A a (fun b ↦ pull F b p) = p a := by
  induction a using Multiset.induction_on generalizing p with
  | empty => rfl
  | cons i a ih =>
    have hi := ha i (Multiset.mem_cons_self _ _)
    have hh : fits n a := fun j hj ↦ ha j (Multiset.mem_cons_of_mem hj)
    have hm (j : Fin n) : pull A a (fun b ↦ pull F (j.val ::ₘ b) p) =
        ∑ l, F j.val l * p (l.val ::ₘ a) := by
      let v (l : Fin n) : Row := fun b ↦ pull F b (fun t ↦ p (l.val ::ₘ t))
      have hv : (fun b ↦ pull F (j.val ::ₘ b) p) = ∑ l, F j.val l • v l := by
        funext b
        rw [pull_cons,Finset.sum_apply];rfl
      rw [hv,pull_sum]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg (_ * ·) (ih hh _)
    rw [pull_cons]
    simp_rw [hm,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem (⟨i,hi⟩ : Fin n) (Finset.mem_univ _)]
    · have hx := congrFun (hf ⟨i,hi⟩) i
      rw [act] at hx
      simp only [act_axis F ⟨i,hi⟩] at hx
      rw [axis,if_pos rfl] at hx
      simp_rw [← mul_assoc,← Finset.sum_mul]
      rw [hx,one_mul]
    intro l _ hl
    have hx := congrFun (hf l) i
    rw [act] at hx
    simp only [act_axis F l] at hx
    rw [axis,if_neg (show i ≠ l.val from fun e ↦ hl (Fin.ext e.symm))] at hx
    simp_rw [← mul_assoc,← Finset.sum_mul]
    rw [hx,zero_mul]

theorem Arrow.cancel (hu : u.Has A) (hv : u.inv.Has F)
    (hr : R 1 = plain (Lex.box n 1)) {a : W} (ha : fits n a) (p : Row) :
    pull A a (fun b ↦ pull F b p) = p a :=
  pull_inverse (fun j ↦ Arrow.reverse_act hv hu hr (axis_active j.isLt)) ha p

end HilbertModality.Rows

/-! Inverting the output block of a change of relations. -/
namespace HilbertModality.Rows
open TopLayer Lex

variable {H : HF} {R : System} {m n r : ℕ} {A F : Subst n}
variable {S T : System} {B : Model H S} {C : Model H T} {u : Arrow B C}

abbrev slot (j : Box m r) : W := j.val

theorem unmix (j : Box m r) (a : Box m r) : delta (slot j) (slot a) =
    if a = j then 1 else 0 := by simp [delta,slot,Subtype.val_inj]

theorem inverse_sum (hu : u.Has A) (hv : u.inv.Has F)
    (hr : S 1 = plain (box n 1)) (hm : m ≤ n)
    (hz : ∀ i, m ≤ i → ∀ j : Fin n, j.val < m → F i j = 0)
    (i j : Box m r) :
    ∑ l : Box m r, pull F (slot l) (delta (slot j)) * pull A (slot i) (delta (slot l)) =
      delta (slot j) (slot i) := by
  have hi := mem_box.mp i.property
  let p : Row := fun a ↦ pull F a (delta (slot j))
  rw [← pull_sum A (slot i) (fun l : Box m r ↦ delta (slot l)) (fun l ↦ p (slot l)),
    ← Arrow.cancel hu hv hr (a := slot i) (fun _ h ↦ (hi.2 _ h).trans_le hm) (delta (slot j))]
  apply pull_congr
  intro a ha _
  by_cases h : a ∈ box m r
  · let x : Box m r := ⟨a,h⟩
    change (∑ l : Box m r, p (slot l) • delta (slot l)) (slot x) = p (slot x)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unmix]
    simp
  have hh : ¬ fits m a := fun hh ↦ h (mem_box.mpr ⟨ha.trans hi.1,hh⟩)
  have hs (l : Box m r) := (box_mem (delta_mem l.property)).2 a hh
  have he : Misses F m a := by
    unfold fits at hh
    push_neg at hh
    obtain ⟨k,hk,hk'⟩ := hh
    exact ⟨k,hk,hz _ hk'⟩
  rw [he.vanish (box_mem (delta_mem j.property)).2]
  simp [Finset.sum_apply,slot,hs]

theorem solve_block (hu : u.Has A) (hv : u.inv.Has F) (hr : S 1 = plain (box n 1))
    (hm : m ≤ n) (hz : ∀ i, m ≤ i → ∀ j : Fin n, j.val < m → F i j = 0)
    (x y : Box m r → ℂ) (he : ∀ l, y l = ∑ i, x i * pull A (slot i) (delta (slot l)))
    (j : Box m r) :
    x j = ∑ l, y l * pull F (slot l) (delta (slot j)) := by
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  symm
  have hi (i : Box m r) : ∑ l : Box m r,
      x i * pull A (slot i) (delta (slot l)) * pull F (slot l) (delta (slot j)) =
      x i * delta (slot j) (slot i) := by
    rw [← inverse_sum hu hv hr hm hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [hi,unmix]
  simp

end HilbertModality.Rows
