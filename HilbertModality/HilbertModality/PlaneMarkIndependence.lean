import HilbertModality.LineModality

/-! A projective frame and five further points imposing independent conditions on cubics. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {ι κ : Type} {r k : ℕ}

section
open Lex
namespace PlaneMarks

def pt (x : Vec 2) : ℕ → Point
  | 0 => axis 0
  | 1 => axis 1
  | 2 => axis 2
  | 3 => axis 0 + axis 1 + axis 2
  | 4 => axis 0 + x 0 • axis 1 + x 1 • axis 2
  | 5 => axis 0 + (2 : ℂ) • axis 1
  | 6 => axis 0 + axis 2
  | 7 => axis 0 + (2 : ℂ) • axis 2
  | _ => axis 1 + axis 2

theorem active (x i) : Active 3 (pt x i) := by
  intro j hj
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => simp [pt,axis,h0,h1,h2]

theorem nz (x i) : pt x i ≠ 0 := by
  intro h
  match i with
  | 0 | 1 | 2 => exact axis_ne _ h
  | 3 | 4 | 5 | 6 | 7 => simpa [pt,axis] using congrFun h 0
  | _+8 => simpa [pt,axis] using congrFun h 1

theorem poly (i j) : PolyOn id (fun x ↦ pt x i j) := by
  match i with
  | 4 =>
    simp only [pt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ((PolyOn.const _ _).add ((PolyOn.coord _ _).mul (.const _ _))).add
      ((PolyOn.coord _ _).mul (.const _ _))
  | 0 | 1 | 2 | 3 | 5 | 6 | 7 | _+8 => simp only [pt];exact PolyOn.const _ _

def good := {x : Vec 2 | Full 3 (fun i : Fin 9 ↦ point (pt x i.val) 3)}

theorem open_good : AlgebraicSet goodᶜ :=
  full_open (f := fun x (i : Fin 9) ↦ point (pt x i.val) 3) (fun _ a ↦
    point_poly (poly _) _ a) 3

end PlaneMarks

end

section
open Lex
namespace PlaneMarks

set_option maxHeartbeats 1500000 in
theorem sample : good.Nonempty := by
  refine ⟨![1,0],?_⟩
  apply full_of_coeff
  intro c hc
  have ht (i j k : ℕ) := hc (i ::ₘ j ::ₘ {k}) (by simp)
  simp only [Fin.sum_univ_succ,point,atDeg,Multiset.card_cons,Multiset.card_singleton,
    Nat.reduceAdd,↓reduceIte,
    ev_cons,show ∀ (q : Point) k, ev q {k} = q k from by simp [ev]] at ht
  have h0 := ht 0 1 2
  norm_num [pt,axis] at h0
  have h1 := ht 0 1 1
  norm_num [pt,axis] at h1
  have h2 := ht 0 0 1
  norm_num [pt,axis] at h2
  have h3 := ht 0 2 2
  norm_num [pt,axis] at h3
  have h4 := ht 0 0 2
  norm_num [pt,axis] at h4
  have h5 := ht 1 1 2
  norm_num [pt,axis] at h5
  have h6 := ht 0 0 0
  norm_num [pt,axis] at h6
  have h7 := ht 1 1 1
  norm_num [pt,axis] at h7
  have h8 := ht 2 2 2
  norm_num [pt,axis] at h8
  have e3 : c 3 = 0 := h0
  have e4 : c 4 = 0 := by linear_combination (norm := ring!) 2*h2 - h1 - h0
  have e5 : c 5 = 0 := by linear_combination (norm := ring!) (h1 - h2)/2
  have e6 : c 6 = 0 := by linear_combination (norm := ring!) 2*h4 - h3 - h0
  have e7 : c 7 = 0 := by linear_combination (norm := ring!) (h3 - h4)/2
  have e8 : c 8 = 0 := by linear_combination (norm := ring!) h5 - h0
  have e0 : c 0 = 0 := by linear_combination (norm := ring!) h6 - e3 - e4 - e5 - e6 - e7
  have e1 : c 1 = 0 := by linear_combination (norm := ring!) h7 - e3 - e4 - 8*e5 - e8
  have e2 : c 2 = 0 := by linear_combination (norm := ring!) h8 - e3 - e6 - 8*e7 - e8
  intro i
  fin_cases i <;> assumption

end PlaneMarks

end

theorem Full.trim [Fintype ι] [Fintype κ] {f : ι → Row}
    (h : Full k f) {e : κ → ι} (he : Function.Injective e) :
    Full k (fun j ↦ f (e j)) := by
  classical
  apply full_of_coeff
  intro c hc i
  let v := Function.extend e c 0
  have hz (a : W) (ha : a.card = k) : ∑ j, v j * f j a = 0 := by
    rw [← hc _ ha]
    refine (Fintype.sum_of_injective e he _ _ ?_ ?_).symm
    · intro j hj
      simp [v,Function.extend_apply' _ _ j hj]
    intro j
    simp [v,he.extend_apply]
  exact (he.extend_apply c 0 i).symm.trans (h.zero_coeff v hz _)

theorem Full.higher [Fintype ι] {p : ι → Point}
    (h : Full k (fun i ↦ point (p i) k)) (hn : ∀ i, p i ≠ 0) (hr : k ≤ r) :
    Full r (fun i ↦ point (p i) r) := by
  induction r, hr using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    apply full_of_coeff
    intro c hc i
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hn i)
    have he (a : W) (ha : a.card = d) :
        ∑ l, c l * p l j * point (p l) d a = 0 := by
      simpa only [point_at _ ha,point_at _ (show (j ::ₘ a).card = d+1 by simp [ha]),
        ev_cons,mul_assoc] using hc (j ::ₘ a) (by simp [ha])
    exact (mul_eq_zero.mp (ih.zero_coeff (fun l ↦ c l * p l j) he i)).resolve_right hj
end HilbertModality.Rows
