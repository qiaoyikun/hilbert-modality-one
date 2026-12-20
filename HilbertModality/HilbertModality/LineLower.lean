import HilbertModality.RowVeronese
import HilbertModality.VaryLower

noncomputable section
namespace HilbertModality.Rows
open Lex TopLayer
variable {n q d : ℕ}

theorem axis_active {i} (hi : i < n) : Active n (axis i) :=
  fun _ h ↦ if_neg (by omega)

theorem axis_ne (i : ℕ) : axis i ≠ 0 :=
  fun h ↦ by simpa [axis] using congrFun h i

theorem Active.mono {m : ℕ} {p : Point} (h : Active m p) (hm : m ≤ n) : Active n p :=
  fun _ hi ↦ h _ (hm.trans hi)

theorem Active.add {p q : Point} (hp : Active n p) (hq : Active n q) : Active n (p+q) :=
  fun i hi ↦ by simp [hp i hi,hq i hi]

theorem Active.smul {p : Point} (hp : Active n p) (c : ℂ) : Active n (c • p) :=
  fun i hi ↦ by simp [hp i hi]

namespace Line
def t (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1 + j*(s+1)

def pt (s : ℕ) : ℕ → Point
  | 0 => axis 1
  | j+1 => axis 0 + (t s j : ℂ) • axis 1

theorem active (s i) : Active 2 (pt s i) := by
  cases i
  · exact axis_active (by decide)
  exact (axis_active (by decide : 0 < 2)).add
    ((axis_active (by decide : 1 < 2)).smul _)

theorem nonzero (s i) : pt s i ≠ 0 := by
  cases i
  · exact axis_ne _
  intro h
  simpa [pt,axis] using congrFun h 0

theorem inj (s) : Function.Injective (t s) := by
  rintro (_|i) (_|j) h <;> simp [t] at *
  all_goals omega

theorem distinct (s q) : Distinct (fun i : Fin q ↦ pt s i.val) := by
  refine ⟨fun i ↦ nonzero _ _,?_⟩
  intro i j hij
  refine ⟨0,1,?_⟩
  have hn : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  generalize i.val = a, j.val = b at hn ⊢
  cases a <;> cases b <;> simp [pt,axis] at *
  exact fun h ↦ hn ((inj s h).symm)

theorem four {s u : ℕ} {A : Subst n}
    (hl : ∀ i : Fin 4, ∃ c : ℂ, c ≠ 0 ∧ act A (pt u i.val) = c • pt s i.val) : s = u := by
  obtain ⟨a,ha,h0⟩ := hl 0
  obtain ⟨b,hb,h1⟩ := hl 1
  obtain ⟨c,_,h2⟩ := hl 2
  obtain ⟨d,_,h3⟩ := hl 3
  change act A (axis 1) = a • axis 1 at h0
  norm_num [pt,t] at h1 h2 h3
  rw [act_add,h1,h0] at h2
  rw [act_add,h1,act_smul,h0] at h3
  have he : b = c := by simpa [axis] using congrFun h2 0
  have hf : a = c := by simpa [axis] using congrFun h2 1
  have hg : b = d := by simpa [axis] using congrFun h3 0
  have hm := congrFun h3 1
  simp [axis,← hg,he,← hf,mul_comm] at hm
  exact (hm.resolve_right ha).symm

end Line
end HilbertModality.Rows

namespace HilbertModality.Rows
open TopLayer Lex
variable {H : HF} {R : System} {d n : ℕ}

theorem Layered.letters (h : Layered H (lastDegree H) R)
    (hl : stop H R 1 = plain (box n 1)) (B : Model H (stop H R)) : B.letters n := by
  apply letters_box B hl
  intro k hk f hf _ _
  rw [stop] at hf
  split at hf
  · exact h.homogeneous _ (by omega) (by assumption) _ hf _ (by simp;omega)
  contradiction

theorem line_lower (ha : Admissible H) (hd : 0 < d) (he : d < lastDegree H)
    (hn : 2 ≤ embDim H) (hm : d+1 ≤ coeff H d)
    (hq : 4 ≤ coeff H (d+1)) (ht : coeff H (d+1) ≤ d+1) : ModalityAtLeast H 1 := by
  let R := fun s ↦ join H (lex H) d (Line.pt s)
  let S := fun s ↦ stop H (R s)
  have hl (s) : Layered H (lastDegree H) (R s) := by
    refine join_layered ha hd ht (lex_layered ha _) _ (fun i _ ↦ ?_) ?_
    · rw [← binary_monomials] at hm
      exact in_box (lex_cover hd hm) (point_support _ _) ((Line.active s i).bound _)
    intro k q hk hq
    exact ⟨_,rfl,(Line.distinct s q).full (by rw [Fintype.card_fin];omega)⟩
  have hv (s) : Valid H (S s) := (hl s).valid ha.wellFormed
  have hr (s) : S s 1 = plain (box (embDim H) 1) :=
    (initial (p := Line.pt s) (R := lex H) he.le hd).trans (lex_first H)
  have hu (s) (B : Model H (S s)) := (hl s).letters (hr s) B
  have hp (s) : S s (d+1) = points (Line.pt s) (d+1) (coeff H (d+1)) :=
    later (by omega) (by omega)
  refine labeled S hv hr hu (fun s (i : Fin 4) ↦ Line.pt s i.val)
    (fun s i ↦ (Line.active s i.val).mono hn)
    (fun s (i : Fin (coeff H (d+1))) ↦ Line.pt s i.val) ?_
    (fun _ _ _ _ _ _ _ ↦ Line.four)
  intro s t B C u A hA i
  have hl' := (Line.distinct s (coeff H (d+1))).full (k := d) (by simp [ht])
  apply Arrow.match_point hA (hv s) (hr t) (hu _ B) (hu _ C) (hp s)
    hl' (Line.distinct _ _).nonzero ((Line.active _ _).mono hn) (Line.nonzero _ _)
  rw [hp]
  exact ⟨Fin.castLE hq i,rfl⟩

end HilbertModality.Rows
