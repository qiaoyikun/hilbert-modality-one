import HilbertModality.Frame
import HilbertModality.PolyCoords

/-! Polynomial formulas on both sides of the incidence chart, with the reciprocal
of the frame determinant included as one coordinate. -/

namespace HilbertModality

variable {Ω ι : Type} {H : HF} {x : Ω → ι → ℂ}

/-- Entries of the frame are either fixed by the marks or free entries of its lower rows. -/
theorem polyOn_frame (u : Marks H) (r : Ω → FrameIndex H → ℂ)
    (h : ∀ i, PolyOn x (fun t ↦ r t i)) (i j : QuotIndex H) :
    PolyOn x (fun t ↦ frame u (r t) i j) := by
  cases i using Fin.cases with
  | zero => exact PolyOn.const x (aug H (u j))
  | succ i => exact (h (j,i)).congr fun t ↦ (frame_succ u (r t) i j).symm

private theorem inv_entry_poly {κ : Type} [Fintype κ] [DecidableEq κ]
    {M : Ω → Matrix κ κ ℂ} (hm : ∀ i j, PolyOn x (fun t ↦ M t i j))
    (hi : PolyOn x (fun t ↦ ((M t).det)⁻¹)) (i j : κ) :
    PolyOn x (fun t ↦ (M t)⁻¹ i j) := by
  refine (hi.mul (PolyOn.adjugate hm i j)).congr fun t ↦ ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]

private theorem mulVec_poly {κ : Type} [Fintype κ]
    {M : Ω → Matrix κ κ ℂ} {v : Ω → κ → ℂ}
    (hm : ∀ i j, PolyOn x (fun t ↦ M t i j)) (hv : ∀ i, PolyOn x (fun t ↦ v t i))
    (i : κ) : PolyOn x (fun t ↦ (M t).mulVec (v t) i) :=
  PolyOn.sum (f := fun t j ↦ M t i j * v t j) (fun j ↦ (hm i j).mul (hv j))

variable {u : Marks H} {L : Ω → BottomMap H}
  {q : Ω → Trunc H →ₗ[ℂ] Vec (radicalDim H+1)} {J : Ω → Ideal (Trunc H)}

theorem polyOn_chart (hq : ∀ t i, q t (u i) = basisVector i)
    (hk : ∀ t a, q t a = 0 ↔ a ∈ J t) (hl : ∀ t a, wide H (L t) a = 0 ↔ a ∈ J t)
    (hg : ∀ t, GoodFrame u (L t)) (hi : PolyOn x (fun t ↦ ((frame u (rows u (L t))).det)⁻¹))
    (hp : ∀ a i, PolyOn x (fun t ↦ L t a i)) (w : Word H) (i : QuotIndex H) :
    PolyOn x (fun t ↦ q t (wordValue H w) i) := by
  have hr (j : FrameIndex H) : PolyOn x (fun t ↦ rows u (L t) j) := hp (u j.1) j.2
  have hm := polyOn_frame u (fun t ↦ rows u (L t)) hr
  have hv (j : QuotIndex H) : PolyOn x (fun t ↦ wide H (L t) (wordValue H w) j) := by
    cases j using Fin.cases with
    | zero => exact PolyOn.const x (aug H (wordValue H w))
    | succ j => exact (hp _ j).congr fun t ↦ (wide_succ H (L t) (wordValue H w) j).symm
  refine (mulVec_poly (M := fun t ↦ (frame u (rows u (L t)))⁻¹)
    (v := fun t ↦ wide H (L t) (wordValue H w)) (inv_entry_poly hm hi) hv i).congr ?_
  exact fun t ↦ congrFun (chart_eq_frame (hq t) (hk t) (hl t) (hg t) _).symm i

theorem polyOn_law_of_chart {β : Ω → Law (radicalDim H)}
    (hq : ∀ t i, q t (u i) = basisVector i)
    (hk : ∀ t a, q t a = 0 ↔ a ∈ J t) (hl : ∀ t a, wide H (L t) a = 0 ↔ a ∈ J t)
    (hg : ∀ t, GoodFrame u (L t)) (hi : PolyOn x (fun t ↦ ((frame u (rows u (L t))).det)⁻¹))
    (hc : ∀ t, Compatible H (β t) (L t))
    (hz : ∀ w i, PolyOn x (fun t ↦ q t (wordValue H w) i))
    (hr : ∀ j, PolyOn x (fun t ↦ rows u (L t) j)) :
    (∀ i, PolyOn x (fun t ↦ lawCoordinates (β t) i)) ∧ ∀ a i, PolyOn x (fun t ↦ L t a i) := by
  let M := fun t ↦ frame u (rows u (L t))
  have hm : ∀ i j, PolyOn x (fun t ↦ M t i j) := polyOn_frame u _ hr
  have hp (a : Trunc H) (i : QuotIndex H) : PolyOn x (fun t ↦ q t a i) := by
    refine (PolyOn.sum (f := fun t w ↦ wordCoeffs H a w * q t (wordValue H w) i)
      (fun w ↦ (PolyOn.const x _).mul (hz w i))).congr ?_
    intro t
    exact chartEval_eq (z := fun p ↦ q t (wordValue H p.1) p.2)
      (q := q t) (fun _ _ ↦ rfl) a i
  have hL (a : Trunc H) (i : Fin (radicalDim H)) : PolyOn x (fun t ↦ L t a i) := by
    refine (mulVec_poly (M := M) (v := fun t ↦ q t a) hm (hp a) i.succ).congr ?_
    intro t
    exact (congrFun (wide_eq_frame (hq t) (hk t) (hl t) a).symm i.succ).trans
      (wide_succ _ _ _ _)
  refine ⟨?_, hL⟩
  rintro ⟨i,j,k⟩
  have hm' := inv_entry_poly (M := M) hm hi
  let F := fun t l m ↦ ((M t)⁻¹ l i.succ * (M t)⁻¹ m j.succ) * L t (u l * u m) k
  have hF (l m) : PolyOn x (fun t ↦ F t l m) :=
    ((hm' l i.succ).mul (hm' m j.succ)).mul (hL (u l * u m) k)
  refine (PolyOn.sum (f := fun t l ↦ ∑ m, F t l m) (fun l ↦
    PolyOn.sum (f := fun t m ↦ F t l m) (hF l))).congr ?_
  exact fun t ↦ (law_eq_frame (hg t) (hc t) i j k).symm

end HilbertModality
