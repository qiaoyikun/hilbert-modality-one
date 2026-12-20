import HilbertModality.PlaneMarkIndependence
import HilbertModality.HigherGrowth

/-! Plane point configurations for quartic layers of rank at most the cubic rank. -/
noncomputable section
namespace HilbertModality.Rows.PlaneMarks
open Module Fibers TopLayer Lex
variable {H : HF} {k n : ℕ} {a b : ℕ} {x y : Vec 2}

theorem full (hx : x ∈ good) (ha : a ≤ 9) (hk : 3 ≤ k) :
    Full k (fun i : Fin a ↦ point (pt x i.val) k) :=
  ((show Full 3 (fun i : Fin 9 ↦ point (pt x i.val) 3) from hx).trim
    (Fin.castLE_injective ha)).higher (fun _ ↦ nz _ _) hk

structure Shape (H : HF) : Prop where
  adm : Admissible H
  n : 3 ≤ embDim H
  quad : 6 ≤ coeff H 2
  low : 5 ≤ coeff H 4
  drop : coeff H 4 ≤ coeff H 3
  high : coeff H 3 ≤ 9
  cap : coeff H 5 ≤ 4

section
variable (h : Shape H)
include h

theorem prev (hk : 3 ≤ k) : coeff H (k+1) ≤ coeff H k := by
  by_cases h3 : k = 3
  · subst k;exact h.drop
  have ht := h.cap
  by_cases h4 : k = 4
  · subst k;exact ht.trans ((by decide : 4 ≤ 5).trans h.low)
  have hh := tail h.adm (by decide : 0 < 5) (ht.trans (by decide)) (show 5 ≤ k by omega)
  exact down h.adm (by omega) (by omega)

theorem layered (hx : x ∈ good) : Layered H (lastDegree H) (join H (lex H) 2 (pt x)) := by
  have hr := lex_layered h.adm 2
  constructor
  · intro k hk _
    rw [join];split
    · exact hr.size k hk (by assumption)
    have ht : coeff H k ≤ 9 := by
      have hh : 3 ≤ k := by omega
      clear * - h hh
      induction k, hh using Nat.le_induction with
      | base => exact h.high
      | succ k hk ih => exact (prev h hk).trans ih
    exact ⟨_,rfl,full hx ht (by omega)⟩
  · intro k hk _
    rw [join];split
    · exact hr.homogeneous k hk (by assumption)
    rintro _ ⟨i,rfl⟩
    exact point_support _ _
  intro k hk _ f hh i
  rw [join] at hh
  rw [hull,join]
  split at hh
  · rw [if_pos (by omega)]
    exact hr.step k hk (by assumption) f hh i
  obtain ⟨j,rfl⟩ := hh
  rw [point_shift _ hk]
  apply Submodule.smul_mem
  split
  · obtain rfl : k = 2 := by omega
    exact point_in (active _ _) (by decide) h.quad
  exact Submodule.subset_span ⟨⟨j.val,j.isLt.trans_le (prev h (by omega))⟩,rfl⟩

end

theorem rigid {A : Subst n} (hb : 5 ≤ b)
    (ha : ∀ i : Fin b, ∃ c : ℂ, c ≠ 0 ∧ act A (pt y i.val) = c • pt x i.val) :
    x = y := by
  obtain ⟨a,ha',ha0⟩ := ha ⟨0,by omega⟩
  obtain ⟨d,_,ha1⟩ := ha ⟨1,by omega⟩
  obtain ⟨e,_,ha2⟩ := ha ⟨2,by omega⟩
  obtain ⟨c,_,hc⟩ := ha ⟨3,by omega⟩
  obtain ⟨f,_,hf⟩ := ha ⟨4,by omega⟩
  change act A (axis 0) = a • axis 0 at ha0
  change act A (axis 1) = d • axis 1 at ha1
  change act A (axis 2) = e • axis 2 at ha2
  simp only [pt,act_add,act_smul,ha0,ha1,ha2] at hc hf
  have hac : a = c := by simpa [axis] using congrFun hc 0
  have hdc : d = c := by simpa [axis] using congrFun hc 1
  have hec : e = c := by simpa [axis] using congrFun hc 2
  have haf : a = f := by simpa [axis] using congrFun hf 0
  subst f d e c
  funext i
  apply mul_left_cancel₀ ha'
  fin_cases i
  · simpa [axis,mul_comm] using congrFun hf.symm 1
  simpa [axis,mul_comm] using congrFun hf.symm 2

theorem lower (h : Shape H) : ModalityAtLeast H 2 := by
  let S := fun x ↦ extend H (lex H) 2 (pt x)
  have he : 4 ≤ lastDegree H := next_bound (d := 3) (by
    change 0 < coeff H 4;have := h.low;omega)
  have hv (x) (hx : x ∈ good) : Valid H (S x) := (layered h hx).valid h.adm.wellFormed
  have hr (s : good) : S s 1 = plain (box (embDim H) 1) :=
    (initial (p := pt s.val) (R := lex H) (by omega : 2 ≤ lastDegree H)
      (by decide : 1 ≤ 2)).trans (lex_first H)
  have hu (s : good) (B : Model H (S s)) := (layered h s.property).letters (hr s) B
  have hp (s) : S s 4 = points (pt s) 4 (coeff H 4) := later he (by decide)
  have hc : ConstructibleSet good := by simpa using open_good.constructible.compl
  have hd : natDim 2 ≤ affineDim good := by
    rw [Quad.dim_of_algebraic_compl open_good sample,Fintype.card_fin]
  let F := fun (s : good) (i : Fin (coeff H 4)) ↦ pt s.val i.val
  refine labeled_rank hc hv (vary_join (by omega) hv poly) hd hr hu F
    (fun s i ↦ (active s.val i.val).mono h.n) F ?_
    (fun _ _ _ _ _ _ _ h' ↦ Subtype.ext (rigid h.low h'))
  intro s t B C u A hA i
  apply Arrow.match_point hA (hv s s.property) (hr t) (hu _ B) (hu _ C) (hp s)
    (full s.property (h.drop.trans h.high) le_rfl) (fun _ ↦ nz _ _)
    ((active t.val i.val).mono h.n) (nz _ _)
  rw [hp]
  exact ⟨i,rfl⟩
end HilbertModality.Rows.PlaneMarks
