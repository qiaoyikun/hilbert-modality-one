import HilbertModality.VerticalForms

/-! Two point tails with corrections transverse to the binary line. -/
noncomputable section
namespace HilbertModality.Rows.Vertical
open Module Fibers TopLayer Lex
variable {H : HF} {r k n d : ℕ} {R : System} {b : ℕ} {a : ℂ}

theorem lower (h : Fan H R r (k+2) b (Line.pt 0)) (hk : 0 < k)
    (hn : 3 ≤ n) (hb : 2 ≤ b) (hl : R 1 = plain (box n 1))
    (hm : plain (box 3 (k+1)) ⊆ R (k+1))
    (hv : k+2 ≤ r → ∀ x ∈ R (k+2), ∀ j l, x (word k j l) = 0) :
    ModalityAtLeast H 2 := by
  have ed (x) : Edit R (k+2) b (form k x) :=
    InBox.edit (by omega) hm (fun _ _ ↦ box_form _ _ _)
  apply h.rank_bound ed (poly k) hl (fun i _ ↦ (Line.active 0 i).mono (by omega))
  intro s t B C u A hu hp
  obtain ⟨c,hc,hc'⟩ := hp ⟨0,by omega⟩
  obtain ⟨a,ha,ha'⟩ := hp ⟨1,by omega⟩
  have van (l j) (_ : j < b) : ev (Line.pt 0 j) (l ::ₘ pure 2 k) = 0 := by
    rw [ev_cons,ev_pure,(Line.active 0 j) 2 le_rfl,zero_pow hk.ne',mul_zero]
  have h0 : act A (axis 0) = a • axis 0 := by
    simpa [Line.pt,Line.t] using ha'
  refine recover (H := H) (k := k) ?_ hn ha hc h0 hc'
  constructor
  · intro j l hj
    exact h.read_single (ed t) (ed s) (by omega : 0 < b) hu hc'
      (by simp) (van l) j (if_neg hj) (fun ht x hx ↦ hv ht x hx j l)
  intro j l hj
  exact h.read_single (ed t) (ed s) (by omega : 1 < b) hu ha'
    (by simp) (van l) j (by simp [Line.pt,Line.t,axis,hj]) (fun ht x hx ↦ hv ht x hx j l)

theorem narrow (ha : Admissible H) (hd : 3 ≤ d) (hn : 3 ≤ embDim H)
    (hm : monomialCount 3 (d-1) ≤ coeff H (d-1))
    (hb : 2 ≤ coeff H d) (ht : coeff H d ≤ d) (he : coeff H d ≤ coeff H (d+1)) :
    ModalityAtLeast H 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  have hp : plain (box 3 (k+1)) ⊆ lex H (k+1) := lex_cover (by omega) hm
  have h : Fan H (lex H) (k+1) (k+2) (coeff H (k+2)) (Line.pt 0) := by
    refine ⟨ha,by omega,by omega,le_rfl,rfl,ht,he,lex_layered ha _,?_,
      fun q _ ↦ Line.distinct 0 q⟩
    intro i _
    exact in_box hp (point_support _ _) (((Line.active 0 i).mono (by decide)).bound _)
  exact lower h (by omega) hn hb (lex_first H) hp (by omega)

theorem wide (ha : Admissible H) (hd : 3 ≤ d) (hn : 3 ≤ embDim H)
    (hm : monomialCount 3 (d-1) ≤ coeff H (d-1))
    (hb : coeff H d = d+1) (ht : 2 ≤ coeff H (d+1)) (he : coeff H (d+1) ≤ d+1) :
    ModalityAtLeast H 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  let R := place (lex H) (k+2) (plain (box 2 (k+2)))
  have hh : Layered H (k+2) R := by
    apply lex_insert (n := 3) ha (by omega) hm
    · have hc : coeff H (k+2) = (box 2 (k+2)).card := by
        rw [hb,← Fintype.card_coe,box_count,binary_monomials]
      rw [hc]
      exact plain_size (fun _ h ↦ (mem_box.mp h).1)
    intro x hx
    exact ⟨(box_mem hx).1,fun a ha ↦ (box_mem hx).2 a
      (fun hu ↦ ha fun i hi ↦ (hu _ hi).trans (by decide))⟩
  have h : Fan H R (k+2) (k+2) (coeff H (k+2+1)) (Line.pt 0) := by
    refine ⟨ha,by omega,le_rfl,by omega,rfl,he,le_rfl,hh,?_,fun q _ ↦ Line.distinct 0 q⟩
    intro i _
    exact in_box (n := 2) (by simp [R,place]) (point_support _ _) ((Line.active _ _).bound _)
  apply lower h (by omega) hn ht
  · simp [R,place,lex_first]
  · rw [show R (k+1) = lex H (k+1) from if_neg (by omega)]
    exact lex_cover (by omega) hm
  intro _ x hx j l
  rw [show R (k+2) = plain (box 2 (k+2)) from if_pos rfl] at hx
  have hw : 2 ∈ word k j l := by simp [word,pure,Multiset.mem_replicate,show k ≠ 0 by omega]
  exact (box_mem hx).2 _ (fun hh ↦ lt_irrefl 2 (hh 2 hw))
end HilbertModality.Rows.Vertical
