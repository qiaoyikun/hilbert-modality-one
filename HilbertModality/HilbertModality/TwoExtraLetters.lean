import HilbertModality.DiagonalChanges
import HilbertModality.CubicPatchFull

/-! Products of two extra generators into a full subspace of the top layer. -/
noncomputable section
namespace HilbertModality.Rows.Band
open Module Fibers TopLayer Lex Grid
variable {H : HF} {r n d : ℕ} {m : ℕ}

structure Good (H : HF) (m r : ℕ) : Prop where
  adm : Admissible H
  first : embDim H = m+2
  len : lastDegree H = r
  late : 2 < r
  full : monomialCount m 2 ≤ coeff H 2
  gap : coeff H 2 < monomialCount (m+1) 2
  top : monomialCount m r ≤ coeff H r

section
variable (h : Good H m r)
include h

theorem lost {i j : ℕ} (hi : m ≤ i) (hj : m ≤ j)
    (p) (hp : p ∈ initialRows H 2) : p (i ::ₘ {j}) = 0 := by
  rw [initialRows.at_level (by rw [h.len];exact h.late.le : 2 ≤ lastDegree H)] at hp
  refine lex_miss hp fun he ↦ ?_
  have hb := (mem_box.mp (seg_bounded (n := m+1)
    (by rw [Nat.multichoose_eq];exact h.gap.le) he)).2
  have hi' := hb i (by simp)
  have hj' := hb j (by simp)
  rw [show i = m by omega,show j = m by omega] at he
  exact missing (by omega : 0 < m+1) (by decide : 0 < 2) h.gap he

theorem core {j} (hj : j < m) : point (axis j) 2 ∈ initialRows H 2 := by
  rw [initialRows.at_level (by rw [h.len];exact h.late.le),point_axis]
  exact lex_cover (by decide) h.full (delta_mem (axis_box _ hj))

theorem probe (j : Box m r) : delta j.val ∈ initialRows H r := by
  rw [initialRows.at_level h.len.ge]
  exact lex_cover (by have := h.late;omega) h.top (delta_mem j.property)

end

def a (m : ℕ) (i : Fin 3) := m + i.val / 2
def b (m : ℕ) (i : Fin 3) := m + (i.val + 1) / 2
def input (m : ℕ) (i : Fin 3) : W := a m i ::ₘ {b m i}
abbrev output (m r : ℕ) (z : Box m r) := z.val
abbrev Index (m r : ℕ) := Fin 3 × Box m r

theorem injective (m) : Function.Injective (input m) := by
  intro i j he
  have hs := congrArg Multiset.sum he
  simp [input,a,b] at hs
  exact Fin.ext (by omega)

theorem in_box (i) : input m i ∈ box (m+2) 2 := by
  simp [input,a,b,mem_box,fits];omega

theorem shaped (h : Good H m r) (x : Index m r → ℂ) :
    Bend H (initialRows H) 2 r (output m r) (row (input m) x) :=
  top_edit (n := m+2) h.adm le_rfl h.len.symm h.late
    (by change monomialCount (m+2) 1 ≤ embDim H;rw [h.first];simp [monomialCount])
    (fun i ↦ (mem_box.mp i.property).1) (Grid.bound in_box x)

theorem closed (h : Good H m r) : Motion.Changes H Set.univ (sys H (input m) (output m r))
    (fun _ _ (A : Subst (m+2)) ↦ Motion.Closed A m) := by
  intro s t B C u A hA i hi j hj
  apply (shaped h s).axis_zero (shaped h t) hA (by decide : 0 < 2)
  · exact lost h hi hi
  exact core h hj

theorem equal (h : Good H m r) : Motion.Changes H Set.univ (sys H (input m) (output m r))
    (fun s t (A : Subst (m+2)) ↦ Motion.Diagonal A m → s.val = t.val) := by
  intro s t B C u A hA hf
  funext ⟨i,j⟩
  have hi : m ≤ a m i := Nat.le_add_right _ _
  have hj : m ≤ b m i := Nat.le_add_right _ _
  have hh := (shaped h s).compare_box (shaped h t) hA (probe h j)
    (box_mem (delta_mem j.property)).2 (by simp) (lost h hi hj)
    (hf.1.closed _ hi) ⟨b m i,by simp,hf.1.closed _ hj⟩
  have hz (l : Box m r) := hf.1.pull (by omega : m ≤ m+2) (mem_box.mp l.property).2
    (box_mem (delta_mem j.property)).2
  have he (p : Row) := Motion.Diagonal.pair hf hi (by unfold a;omega)
    hj (by unfold b;omega) p
  simp only [he,output,hz] at hh
  exact (Grid.read (injective m) (w := output m r) Subtype.val_injective s i j).symm.trans
    (hh.symm.trans (Grid.read (injective m) (w := output m r) Subtype.val_injective t i j))

theorem lower (h : Good H m r) (hd : 2 + Fintype.card (Motion.Key (m+2) m)
    ≤ 3 * monomialCount m r) : ModalityAtLeast H 2 := by
  have f := Grid.family h.adm h.first (by rw [h.len];have := h.late;omega) _ _ (shaped h)
  refine Motion.diagonal f (by omega : m ≤ m+2) ?_ (closed h) (equal h)
  rwa [Extra.univ_dim,Fintype.card_prod,Fintype.card_fin,box_count,natDim_le_natDim]

set_option maxHeartbeats 800000 in
theorem three (ha : Admissible H) (hn : embDim H = 4) (he : lastDegree H = 3)
    (hm : 3 ≤ coeff H 2) (hg : coeff H 2 < 6) (ht : 4 ≤ coeff H 3) :
    ModalityAtLeast H 2 :=
  lower (m := 2) (r := 3) ⟨ha,hn,he,by decide,hm,hg,ht⟩ (by decide)

set_option maxHeartbeats 800000 in
theorem four (ha : Admissible H) (hn : embDim H = 4) (he : lastDegree H = 4)
    (hm : 3 ≤ coeff H 2) (hg : coeff H 2 < 6) (ht : 5 ≤ coeff H 4) :
    ModalityAtLeast H 2 :=
  lower (m := 2) (r := 4) ⟨ha,hn,he,by decide,hm,hg,ht⟩ (by decide)

set_option maxHeartbeats 800000 in
theorem five (ha : Admissible H) (hn : embDim H = 5) (he : lastDegree H = 3)
    (hm : 6 ≤ coeff H 2) (hg : coeff H 2 < 10) (ht : 10 ≤ coeff H 3) :
    ModalityAtLeast H 2 :=
  lower (m := 3) (r := 3) ⟨ha,hn,he,by decide,hm,hg,ht⟩ (by decide)
end HilbertModality.Rows.Band
