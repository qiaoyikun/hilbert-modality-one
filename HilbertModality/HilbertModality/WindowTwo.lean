import HilbertModality.MatrixEntries
import HilbertModality.WindowLower

/-! Cubic corrections with one missing quadratic monomial. -/
noncomputable section
namespace HilbertModality.Rows.Window
open Module Fibers TopLayer AxisPatch Lex
variable {H : HF} {n : ℕ} {R : System}

def square := (box 4 2).erase (0 ::ₘ {3})

theorem nine (ha : Admissible H) (hn : 4 ≤ embDim H) (hm : coeff H 2 = 9)
    (he : 3 < lastDegree H) (hq : coeff H 3 = 1) :
    ∃ R, Seed H 3 R ∧ R 2 = plain square ∧ plain (window 3 2) ⊆ R 2 := by
  let R := place (lex H) 2 (plain square)
  have hr : R 2 = plain square := if_pos rfl
  have hl : Layered H 2 R := by
    refine lex_insert (n := 4) ha (by decide)
      (by simpa [monomialCount,embDim] using hn) ?_ ?_
    · have hc : square.card = 9 := by
        have h0 : (0 ::ₘ {3}) ∈ box 4 2 := mem_box.mpr (by simp)
        rw [square,Finset.card_erase_of_mem h0,← Fintype.card_coe,box_count];rfl
      rw [hm,← hc]
      exact plain_size (fun _ hi ↦ (mem_box.mp (Finset.mem_erase.mp hi).2).1)
    intro p hp
    obtain ⟨a,hh,rfl⟩ := plain_mem hp
    exact box_mem (delta_mem (Finset.mem_erase.mp hh).2)
  refine ⟨R,⟨ha,by decide,he,by omega,by omega,hl,?_,?_⟩,hr,?_⟩
  · simp [R,place,lex_first]
  · intro i hi
    rw [hull,hr,show i = 0 by omega,point_axis]
    apply Submodule.subset_span
    exact delta_mem (Finset.mem_erase.mpr ⟨by decide,axis_box _ (by decide)⟩)
  rw [hr]
  intro f hf
  obtain ⟨a,hh,rfl⟩ := plain_mem hf
  obtain ⟨hc,hf⟩ := win_mem.mp hh
  refine delta_mem (Finset.mem_erase.mpr ⟨?_,mem_box.mpr ⟨hc,fun i hi ↦ ?_⟩⟩)
  · rintro rfl
    exact (by have := hf 0 (by simp);omega)
  have := hf i hi;omega

theorem block (h : Seed H 3 R) (hn : 4 ≤ embDim H) (hq : coeff H 3 = 1)
    (hr : R 2 = plain square) {x y : Row} (hx : Allowed 3 R x) (hy : Allowed 3 R y)
    {B : Model H (system H 3 R x)} {C : Model H (system H 3 R y)}
    {u : Arrow B C} {A : Subst (embDim H)} (hu : u.Has A)
    (i : Fin 3) (hi : i.val < 2) : A 3 (idx hn i) = 0 := by
  let j : Fin (embDim H) := ⟨0,by omega⟩
  have h₀ (l) (hl : l ≠ 0) : A l j = 0 := by
    by_contra hh
    have he := Arrow.marked hu (valid h hx) h.depth (mid h _) (mid h _)
      (by change 0 < _;omega : j.val < coeff H 3) hh hh
    omega
  have hj := Arrow.chosen hu (low h _) (letters h hx B) (letters h hy C)
    (i := j) (fun l hl ↦ h₀ _ (Ne.symm hl))
  have hv : ∀ f ∈ system H 3 R x 2, f (0 ::ₘ {3}) = 0 := by
    rw [lower_rows h _ (by decide),hr]
    intro f hf
    obtain ⟨a,ha,rfl⟩ := plain_mem hf
    exact if_neg (Ne.symm (Finset.mem_erase.mp ha).1)
  have hh : delta (j.val ::ₘ {(idx hn i).val}) ∈ system H 3 R y 2 := by
    rw [lower_rows h _ (by decide),hr]
    apply delta_mem
    refine Finset.mem_erase.mpr ⟨?_,mem_box.mpr ?_⟩
    · simp [Stem.two_eq,idx,j];omega
    simp [idx,j];omega
  have hm := Arrow.constraint hu (valid h hx) (valid h hy) (by decide : 0 < 2)
    (by simp : (0 ::ₘ {3} : W).card = 2) hv hh
  rw [pull_pair A _ _ (show j ≠ idx hn i from fun h ↦ by
    have hh := congrArg Fin.val h
    simp [idx,j] at hh),h₀ 3 (by decide),mul_zero,add_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left hj

def entries : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p ↦ p.1.val ≠ 2 ∨ p.2.val = 2)

set_option maxHeartbeats 650000 in
theorem two (ha : Admissible H) (hn : 4 ≤ embDim H) (hm : coeff H 2 = 9)
    (he : 3 < lastDegree H) (hq : coeff H 3 = 1) : ModalityAtLeast H 2 := by
  obtain ⟨R,h,hr,ht⟩ := nine ha hn hm he hq
  let D := fun x ↦ system H 3 R (form x)
  have hv (x) : Valid H (D x) := valid h (allowed ht x)
  have hp : Vary H Set.univ D := by
    intro k hk hl
    rcases hl.eq_or_lt with rfl|hl
    · refine ⟨fun x ↦ atTop H (form x),?_,fun x _ ↦ (top_rows _ _ _ _).symm⟩
      intro i a
      simp only [atTop,Pi.add_apply]
      apply (PolyOn.const _ _).add
      by_cases hi : i.val = 0
      · simp only [if_pos hi]
        exact mix_poly _ _
      simp only [if_neg hi]
      exact .const _ _
    apply fixed (fun x _ ↦ hv x) hk hl.le
    intro x y
    simp [D,system,stop,place,hl.ne,hl.le]
  refine countRows constructible_univ (fun x _ ↦ hv x) hp (k := 7) ?_ ?_
  · rw [Extra.univ_dim,natDim_le_natDim]
    change 2+7 ≤ Fintype.card ↥(window 3 3)
    rw [Fintype.card_coe,win_card]
    decide
  intro y _ C
  let F := fun (a : Mask.Slot entries → ℂ) i ↦
    pull (matrix (n := embDim H) (Mask.mat entries a)) (w i) (form y)
  refine ⟨F '' Set.univ,?_,?_⟩
  · have hA (i) (j : Fin (embDim H)) : PolyOn id fun z ↦ matrix (Mask.mat entries z) i j := by
      by_cases h : P i ∧ P j.val
      · simp only [matrix,dif_pos h];exact Mask.entries _ _
      simp only [matrix,dif_neg h];exact PolyOn.const id _
    refine (affineDim_polynomial_image Set.univ (fun i ↦ pull_poly hA (w i) (form y))).trans_eq ?_
    rw [Extra.univ_dim,show Fintype.card (Mask.Slot entries) = 7 by
      rw [Fintype.card_coe];decide]
  intro x _ B u
  obtain ⟨A,hA⟩ := u.matrix (letters h (allowed ht _) B) (letters h (allowed ht _) C)
  obtain ⟨c,hc⟩ := invariant h (allowed ht x) (allowed ht y) hA
  have hz (i j : Fin 3) (hi : (i,j) ∉ entries) : compress hn (sub A) c (i,j) = 0 := by
    simp [entries] at hi
    simp only [compress,hi.1]
    rw [block h hn hq hr (allowed ht x) (allowed ht y) hA j (by omega),mul_zero]
  obtain ⟨a,ha⟩ := Mask.pack _ hz
  refine ⟨a,Set.mem_univ _,?_⟩
  funext i
  unfold F
  rw [ha,evaluate,← hc _ (by rw [hq];exact good i)]
  exact mix_at Subtype.val_injective x i
end HilbertModality.Rows.Window
