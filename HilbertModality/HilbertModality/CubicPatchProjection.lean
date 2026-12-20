import HilbertModality.TopCorrections
import HilbertModality.HigherGrowth

/-! Counting allowable linear substitutions for compressed cubic layers. -/
noncomputable section
namespace HilbertModality.Rows.CubicPatch
open Module Fibers TopLayer Lex Gap
variable {H : HF} {t : ℕ} {w : Fin t → W} {x y : Vec t} {A : Subst 4}

structure TopShape (H : HF) : Prop where
  adm : Admissible H
  first : embDim H = 4
  len : lastDegree H = 3
  lo : 6 ≤ coeff H 2
  hi : coeff H 2 ≤ 9

def system (H : HF) (w : Fin t → W) (x : Vec t) := data (initialRows H) 2 3 w x

section
variable (h : TopShape H)
include h

theorem low : initialRows H 1 = plain (box 4 1) := initialRows.first
  (by rw [h.len];decide) h.first

theorem change (hw : ∀ i, w i ∈ box 3 3) (x : Vec t) :
    Bend H (initialRows H) 2 3 w (factors 2 3 x) :=
  top_edit (n := 4) h.adm le_rfl h.len.symm (by decide)
    (by change 4 ≤ embDim H;rw [h.first])
    (fun i ↦ (mem_box.mp (hw i)).1)
    (fun _ ↦ (InBox.point (axis_active (by decide))).smul _)

theorem absent (p) (hp : p ∈ initialRows H 2) : p (pure 3 2) = 0 := by
  rw [initialRows.at_level (by rw [h.len];decide : 2 ≤ lastDegree H)] at hp
  exact lex_miss hp (missing (by decide : 0 < 4) (by decide)
    (by change coeff H 2 < 10;have := h.hi;omega))

theorem present (i) (hi : i < 3) : point (axis i) 2 ∈ initialRows H 2 := by
  rw [initialRows.at_level (by rw [h.len];decide : 2 ≤ lastDegree H),point_axis]
  exact lex_cover (H := H) (k := 2) (n := 3) (by decide) h.lo (delta_mem (axis_box _ hi))

variable (hw : ∀ i, w i ∈ box 3 3)
variable {B : Model H (system H w x)} {C : Model H (system H w y)}
variable {u : Arrow B C} (hu : u.Has A)
include hw hu

theorem transverse (j : Fin 4) (hj : j.val < 3) : A 3 j = 0 :=
  (change h hw x).axis_zero (change h hw y) hu (by decide : 0 < 2)
    (absent h) (present h _ hj)

theorem nz : A 3 3 ≠ 0 := by
  obtain ⟨F,hF⟩ := u.inv.matrix ((change h hw y).letters (low h) C)
    ((change h hw x).letters (low h) B)
  have hl := ((change h hw x).same (by decide) (by decide)).trans (low h)
  have he := congrFun (Arrow.reverse_act hF (show u.inv.inv.Has A from hu) hl
    (axis_active (by decide : 3 < 4))) 3
  intro hh
  norm_num [act,Fin.sum_univ_succ,transverse h hw hu 0 (by decide),
    transverse h hw hu 1 (by decide),transverse h hw hu 2 (by decide),axis,
    show A 3 (Fin.succ 2) = 0 from hh] at he

end

section
variable (h : TopShape H) (hw : ∀ i, w i ∈ box 3 3)
variable {B : Model H (system H w x)} {C : Model H (system H w y)}
variable {u : Arrow B C} (hu : u.Has A)
include h hw hu

theorem projected (hs : ∀ i, w i ∈ seg 3 (coeff H 3)) (hi : Function.Injective w) (j) :
    (A 3 3)^2 * y j = ∑ i, x i * pull A (w i) (delta (w j)) := by
  have hp : delta (w j) ∈ initialRows H 3 := by
    rw [initialRows.at_level h.len.ge]
    exact delta_mem (hs j)
  have he := (change h hw x).compare_box (change h hw y) hu hp
    (box_mem (delta_mem (hw j))).2 (i := 3) (a := {3}) (by simp)
    (absent h) (transverse h hw hu) ⟨3,by simp,transverse h hw hu⟩
  have he' : pull A (3 ::ₘ {3}) (point (axis 3) 2) = (A 3 3)^2 := by
    rw [pull_point _ _ (by simp)]
    change ev (act A (axis (3 : Fin 4).val)) (pure 3 2) = _
    rw [ev_pure,act_axis]
  have hδ (i) : delta (w j) (w i) = if i = j then 1 else 0 := by simp [delta,hi.eq_iff]
  have hp' : point (axis 3) 2 (3 ::ₘ {3}) = 1 := by
    rw [point_axis];exact if_pos rfl
  simpa [factors,pull_coeff,he',hδ,hp',mul_comm] using he

end

def image (D : Finset (Fin 3 × Fin 3)) (w : Fin t → W) (y : Vec t)
    (a : Mask.Slot D → ℂ) (j : Fin t) :=
  ∑ i, y i * pull (sub (Mask.mat D a)) (w i) (delta (w j))

theorem lower (h : TopShape H) (hw : ∀ i, w i ∈ box 3 3)
    (hs : ∀ i, w i ∈ seg 3 (coeff H 3)) (hi : Function.Injective w)
    (D : Finset (Fin 3 × Fin 3)) (hd : 2 + D.card ≤ t)
    (hz : Motion.Changes H Set.univ (system H w) (fun _ _ (A : Subst 4) ↦
      ∀ i j : Fin 3, (i,j) ∉ D → A i.val (j.castLE (by decide)) = 0)) :
    ModalityAtLeast H 2 := by
  have hv : Vary H Set.univ (system H w) :=
    vary_data (.const (initialRows.valid h.adm)) _ _ _ (p := id) (PolyOn.coord id)
  refine countRows constructible_univ (fun x _ ↦ (change h hw x).valid) hv (k := D.card) ?_ ?_
  · rwa [Extra.univ_dim,Fintype.card_fin,natDim_le_natDim]
  intro y _ C
  have hp (j) : PolyOn id (fun z ↦ image D w y z j) :=
    PolyOn.sum (f := fun a i ↦ y i * pull (sub (Mask.mat D a)) (w i) (delta (w j)))
      (fun _ ↦ (PolyOn.const _ _).mul (pull_poly (Mask.poly D) _ _))
  refine ⟨image D w y '' Set.univ,(affineDim_polynomial_image _ hp).trans_eq ?_,?_⟩
  · rw [Extra.univ_dim,Fintype.card_coe]
  intro x _ B u
  obtain ⟨F,hF⟩ := u.inv.matrix ((change h hw y).letters (low h) C)
    ((change h hw x).letters (low h) B)
  have hn := nz h hw hF
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq ((sub F 3 3)^2)⁻¹ (by decide : 0 < 3)
  let A := part (by decide : 3 ≤ 4) F
  have hZ (i j : Fin 3) (hi : (i,j) ∉ D) : l * A (i,j) = 0 := by
    have hh := hz ⟨y,Set.mem_univ _⟩ ⟨x,Set.mem_univ _⟩ C B u.inv F hF i j hi
    rw [sub,dif_pos (i.isLt.trans_le (by decide : 3 ≤ 4))] at hh
    exact (congrArg (l * ·) hh).trans (mul_zero _)
  obtain ⟨a,ha⟩ := Mask.pack (S := D) (fun p ↦ l * A p) hZ
  have hsub : sub (Mask.mat D a) = fun i ↦ l • sub A i := by
    rw [ha];funext i j
    by_cases h : i < 3 <;> simp [sub,h]
  refine ⟨a,Set.mem_univ _,?_⟩
  funext j
  conv_rhs => rw [← inv_mul_cancel_left₀ (pow_ne_zero 2 hn) (x j),projected h hw hF hs hi]
  rw [image,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  obtain ⟨hc,hb⟩ := mem_box.mp (hw i)
  rw [hsub,pull_smul,hc,hl,smul_eq_mul,
    restrict_pull F (by decide : 3 ≤ 4) _ hb _ (box_mem (delta_mem (hw j))).2]
  exact mul_left_comm _ _ _
end HilbertModality.Rows.CubicPatch
