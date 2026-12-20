import HilbertModality.CubicPatchBounds
import HilbertModality.AdjacentChanges
import HilbertModality.AxisCount

/-! Corrections to the three missing mixed products when all ternary cubics survive. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r n d : ℕ}

section
open Lex

namespace Grid
variable [Fintype ι] {a : ι → W} {w : κ → W}

def row (a : ι → W) (x : ι × κ → ℂ) (j : κ) := mix a (fun i ↦ x (i,j))

theorem bound (ha : ∀ i, a i ∈ box n d) (x : ι × κ → ℂ) (j) :
    InBox n d (row a x j) :=
  ⟨(mix_box _ ha).1,(mix_box _ ha).2⟩

theorem poly (a : ι → W) (j : κ) (p : W) :
    PolyOn id (fun x : ι × κ → ℂ ↦ row a x j p) := by
  simp only [row,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact PolyOn.sum (f := fun (x : ι × κ → ℂ) i ↦ x (i,j) * delta (a i) p)
    (fun _ ↦ (PolyOn.coord _ _).mul (PolyOn.const _ _))

variable [Fintype κ]

theorem read (ha : Function.Injective a) (hw : Function.Injective w)
    (x : ι × κ → ℂ) (i : ι) (j : κ) :
    ∑ l, row a x l (a i) * delta (w j) (w l) = x (i,j) := by
  classical
  simp [row,mix_at ha,delta,hw.eq_iff]

def sys (H : HF) (a : ι → W) (w : κ → W) (x : ι × κ → ℂ) :=
  changed (initialRows H) w (row a x)

theorem family (ha : Admissible H) (hn : embDim H = n) (hl : 1 ≤ lastDegree H)
    (a : ι → W) (w : κ → W)
    (hc : ∀ x, Bend H (initialRows H) d r w (row a x)) :
    Motion.Family H Set.univ (sys H a w) n := by
  exact Bend.family (initialRows.valid ha) constructible_univ
    (initialRows.first hl hn) (fun x _ ↦ hc x) (poly a)

end Grid

end

namespace CubicPatch
open Lex Grid

abbrev Index := Fin 3 × Box 3 3
def input (i : Fin 3) := 3 ::ₘ {i.val}

theorem input_inj : Function.Injective input := by
  intro i j h
  exact Fin.ext (by simpa [input] using h)

theorem input_mem (i) : input i ∈ box 4 2 := by
  have := i.isLt
  simp [mem_box,input,fits,show i.val < 4 by omega]

abbrev output (w : Box 3 3) := w.val

theorem lifted (i : Box 3 3) : i.val ∈ box 4 3 := by
  obtain ⟨hh,hf⟩ := mem_box.mp i.property
  exact mem_box.mpr ⟨hh,fun j hj ↦ (hf _ hj).trans (by decide)⟩

section
variable (h : TopShape H)
include h

theorem shaped (x : Index → ℂ) :
    Bend H (initialRows H) 2 3 output (row input x) :=
  top_edit (n := 4) h.adm le_rfl h.len.symm (by decide)
    (by change 4 ≤ embDim H;rw [h.first])
    (fun i ↦ (mem_box.mp i.property).1) (Grid.bound input_mem x)

theorem lost (ha : coeff H 2 = 6) (i : Fin 3)
    (p) (hp : p ∈ initialRows H 2) : p (input i) = 0 := by
  rw [initialRows.at_level (by rw [h.len];decide : 2 ≤ lastDegree H)] at hp
  refine lex_miss hp ?_
  rw [ha,show (6 : ℕ) = monomialCount 3 2 from rfl,seg_full (by decide)]
  exact fun h ↦ lt_irrefl _ ((mem_box.mp h).2 3 (by simp [input]))

theorem probe (hb : coeff H 3 = 10) (j : Box 3 3) : delta j.val ∈ initialRows H 3 := by
  rw [initialRows.at_level h.len.ge]
  exact lex_cover (by decide : 0 < 3)
    (by rw [hb];exact le_rfl : monomialCount 3 3 ≤ coeff H 3) (delta_mem j.property)

end

def moves (y : Index → ℂ) (v : Motion.Quadratic 4) (j : Index) :=
  y j + ∑ z : Box 4 2, v z * delta j.2.val (j.1.val ::ₘ z.val)

theorem moves_poly (y : Index → ℂ) (j : Index) : PolyOn id (fun v ↦ moves y v j) :=
  (PolyOn.const _ _).add
    (PolyOn.sum (f := fun (v : Motion.Quadratic 4) z ↦ v z * delta j.2.val (j.1.val ::ₘ z.val))
      (fun _ ↦ (PolyOn.coord _ _).mul (PolyOn.const _ _)))

theorem covered (h : TopShape H) (ha : coeff H 2 = 6) (hb : coeff H 3 = 10)
    {x y : Index → ℂ}
    {B : Model H (sys H input output x)} {C : Model H (sys H input output y)}
    {u : Arrow B C} {A : Subst 4} (hu : u.Has A) (hf : Motion.Fix A 4) :
    x ∈ moves y '' Set.univ := by
  obtain ⟨D,hD⟩ := Motion.expand hu 4
  refine ⟨D 3,Set.mem_univ _,?_⟩
  funext ⟨i,j⟩
  have he := (shaped h x).pair_change (shaped h y) hu hf le_rfl hD
    (probe h hb j) (box_mem (delta_mem (lifted j))).2 (fun z ↦ (mem_box.mp (lifted z)).2)
    (fun z ↦ (Grid.bound input_mem y z).bound) (by decide : 3 < 4)
    (i.isLt.trans (by decide)) (lost h ha i)
  have hz (z : Box 4 2) : delta j.val (3 ::ₘ z.val) = 0 :=
    (box_mem (delta_mem j.property)).2 _ fun hl ↦ lt_irrefl _ (hl _ (Multiset.mem_cons_self _ _))
  have hi : Function.Injective output := Subtype.val_injective
  change ∑ l, row input x l (input i) * delta (output j) (output l) =
    (∑ l, row input y l (input i) * delta (output j) (output l)) + _ + _ at he
  rw [Grid.read input_inj hi,Grid.read input_inj hi] at he
  simpa only [moves,hz,mul_zero,Finset.sum_const_zero,add_zero] using he.symm

theorem six (h : TopShape H) (ha : coeff H 2 = 6) (hb : coeff H 3 = 10) :
    ModalityAtLeast H 2 := by
  have f := Grid.family h.adm h.first (by rw [h.len];decide) _ _ (shaped h)
  refine Motion.free f (le_refl 4) (k := 10) ?_ (fun _ _ _ _ _ _ _ ↦ Motion.whole _) ?_
  · rw [Extra.univ_dim,Fintype.card_prod,Fintype.card_fin,box_count,natDim_le_natDim]
    decide
  intro y
  refine ⟨moves y '' Set.univ,(affineDim_polynomial_image _ (moves_poly y)).trans_eq ?_,
    fun x B C u _ hu hf ↦ covered h ha hb hu hf⟩
  rw [Extra.univ_dim,box_count]
  rfl
end CubicPatch
end HilbertModality.Rows
