import HilbertModality.RowCount
import HilbertModality.RowJoin

/-! Independence in a family of homogeneous rows is an open condition. -/
noncomputable section
namespace HilbertModality.Rows
open Lex Module
variable {d n q t : ℕ} {ι κ : Type} [Fintype ι]

theorem full_open {f : (κ → ℂ) → ι → Row} (poly : ∀ i a, PolyOn id (fun x ↦ f x i a))
    (d : ℕ) : AlgebraicSet {x | Full d (f x)}ᶜ := by
  let e := (Fintype.equivFin ι).symm
  let r := Fintype.card ι
  let g : (ι → ℂ) ≃ₗ[ℂ] Vec r := LinearEquiv.funCongrLeft ℂ ℂ e
  let u := fun x (a : {w : W // w.card = d}) (i : Fin r) ↦ f x (e i) a.val
  have hu (i j) : PolyOn id (fun x ↦ u x i j) := poly _ _
  have he (x) : Submodule.span ℂ (Set.range (u x)) =
      (Submodule.span ℂ ((fun a j ↦ f x j a) '' {a : W | a.card = d})).map g.toLinearMap := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,⟨a.val,a.property,rfl⟩,rfl⟩
    rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  convert LawSpace.algebraic_rank_lt hu r using 1
  ext x
  rw [Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_setOf_eq,he,LinearEquiv.finrank_map_eq]
  let A := Submodule.span ℂ ((fun a j ↦ f x j a) '' {a : W | a.card = d})
  have hr : finrank ℂ (ι → ℂ) = r := finrank_pi _
  change A ≠ ⊤ ↔ finrank ℂ A < r
  rw [← hr]
  exact ⟨Submodule.finrank_lt,fun hh e ↦ by rw [e,finrank_top] at hh;exact lt_irrefl _ hh⟩

abbrev Box (n d : ℕ) := ↥(box n d)
abbrev Coeff (n d t : ℕ) := Fin t × Box n d → ℂ

def free (x : Coeff n d t) (i : Fin t) : Row := fun a ↦
  if h : a ∈ box n d then x (i,⟨a,h⟩) else 0

theorem free_at (x : Coeff n d t) (i : Fin t) (a : Box n d) :
    free x i a.val = x (i,a) := dif_pos a.property

theorem free_hom (x : Coeff n d t) (i : Fin t) :
    Supported d (free x i) ∧ Bounded n (free x i) :=
  ⟨fun _ h ↦ dif_neg fun he ↦ h (mem_box.mp he).1,fun _ h ↦ dif_neg fun he ↦ h (mem_box.mp he).2⟩

theorem free_poly (i : Fin t) (a : W) : PolyOn id (fun x : Coeff n d t ↦ free x i a) := by
  by_cases h : a ∈ box n d
  · exact (PolyOn.coord (id : Coeff n d t → Coeff n d t) (i,⟨a,h⟩)).congr
      (fun z ↦ (free_at z i ⟨a,h⟩).symm)
  simp only [free,dif_neg h];exact PolyOn.const id _

theorem box_count (n d : ℕ) : Fintype.card (Box n d) = monomialCount n d := by
  rw [Fintype.card_coe,box_card,Nat.multichoose_eq];rfl

theorem axis_box {i : ℕ} (d : ℕ) (hi : i < n) : pure i d ∈ box n d := by
  rw [mem_box,pure_card]
  exact ⟨rfl,fun _ h ↦ (Multiset.mem_replicate.mp h).2 ▸ hi⟩

end HilbertModality.Rows

/-! Vary unrestricted rows alongside fixed powers of coordinate points. -/
namespace HilbertModality.Rows
open Lex
variable {n d q t : ℕ}

theorem outside (s : Finset W) (h : s.card + t ≤ monomialCount n d) :
    ∃ a : Fin t → W, Function.Injective a ∧ ∀ i, a i ∈ box n d ∧ a i ∉ s := by
  have ht : Fintype.card (Fin t) ≤ Fintype.card ↥(box n d \ s) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    apply le_trans _ (Finset.le_card_sdiff s _)
    rw [box_card,Nat.multichoose_eq]
    unfold monomialCount at h
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le ht
  exact ⟨fun i ↦ (a i).val,fun _ _ he ↦ a.injective (Subtype.ext he),
    fun i ↦ Finset.mem_sdiff.mp (a i).property⟩

def pureSet (q d : ℕ) := (Finset.range q).image fun i ↦ pure i d

theorem pure_bound : (pureSet q d).card ≤ q :=
  Finset.card_image_le.trans_eq (Finset.card_range q)

theorem pure_mem {i : ℕ} (hi : i < q) : pure i d ∈ pureSet q d :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

namespace Vary

def family (q : ℕ) (x : Coeff n d t) : Fin q ⊕ Fin t → Row :=
  Sum.elim (fun i ↦ point (axis i.val) d) (free x)

def good (n d q t : ℕ) := {x : Coeff n d t | Full d (family q x)}

theorem bound (hq : q ≤ n) (x : Coeff n d t) (j : Fin q ⊕ Fin t) :
    Supported d (family q x j) ∧ Bounded n (family q x j) := by
  rcases j with j|j
  · change Supported d (point (axis j.val) d) ∧ Bounded n (point (axis j.val) d)
    rw [point_axis]
    exact box_mem (delta_mem (axis_box d (j.isLt.trans_le hq)))
  exact free_hom x j

theorem nonempty (hd : 0 < d) (ht : q+t ≤ monomialCount n d) : (good n d q t).Nonempty := by
  obtain ⟨a,ha,he⟩ := outside (pureSet q d) (n := n) (d := d) (t := t)
    ((Nat.add_le_add_right pure_bound t).trans ht)
  let x : Coeff n d t := fun p ↦ delta (a p.1) p.2.val
  have hf (i : Fin t) : free x i = delta (a i) := by
    funext b
    by_cases h : b ∈ box n d
    · exact dif_pos h
    exact (dif_neg h).trans (if_neg (show b ≠ a i from fun h' ↦ h (h' ▸ (he i).1))).symm
  let w : Fin q ⊕ Fin t → W := Sum.elim (fun i ↦ pure i.val d) a
  have hneq (i : Fin q) (j : Fin t) : a j ≠ pure i.val d :=
    fun hh ↦ (he j).2 (hh ▸ pure_mem i.isLt)
  have hw : Function.Injective w := by
    rintro (i|i) (j|j) hh
    · exact congrArg Sum.inl (Fin.ext (not_ne_iff.mp fun h ↦ pure_ne hd h hh))
    · exact (hneq i j hh.symm).elim
    · exact (hneq j i hh).elim
    exact congrArg Sum.inr (ha hh)
  refine ⟨x,full_pivots w ?_ ?_⟩
  · rintro (i|i)
    · exact pure_card _ _
    exact (mem_box.mp (he i).1).1
  intro i j
  have hj : family q x j = delta (w j) := by
    rcases j with j|j
    · exact point_axis _ _
    exact hf j
  simp only [hj,delta,hw.eq_iff]

theorem dim (hd : 0 < d) (ht : q+t ≤ monomialCount n d) :
    affineDim (good n d q t) = natDim (t * monomialCount n d) := by
  have hp (i) (a : W) : PolyOn id (fun x : Coeff n d t ↦ family q x i a) := by
    rcases i with i|i
    · exact PolyOn.const id _
    exact free_poly _ _
  rw [good,Quad.dim_of_algebraic_compl (full_open hp d) (nonempty hd ht),Fintype.card_prod,
    Fintype.card_fin,box_count]

end Vary
end HilbertModality.Rows
