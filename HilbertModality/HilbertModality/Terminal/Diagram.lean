import HilbertModality.Terminal.Formula
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Interval.Set.OrderIso

section TerminalOneTopology

/-!
# The topology in terminal modality one

Every infinite subset is dense. The proper closed sets are exactly
the finite lower sets. Constructible subsets are finite or cofinite.
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
include h hp

theorem one_dense (hi : S.Infinite) : Dense S := by
  obtain ⟨j,hj⟩ := Moduli.infinite_stratum hi
  have hc := Moduli.positive_excess hj Set.inter_subset_right
  have hb := hc.trans (lawDim_mono (Moduli.laws_mono Set.inter_subset_right))
  rw [Moduli.laws_stratum] at hb
  have he : r * lastSize H + 1 - embDim H ^ 2 = 1 := by omega
  have hn : 0 < embDim H ^ 2 := pow_pos h.letters_pos _
  rw [← he,h.unique_stratum hp.ge] at hb
  have hl := hc.trans (lawDim_mono (Moduli.laws_mono Set.inter_subset_left))
  rw [dense_iff_closure_eq,← Set.univ_subset_iff,dense_in_iff (Set.subset_univ _)
    h.irreducible_classes]
  apply add_natDim_injective (offset H)
  change familyDimension S + _ = familyDimension (Set.univ : Set (Classes H)) + _
  rw [← family_shift,← family_shift]
  apply le_antisymm (lawDim_mono (Moduli.laws_mono (Set.subset_univ _)))
  rwa [family_shift,h.total_dimension,← natDim_add,
    show r * lastSize H + offset H = j+1 by omega]

theorem one_constructible (hc : Moduli.Constructible S) :
    S.Finite ∨ Sᶜ.Finite := by
  rcases S.finite_or_infinite with hi|hi
  · exact .inl hi
  right
  by_contra hh
  obtain ⟨_,hx,hx'⟩ := hc.meets_dense h.irreducible_classes (Set.subset_univ _)
    (Set.univ_subset_iff.mpr (h.one_dense hp hi).closure_eq)
    (Set.subset_univ Sᶜ) (Set.univ_subset_iff.mpr (h.one_dense hp hh).closure_eq)
  exact hx' hx

theorem one_closed (S : Set (Classes H)) :
    IsClosed S ↔ S = Set.univ ∨ (S.Finite ∧ IsLowerSet S) := by
  refine ⟨fun hc ↦ ?_,?_⟩
  · rcases S.finite_or_infinite with hi|hi
    · exact .inr ⟨hi,(Presentation.closed_iff_lower hi).mp
        ((Moduli.quotient_ideals _).isClosed_preimage.mpr hc)⟩
    exact .inl (hc.closure_eq.symm.trans (h.one_dense hp hi).closure_eq)
  rintro (rfl|⟨hs,hl⟩)
  · exact isClosed_univ
  exact (Moduli.quotient_ideals _).isClosed_preimage.mp
    ((Presentation.closed_iff_lower hs).mpr hl)

end TerminalGeometry.Terminal.Shape

end

end TerminalOneTopology

section CofiniteDiagram

/-!
# A repeated maximal vertex and the finite exceptional diagram

The definitions use only the order. A vertex lies in the common
lower set if infinitely many vertices lie strictly above it.
-/
noncomputable section
namespace TerminalGeometry.CofiniteDiagram

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
variable {a b : P}

def common (P : Type*) [PartialOrder P] : Set P := {b | (Set.Ioi b).Infinite}

def typical (P : Type*) [PartialOrder P] : Set P :=
  {a | IsMax a ∧ Set.Iio a = common P}

def exceptional (P : Type*) [PartialOrder P] : Set P := (typical P)ᶜ

theorem common_lower (P : Type*) [PartialOrder P] : IsLowerSet (common P) :=
  fun _ _ h hi ↦ Set.Infinite.mono (Set.Ioi_subset_Ioi h) hi

theorem exceptional_lower (P : Type*) [PartialOrder P] : IsLowerSet (exceptional P) := by
  intro x y h hy hx
  exact hy ((le_antisymm h (hx.1 h)) ▸ hx)

theorem common_subset (P : Type*) [PartialOrder P] : common P ⊆ exceptional P := by
  intro x hx ht
  obtain ⟨y,hy⟩ := Set.Infinite.nonempty hx
  exact isMax_iff_forall_not_lt.mp ht.1 y hy

theorem common_iff (ha : a ∈ typical P) : b < a ↔ b ∈ common P := by
  rw [← ha.2]
  exact Iff.rfl

theorem cover_iff (ha : a ∈ typical P) :
    Arrow a b ↔ b ∈ common P ∧ ∀ c ∈ common P, ¬ b < c := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨(common_iff ha).mp h,fun c hc hbc ↦ h' hbc ((common_iff ha).mpr hc)⟩
  rintro ⟨h,h'⟩
  exact ⟨(common_iff ha).mpr h,fun _ hbc hca ↦ h' _ ((common_iff ha).mp hca) hbc⟩

theorem no_above (ha : a ∈ typical P) (b : P) : ¬ a < b :=
  isMax_iff_forall_not_lt.mp ha.1 b

theorem finite_exceptions {F : Set P} (hf : F.Finite) (ht : ∀ a ∉ F, IsMax a)
    (hc : ∀ b : P, (Set.Ioi b).Finite ∨ ((Set.Ioi b)ᶜ).Finite) :
    (exceptional P).Finite := by
  classical
  let E := fun b : P ↦ if (Set.Ioi b).Finite then Set.Ioi b else (Set.Ioi b)ᶜ
  have he (b : P) : (E b).Finite := by
    unfold E
    split
    · assumption
    exact (hc b).resolve_left (by assumption)
  apply (hf.union (hf.biUnion (fun b _ ↦ he b))).subset
  intro a ha
  by_contra hh
  have hx := ht a (fun h ↦ hh (.inl h))
  apply ha
  refine ⟨hx,Set.ext fun b ↦ ?_⟩
  have hb (hl : b < a) : b ∈ F :=
    by_contra fun hn ↦ isMax_iff_forall_not_lt.mp (ht b hn) a hl
  constructor
  · intro hl hs
    apply hh
    refine .inr (Set.mem_iUnion₂.mpr ⟨b,hb hl,?_⟩)
    rwa [show E b = _ from if_pos hs]
  intro hi
  by_contra hl
  obtain ⟨y,hy⟩ := Set.Infinite.nonempty hi
  have hb' : b ∈ F := by_contra fun hn ↦ isMax_iff_forall_not_lt.mp (ht b hn) y hy
  apply hh
  refine .inr (Set.mem_iUnion₂.mpr ⟨b,hb',?_⟩)
  rwa [show E b = _ from if_neg hi]

end TerminalGeometry.CofiniteDiagram

end

end CofiniteDiagram

section TerminalOneDiagram

/-!
# The finite remainder and the common lower set in terminal modality one
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.CofiniteDiagram
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
include h hp

theorem finite_exceptional : (exceptional (Classes H)).Finite := by
  apply finite_exceptions (h.smaller_finite hp)
  · exact fun _ ha ↦ topLevel_maximal (not_not.mp ha)
  exact fun b ↦ h.one_constructible hp (Moduli.constructible_above b)

theorem finite_common : (CofiniteDiagram.common (Classes H)).Finite :=
  (h.finite_exceptional hp).subset (common_subset _)

theorem open_typical : IsOpen (typical (Classes H)) := by
  rw [← isClosed_compl_iff,h.one_closed hp]
  exact .inr ⟨h.finite_exceptional hp,exceptional_lower _⟩

theorem typical_card : Nonempty (↥(typical (Classes H)) ≃ ℂ) := by
  letI : Infinite (Classes H) := not_finite_iff_infinite.mp (fun hf ↦ hp.not_lt
    (h.finite_iff.mp hf))
  have hi := (h.finite_exceptional hp).infinite_compl
  have hc := (Moduli.constructible_classes H).diff
    (Moduli.constructible_closed (h.open_typical hp).isClosed_compl)
  simp only [exceptional,compl_compl] at hi
  simp at hc
  exact hc.continuum hi

theorem one_order_continuous {K : HF} {s : ℕ} (g : Shape K s)
    (hg : s * lastSize K = embDim K ^ 2) (e : Classes H ≃o Classes K) :
    Continuous e := by
  rw [continuous_iff_isClosed]
  intro T hT
  rw [g.one_closed hg] at hT
  rw [h.one_closed hp]
  rcases hT with rfl|⟨hf,hl⟩
  · exact .inl Set.preimage_univ
  exact .inr ⟨hf.preimage e.injective.injOn,fun _ _ h h' ↦ hl (e.monotone h) h'⟩

def one_homeomorph {K : HF} {s : ℕ} (g : Shape K s)
    (hg : s * lastSize K = embDim K ^ 2) (e : Classes H ≃o Classes K) :
    Classes H ≃ₜ Classes K where
  toEquiv := e.toEquiv
  continuous_toFun := h.one_order_continuous hp g hg e
  continuous_invFun := g.one_order_continuous hg h hp e.symm

end TerminalGeometry.Terminal.Shape

end

end TerminalOneDiagram

section MarkedDiagramIso

/-!
# Isomorphisms of a poset with a repeated maximal vertex

Restriction remembers exactly an arbitrary bijection of typical vertices and
an isomorphism of the exceptional subposets preserving the common lower set.
-/
noncomputable section
namespace TerminalGeometry.CofiniteDiagram

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
variable {a b : P}

theorem common_map (e : P ≃o Q) (a : P) : e a ∈ common Q ↔ a ∈ common P := by
  change (Set.Ioi (e a)).Infinite ↔ _
  rw [← e.image_Ioi]
  exact Set.infinite_image_iff e.injective.injOn

theorem typical_map (e : P ≃o Q) (a : P) : e a ∈ typical Q ↔ a ∈ typical P := by
  change IsMax (e a) ∧ Set.Iio (e a) = common Q ↔ IsMax a ∧ Set.Iio a = common P
  rw [e.isMax_apply]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun b ↦ ?_,fun h ↦ Set.ext fun b ↦ ?_⟩
  · rw [← common_map e,← h]
    exact e.lt_iff_lt.symm
  obtain ⟨b,rfl⟩ := e.surjective b
  rw [common_map,← h]
  exact e.lt_iff_lt

/-- Isomorphisms of the marked exceptional subposets. -/
def Marked (P Q : Type*) [PartialOrder P] [PartialOrder Q] :=
  {e : exceptional P ≃o exceptional Q // ∀ x, x.val ∈ common P ↔ (e x).val ∈ common Q}

def restrict (e : P ≃o Q) : (typical P ≃ typical Q) × Marked P Q :=
  (Equiv.subtypeEquiv e.toEquiv (fun x ↦ (typical_map e x).symm),
    ⟨{ toEquiv := Equiv.subtypeEquiv e.toEquiv (fun x ↦ (typical_map e x).symm.not)
       map_rel_iff' := by
         intro a b
         exact e.le_iff_le (x := a.val) (y := b.val) },
     fun x ↦ (common_map e x.val).symm⟩)

variable (t : typical P ≃ typical Q) (f : Marked P Q)

private def glue : P ≃ Q := by
  classical
  exact (Equiv.sumCompl (· ∈ typical P)).symm.trans
    ((Equiv.sumCongr t f.val.toEquiv).trans (Equiv.sumCompl (· ∈ typical Q)))

private theorem glue_typical (ha : a ∈ typical P) :
    glue t f a = (t ⟨a,ha⟩).val := by
  classical
  have he : (Equiv.sumCompl (· ∈ typical P)).symm a = .inl ⟨a,ha⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [glue,Equiv.trans_apply,he]
  rfl

private theorem glue_exceptional (ha : a ∈ exceptional P) :
    glue t f a = (f.val ⟨a,ha⟩).val := by
  classical
  have he : (Equiv.sumCompl (· ∈ typical P)).symm a = .inr ⟨a,ha⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [glue,Equiv.trans_apply,he]
  rfl

private theorem glue_lt : glue t f a < glue t f b ↔ a < b := by
  by_cases ha : a ∈ typical P
  · rw [glue_typical t f ha]
    exact iff_of_false (no_above (t ⟨a,ha⟩).property _) (no_above ha b)
  rw [glue_exceptional t f ha]
  by_cases hb : b ∈ typical P
  · rw [glue_typical t f hb,common_iff (t ⟨b,hb⟩).property,common_iff hb]
    exact (f.property ⟨a,ha⟩).symm
  rw [glue_exceptional t f hb]
  exact f.val.lt_iff_lt (x := ⟨a,ha⟩) (y := ⟨b,hb⟩)

def extend : P ≃o Q where
  toEquiv := glue t f
  map_rel_iff' := by
    intro a b
    rw [le_iff_lt_or_eq,glue_lt,(glue t f).injective.eq_iff,le_iff_lt_or_eq]

theorem extend_typical (ha : a ∈ typical P) :
    extend t f a = (t ⟨a,ha⟩).val := glue_typical t f ha

theorem extend_exceptional (ha : a ∈ exceptional P) :
    extend t f a = (f.val ⟨a,ha⟩).val := glue_exceptional t f ha

/-- Classification of all isomorphisms, including all automorphisms. -/
def allIsos : (P ≃o Q) ≃ (typical P ≃ typical Q) × Marked P Q where
  toFun := restrict
  invFun d := extend d.1 d.2
  left_inv e := by
    ext a
    by_cases ha : a ∈ typical P
    · exact extend_typical _ _ ha
    exact extend_exceptional _ _ ha
  right_inv d := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext a
      exact extend_typical _ _ a.property
    ext a
    exact extend_exceptional _ _ a.property

theorem classification (g : typical P ≃ typical Q) :
    Nonempty (P ≃o Q) ↔ Nonempty (Marked P Q) :=
  ⟨fun ⟨e⟩ ↦ ⟨(restrict e).2⟩,fun ⟨f⟩ ↦ ⟨extend g f⟩⟩

end TerminalGeometry.CofiniteDiagram

end

end MarkedDiagramIso

section TerminalOneIsos

/-!
# Classification by finite marked diagrams in terminal modality one
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.CofiniteDiagram
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {K : HF} {s : ℕ} (g : Shape K s) (hg : s * lastSize K = embDim K ^ 2)
include h hp

theorem one_card : Nonempty (Classes H ≃ ℂ) := by
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun hf ↦ hp.not_lt (h.finite_iff.mp hf)
  obtain ⟨e⟩ := (Moduli.constructible_classes H).continuum Set.infinite_univ
  exact ⟨(Equiv.Set.univ _).symm.trans e⟩

include g hg in
theorem one_classification : Nonempty (Classes H ≃o Classes K) ↔
    Nonempty (CofiniteDiagram.Marked (Classes H) (Classes K)) := by
  obtain ⟨e⟩ := h.typical_card hp
  obtain ⟨f⟩ := g.typical_card hg
  exact CofiniteDiagram.classification (e.trans f.symm)

omit h hp in
def fromHomeomorph (e : Classes H ≃ₜ Classes K) : Classes H ≃o Classes K where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change e x ≤ e y ↔ x ≤ y
    rw [← Moduli.specializes_iff,← Moduli.specializes_iff]
    exact ⟨fun t ↦ by simpa using t.map e.symm.continuous,
      fun t ↦ t.map e.continuous⟩

def one_equiv : (Classes H ≃ₜ Classes K) ≃ (Classes H ≃o Classes K) where
  toFun := fromHomeomorph
  invFun := h.one_homeomorph hp g hg
  left_inv _ := rfl
  right_inv _ := rfl

open Cardinal

theorem one_isos (e : Classes H ≃o Classes K) :
    #(Classes H ≃o Classes K) = 2 ^ Cardinal.lift.{1} #ℂ := by
  obtain ⟨q⟩ := h.one_card hp
  obtain ⟨t⟩ := h.typical_card hp
  haveI : Infinite (Classes H) := q.infinite_iff.mpr inferInstance
  have hc := Cardinal.mk_congr_lift q
  rw [Cardinal.lift_id'] at hc
  rw [← hc,← mk_perm_eq_two_power]
  let u := q.trans t.symm
  let v := u.trans (CofiniteDiagram.restrict e).1
  refine le_antisymm ?_ ?_
  · refine mk_le_of_injective (f := fun f : Classes H ≃o Classes K ↦
      (f.trans e.symm).toEquiv) ?_
    intro f g he
    ext x
    exact e.symm.injective (Equiv.congr_fun he x)
  let toIso := fun f : Equiv.Perm (Classes H) ↦ CofiniteDiagram.allIsos.symm
    (u.symm.trans (f.trans v),(CofiniteDiagram.restrict e).2)
  refine mk_le_of_injective (f := toIso) ?_
  intro f g he
  have hm := congrArg Prod.fst (CofiniteDiagram.allIsos.symm.injective he)
  ext x
  have he' := Equiv.congr_fun hm (u x)
  apply v.injective
  simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using he'

include g hg in
theorem one_homeomorphisms (e : Classes H ≃ₜ Classes K) :
    #(Classes H ≃ₜ Classes K) = 2 ^ Cardinal.lift.{1} #ℂ := by
  rw [mk_congr (h.one_equiv hp g hg), h.one_isos hp (fromHomeomorph e)]

end TerminalGeometry.Terminal.Shape

end

end TerminalOneIsos

section TerminalShifts

/-!
# Explicit dimension shifts for duality at the last graded piece

All statements use the same Paired hypothesis as the order and
modality comparisons. No finiteness of the class space is assumed.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

include h

theorem radical_sum :
    radicalDim H + lastSize K = radicalDim K + lastSize H := by
  have ht := same_ranks h.letters h.degree 1
  rw [h.left.ranks 1 le_rfl (by have := h.left.degree; omega),
      h.right.ranks 1 le_rfl (by have := h.right.degree; omega)] at ht
  simpa only [radicalDim,List.drop_one] using ht

theorem radical_le (hle : lastSize H ≤ lastSize K) : radicalDim H ≤ radicalDim K := by
  have := h.radical_sum
  omega

theorem radical_sub : radicalDim K-radicalDim H = lastSize K-lastSize H := by
  have := h.radical_sum
  omega

theorem comparisons (hle : lastSize H ≤ lastSize K) {a : Classes H} {b : Classes K}
    (he : fiberDimension b = fiberDimension a) :
    derivations b = derivations a + embDim H * (lastSize K-lastSize H) ∧
    orbitDimension b = orbitDimension a + (lastSize K-lastSize H) *
      (radicalDim H+radicalDim K-embDim H) := by
  rw [← h.radical_sub]
  exact shifts h.letters (h.radical_le hle) he

theorem dual_shifts (hle : lastSize H ≤ lastSize K) (a : Classes H) :
    derivations (h.dual a) = derivations a + embDim H * (lastSize K-lastSize H) ∧
    orbitDimension (h.dual a) = orbitDimension a + (lastSize K-lastSize H) *
      (radicalDim H+radicalDim K-embDim H) :=
  h.comparisons hle (h.fiber_eq a)

theorem family_shifts (hle : lastSize H ≤ lastSize K) (S : Set (Classes H)) :
    lawDim (laws (h.dual '' S)) = lawDim (laws S) +
      natDim ((lastSize K-lastSize H)*(radicalDim H+radicalDim K-embDim H)) := by
  rw [← h.radical_sub]
  exact family_gap h.letters (h.radical_le hle) (h.family_eq S)

end TerminalGeometry.Terminal.Paired

end

end TerminalShifts

section TerminalEntries

/-!
# Recovering a paired Hilbert function from one size

The constant rank defect determines all the tail sums. Hence
the last entry and the radical dimension detect a self-pair.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

include h

theorem emb_positive : 0 < embDim H := h.left.letters_pos

theorem length_eq : H.length = K.length := by
  have he := h.degree
  have ht := h.left.degree
  unfold lastDegree at he ht
  omega

theorem entries_iff : H = K ↔ lastSize H = lastSize K := by
  refine ⟨fun he ↦ congrArg lastSize he,fun he ↦ ?_⟩
  exact h.left.profile_eq.trans (by rw [h.letters,h.degree,he]; exact h.right.profile_eq.symm)

theorem radical_iff : H = K ↔ radicalDim H = radicalDim K := by
  have := h.radical_sum
  rw [h.entries_iff]
  omega

end TerminalGeometry.Terminal.Paired

end

end TerminalEntries

section TerminalMinima

/-!
# Minimal numerical labels separate the two members of a terminal pair

The minimum is intrinsic to the set of values, with no prescribed
bijection of the underlying sets of classes.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def least {α : Type*} (f : α → ℕ) := sInf (Set.range f)

private theorem least_shift {α β : Type*} (w : Nonempty α) (t : α ≃ β)
    (f : α → ℕ) (g : β → ℕ) (m : ℕ) (hm : ∀ a, g (t a) = f a + m) :
    least g = least f + m := by
  haveI : Nonempty β := w.map t
  obtain ⟨x,hx⟩ := Nat.sInf_mem (Set.range_nonempty f)
  obtain ⟨b,hb⟩ := Nat.sInf_mem (Set.range_nonempty g)
  obtain ⟨y,rfl⟩ := t.surjective b
  apply le_antisymm
  · exact Nat.sInf_le ⟨t x,(hm x).trans (congrArg (· + m) hx)⟩
  exact (Nat.add_le_add_right (Nat.sInf_le (s := Set.range f) ⟨y,rfl⟩) m).trans_eq
    ((hm y).symm.trans hb)

def leastAut (H : HF) := least (fun a : Classes H ↦ derivations a)

def leastOrbit (H : HF) := least (fun a : Classes H ↦ orbitDimension a)

include h

theorem minima (hle : lastSize H ≤ lastSize K) :
    leastAut K = leastAut H + embDim H * (lastSize K-lastSize H) ∧
    leastOrbit K = leastOrbit H + (lastSize K-lastSize H) *
      (radicalDim H+radicalDim K-embDim H) := by
  have hx : Nonempty (Classes H) := h.left.exists_space.map classOf
  exact ⟨least_shift hx h.dualEquiv _ _ _ (fun a ↦ (h.dual_shifts hle a).1),
    least_shift hx h.dualEquiv _ _ _ (fun a ↦ (h.dual_shifts hle a).2)⟩

theorem strict_minima (hlt : lastSize H < lastSize K) :
    leastAut H < leastAut K ∧ leastOrbit H < leastOrbit K := by
  obtain ⟨ha,ho⟩ := h.minima hlt.le
  have hn := h.emb_positive
  have hd := h.radical_le hlt.le
  have h₁ := emb_le_rad H
  have h₂ : 0 < lastSize K-lastSize H := by omega
  have h₃ : 0 < radicalDim H+radicalDim K-embDim H := by omega
  rw [ha,ho]
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos hn h₂),
    Nat.lt_add_of_pos_right (Nat.mul_pos h₂ h₃)⟩

theorem leastAut_eq : leastAut H = leastAut K ↔ H = K := by
  refine ⟨fun he ↦ ?_,congrArg leastAut⟩
  rcases lt_trichotomy (lastSize H) (lastSize K) with ht|ht|ht
  · exact ((h.strict_minima ht).1.ne he).elim
  · exact h.entries_iff.mpr ht
  exact ((h.flip.strict_minima ht).1.ne he.symm).elim

theorem leastOrbit_eq : leastOrbit H = leastOrbit K ↔ H = K := by
  refine ⟨fun he ↦ ?_,congrArg leastOrbit⟩
  rcases lt_trichotomy (lastSize H) (lastSize K) with ht|ht|ht
  · exact ((h.strict_minima ht).2.ne he).elim
  · exact h.entries_iff.mpr ht
  exact ((h.flip.strict_minima ht).2.ne he.symm).elim

theorem recognition :
    (∃ f : Classes H ≃ Classes K,
      (∀ a, derivations (f a) = derivations a) ∨
      (∀ a, orbitDimension (f a) = orbitDimension a)) ↔ H = K := by
  have hx : Nonempty (Classes H) := h.left.exists_space.map classOf
  constructor
  · rintro ⟨f,hf|hf⟩
    · exact h.leastAut_eq.mp (least_shift hx f derivations derivations 0 hf).symm
    · exact h.leastOrbit_eq.mp (least_shift hx f orbitDimension orbitDimension 0 hf).symm
  rintro rfl
  exact ⟨Equiv.refl _,Or.inl fun _ ↦ rfl⟩

end TerminalGeometry.Terminal.Paired

end

end TerminalMinima
