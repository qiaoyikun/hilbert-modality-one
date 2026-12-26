import HilbertModality.Terminal.FieldRanks
import Mathlib.Data.FinEnum
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Subfield

section IntegralTable

/-!
# Integer multiplication tables for radical laws

A sparse entry is a formal sum of integer multiples of named basis vectors.
The enumeration is part of the algorithm. The property of representing an
unmarked class allows an arbitrary change of radical coordinates.
-/

open HilbertModality
namespace TerminalGeometry

structure IntegralTable where
  rank : ℕ
  mul : Fin rank → Fin rank → List (ℤ × Fin rank)

namespace IntegralTable

variable {ι κ : Type} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

abbrev Entry (ι : Type) := List (ℤ × ι)

def atom (i : ι) : Entry ι := [(1, i)]

def term (z : ℤ) (i : ι) : Entry ι := if z = 0 then [] else [(z, i)]

def scale (z : ℤ) (u : Entry ι) : Entry ι :=
  if z = 0 then [] else u.map fun t ↦ (z * t.1, t.2)

def rename (f : ι → κ) (u : Entry ι) : Entry κ :=
  u.map fun t ↦ (t.1, f t.2)

noncomputable def eval (b : ι → V) (u : Entry ι) : V :=
  (u.map fun t ↦ (t.1 : ℂ) • b t.2).sum

@[simp] theorem eval_nil (b : ι → V) : eval b [] = 0 := rfl

@[simp] theorem eval_atom (b : ι → V) (i : ι) : eval b (atom i) = b i := by
  simp [eval, atom]

@[simp] theorem eval_term (b : ι → V) (z : ℤ) (i : ι) :
    eval b (term z i) = (z : ℂ) • b i := by
  by_cases h : z = 0 <;> simp [eval, term, h]

@[simp] theorem eval_append (b : ι → V) (u v : Entry ι) :
    eval b (u ++ v) = eval b u + eval b v := by
  simp [eval]

@[simp] theorem eval_scale (b : ι → V) (z : ℤ) (u : Entry ι) :
    eval b (scale z u) = (z : ℂ) • eval b u := by
  by_cases h : z = 0
  · simp [h, scale]
  simp [scale, h, eval, List.smul_sum, smul_smul, Function.comp_def]

@[simp] theorem eval_rename (b : κ → V) (f : ι → κ) (u : Entry ι) :
    eval b (rename f u) = eval (b ∘ f) u := by
  simp [eval, rename, Function.comp_def]

theorem map_eval (g : V →ₗ[ℂ] W) (b : ι → V) (u : Entry ι) :
    g (eval b u) = eval (g ∘ b) u := by
  simp [eval, map_list_sum, Function.comp_def]

/-- Convert a formula on named vectors to a numbered table. -/
def number [FinEnum ι] (m : ι → ι → Entry ι) : IntegralTable :=
  ⟨FinEnum.card ι, fun i j ↦
    rename FinEnum.equiv (m (FinEnum.equiv.symm i) (FinEnum.equiv.symm j))⟩

variable {H : HF} {T : IntegralTable} {a b : Classes H}

/-- One ordered basis simultaneously realizes all the entries. -/
def Represents (T : IntegralTable) (a : Classes H) : Prop :=
  ∃ B : Basis (Fin T.rank) ℂ (Vec (radicalDim H)),
    ∀ i j, (rep a).val (B i) (B j) = eval B (T.mul i j)

theorem Represents.rank_eq (h : T.Represents a) : T.rank = radicalDim H := by
  obtain ⟨B, _⟩ := h
  simpa [Vec] using (Module.finrank_eq_card_basis B).symm

/-- The same table works in the radical of the actual algebra. -/
theorem Represents.basis (h : T.Represents a) :
    ∃ B : Basis (Fin T.rank) ℂ (powerSpace a.out.val 1),
      ∀ i j, (B i).val * (B j).val = eval (fun k ↦ (B k).val) (T.mul i j) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨f, hf, he, hm⟩ := rep_models a
  rw [← he]
  refine ⟨B.map (LinearEquiv.ofInjective f hf), ?_⟩
  intro i j
  change f (B i) * f (B j) = eval (f ∘ B) _
  rw [← hm, hB, map_eval]

theorem number_represents [FinEnum ι] (m : ι → ι → Entry ι)
    (β : Locus H) (B : Basis ι ℂ (Vec (radicalDim H)))
    (h : ∀ i j, β.val (B i) (B j) = eval B (m i j)) :
    (number m).Represents (ofLaw β) := by
  obtain ⟨g, hg⟩ := rep_ofLaw_orbit β
  let C := B.map g
  let e : ι ≃ Fin (FinEnum.card ι) := FinEnum.equiv
  refine ⟨C.reindex e, ?_⟩
  intro i j
  change _ = eval (C.reindex e) (rename e (m (e.symm i) (e.symm j)))
  have he : (C.reindex e) ∘ e = g.toLinearMap ∘ B := by
    ext k : 1
    simp [C]
  simp only [eval_rename, he, Basis.reindex_apply, C, Basis.map_apply, ← hg, h]
  exact map_eval g.toLinearMap B _

theorem Represents.unique (ha : T.Represents a) (hb : T.Represents b) : a = b := by
  obtain ⟨B, hB⟩ := ha
  obtain ⟨C, hC⟩ := hb
  let g := B.equiv C (Equiv.refl _)
  have hg : g.toLinearMap ∘ B = ⇑C := by
    ext k : 1
    simp [g]
  have he : transport g (rep a).val = (rep b).val := by
    refine C.ext fun i ↦ C.ext fun j ↦ ?_
    have hs (k) : g.symm (C k) = B k := g.symm_apply_eq.mpr (by simp [g])
    rw [transport_apply, hs, hs, hB, hC]
    exact (map_eval g.toLinearMap B _).trans (by rw [hg])
  have ho := (ofLaw_eq_iff (rep a) (rep b)).mpr (he ▸ transport_mem g (rep a).val)
  simpa only [ofLaw_rep] using ho

end IntegralTable
end TerminalGeometry

end IntegralTable

section TableEntries

/-! # Collecting like terms and printing the upper triangle -/

open HilbertModality
namespace TerminalGeometry.IntegralTable

variable {ι : Type} [DecidableEq ι] {d : ℕ}

def coeff (k : ι) : Entry ι → ℤ
  | [] => 0
  | (z,i) :: u => (if i = k then z else 0) + coeff k u

theorem coeff_mem {k : ι} {u : Entry ι} (h : coeff k u ≠ 0) :
    k ∈ u.map Prod.snd := by
  induction u with
  | nil => exact (h rfl).elim
  | cons t u ih =>
    obtain ⟨z,i⟩ := t
    by_cases hi : i = k
    · simp [hi]
    exact List.mem_cons_of_mem _ (ih (by simpa [coeff, hi] using h))

theorem repr_eval (B : Basis ι ℂ (Vec d)) (k : ι) (u : Entry ι) :
    B.repr (eval B u) k = (coeff k u : ℂ) := by
  induction u with
  | nil => simp [coeff]
  | cons t u ih =>
    obtain ⟨z,i⟩ := t
    change B.repr ((z : ℂ) • B i + eval B u) k = _
    by_cases h : i = k <;> simp [coeff, Finsupp.single_apply, h, ih]

abbrev Item (d : ℕ) := Fin d × Fin d × Fin d × ℤ

def product (T : IntegralTable) (i j : Fin T.rank) : List (Item T.rank) :=
  let u := T.mul i j
  if i ≤ j then
    ((u.map Prod.snd).dedup.filter fun k ↦ coeff k u ≠ 0).map (fun k ↦ (i,j,k,coeff k u))
  else []

def entries (T : IntegralTable) : List (Item T.rank) :=
  (List.finRange T.rank).flatMap fun i ↦ (List.finRange T.rank).flatMap (T.product i)

variable {T : IntegralTable} {i j k p q : Fin T.rank} {z : ℤ}

theorem mem_product :
    (i,j,k,z) ∈ T.product p q ↔
      i = p ∧ j = q ∧ i ≤ j ∧ z = coeff k (T.mul i j) ∧ z ≠ 0 := by
  by_cases hp : p ≤ q
  · simp only [product, if_pos hp, List.mem_map, List.mem_filter, List.mem_dedup,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨l,⟨_,hl⟩, rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,hp,rfl,hl⟩
    · rintro ⟨rfl,rfl,_,rfl,hl⟩
      exact ⟨k,⟨(List.mem_map.mp (coeff_mem hl)),hl⟩,rfl,rfl,rfl,rfl⟩
  · simp [product, hp]
    rintro rfl rfl
    exact fun h ↦ (hp h).elim

theorem mem_entries :
    (i,j,k,z) ∈ T.entries ↔ i ≤ j ∧ z = coeff k (T.mul i j) ∧ z ≠ 0 := by
  simp [entries, mem_product]

theorem entries_nodup (T : IntegralTable) : T.entries.Nodup := by
  unfold entries
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ List.nodup_flatMap.mpr ⟨fun j _ ↦ ?_, ?_⟩, ?_⟩
  · simp only [product]
    split
    · exact List.Nodup.map (fun x y h ↦ congrArg (fun t : Item T.rank ↦ t.2.2.1) h)
        ((List.nodup_dedup _).filter _)
    · exact List.nodup_nil
  · refine (List.nodup_finRange _).imp fun {p q} hp ↦ List.disjoint_left.mpr ?_
    rintro ⟨a,b,c,z⟩ ha hb
    exact hp ((mem_product.mp ha).2.1.symm.trans (mem_product.mp hb).2.1)
  · refine (List.nodup_finRange _).imp fun {p q} hp ↦ List.disjoint_left.mpr ?_
    rintro ⟨a,b,c,z⟩ ha hb
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
    exact hp ((mem_product.mp hu).1.symm.trans (mem_product.mp hv).1)

theorem Represents.coordinates {H : HF} {a : Classes H} (h : T.Represents a) :
    ∃ B : Basis (Fin T.rank) ℂ (Vec (radicalDim H)), ∀ i j k z,
      (i,j,k,z) ∈ T.entries ↔ i ≤ j ∧ z ≠ 0 ∧
        B.repr ((rep a).val (B i) (B j)) k = (z : ℂ) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun i j k z ↦ ?_⟩
  rw [hB, repr_eval, mem_entries, Int.cast_inj]
  tauto

end TerminalGeometry.IntegralTable

end TableEntries

section SparseTable

/-! # Reading back the list of nonzero structure constants -/

open HilbertModality
namespace TerminalGeometry

/-- All values used for reconstruction are present in these two fields. -/
structure SparseTable where
  rank : ℕ
  entries : List (IntegralTable.Item rank)

def IntegralTable.sparse (T : IntegralTable) : SparseTable := ⟨T.rank,T.entries⟩

namespace SparseTable
open IntegralTable

def lookup (S : SparseTable) (i j k : Fin S.rank) : ℤ :=
  match S.entries.find? (fun t ↦ t.1 = i ∧ t.2.1 = j ∧ t.2.2.1 = k) with
  | none => 0
  | some t => t.2.2.2

def read (S : SparseTable) (i j k : Fin S.rank) : ℤ :=
  S.lookup (min i j) (max i j) k

def decode (S : SparseTable) : IntegralTable :=
  ⟨S.rank, fun i j ↦ (List.finRange S.rank).map fun k ↦ (S.read i j k,k)⟩

def Represents {H : HF} (S : SparseTable) (a : Classes H) := S.decode.Represents a

theorem eval_decode (S : SparseTable) {d : ℕ} (B : Fin S.rank → Vec d) (i j) :
    eval B (S.decode.mul i j) = ∑ k, (S.read i j k : ℂ) • B k := by
  simp only [decode, eval, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem lookup_sparse (T : IntegralTable) (i j k : Fin T.rank) (h : i ≤ j) :
    T.sparse.lookup i j k = coeff k (T.mul i j) := by
  unfold lookup
  split
  · rename_i he
    by_contra hn
    have hm : (i,j,k,coeff k (T.mul i j)) ∈ T.entries :=
      mem_entries.mpr ⟨h,rfl,Ne.symm hn⟩
    exact (List.find?_eq_none.mp he _ hm) (by simp)
  · rename_i t he
    obtain ⟨a,b,c,z⟩ := t
    have hf := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hf
    obtain ⟨rfl,rfl,rfl⟩ := hf
    exact (mem_entries.mp hm).2.1

variable {T : IntegralTable} {H : HF} {a b : Classes H} {S : SparseTable}

theorem Represents.unique (ha : S.Represents a) (hb : S.Represents b) : a = b :=
  IntegralTable.Represents.unique ha hb

theorem Represents.rank_eq (ha : S.Represents a) : S.rank = radicalDim H :=
  IntegralTable.Represents.rank_eq ha


/-- The zero-default lookup gives every product in the radical of the algebra itself. -/
theorem Represents.basis (h : S.Represents a) :
    ∃ B : Basis (Fin S.rank) ℂ (powerSpace a.out.val 1),
      ∀ i j, (B i).val * (B j).val = ∑ k, (S.read i j k : ℂ) • (B k).val := by
  obtain ⟨B,hB⟩ := IntegralTable.Represents.basis h
  refine ⟨B,fun i j ↦ (hB i j).trans ?_⟩
  simp only [decode, eval, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

end SparseTable

namespace IntegralTable

variable {T : IntegralTable} {H : HF} {a : Classes H}

theorem Represents.sparse (h : T.Represents a) : T.sparse.Represents a := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B, fun i j ↦ ?_⟩
  change Fin T.rank at i j
  refine Eq.trans ?_ (SparseTable.eval_decode T.sparse B i j).symm
  have he : (rep a).val (B i) (B j) = (rep a).val (B (min i j)) (B (max i j)) := by
    rcases le_total i j with hij|hij
    · rw [min_eq_left hij, max_eq_right hij]
    rw [min_eq_right hij, max_eq_left hij]
    exact (rep a).property.2.1 _ _
  refine he.trans ((hB _ _).trans ?_)
  have hv := B.sum_repr (eval B (T.mul (min i j) (max i j)))
  simpa only [SparseTable.read, SparseTable.lookup_sparse T (min i j) (max i j) _ min_le_max,
    repr_eval] using hv.symm

end IntegralTable

end TerminalGeometry

end SparseTable

section IntegralForm

/-!
# Finite free integral forms by adjoining the unit

The span over the integers of the unit and the displayed radical basis
is closed under multiplication. The canonical map from its complexification
is an algebra isomorphism because it takes a basis to a basis.
-/

noncomputable section
open HilbertModality Module TensorProduct
namespace TerminalGeometry.SparseTable

abbrev Index (S : SparseTable) := Unit ⊕ Fin S.rank

variable {S : SparseTable} {H : HF} {a : Classes H}

/-- Products, with integral scalar action, in a basis that includes the unit. -/
def Products (S : SparseTable) {R : Type} [CommRing R] (b : S.Index → R) : Prop :=
  b (.inl ()) = 1 ∧
    ∀ i j, b (.inr i) * b (.inr j) = ∑ k, S.read i j k • b (.inr k)

theorem Represents.unital_basis (h : S.Represents a) :
    ∃ B : Basis S.Index ℂ a.out.val.carrier, S.Products B ∧
      ∀ i : Fin S.rank, B (.inr i) ∈ maximal a.out.val := by
  obtain ⟨B,hB⟩ := (show S.decode.Represents a from h)
  let F := (RadicalFrame.nonempty (rep_models a)).some
  let U := ((Basis.singleton Unit ℂ).prod B).map F.split
  have h₁ : U (.inl ()) = 1 := by
    simp only [U, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, Basis.singleton_apply]
    change algebraMap ℂ a.out.val.carrier 1 + F.f 0 = _
    rw [map_one, map_zero, add_zero]
  have h₂ (i : Fin S.rank) : U (.inr i) = F.f (B i) := by
    simp only [U, Basis.map_apply, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply]
    change algebraMap ℂ a.out.val.carrier 0 + F.f (B i) = _
    rw [map_zero, zero_add]
  refine ⟨U, ⟨h₁, fun i j ↦ ?_⟩, fun i ↦ (F.mem _).mp ⟨B i,(h₂ i).symm⟩⟩
  change U (.inr i) * U (.inr j) = ∑ k, S.read i j k • U (.inr k)
  rw [h₂, h₂, ← F.mul, hB, eval_decode, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Int.cast_smul_eq_zsmul, h₂]

section Algebra
variable {R : Type} [CommRing R]

theorem Products.closed {b : S.Index → R} (h : S.Products b) :
    let L := Submodule.span ℤ (Set.range b)
    L * L ≤ L := by
  dsimp only
  rw [Submodule.span_mul_span, Submodule.span_le]
  have hb (i : S.Index) : b i ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.subset_span (Set.mem_range_self i)
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  change b i * b j ∈ Submodule.span ℤ (Set.range b)
  rcases i with ⟨⟩|i
  · rw [h.1, one_mul]
    exact hb j
  rcases j with ⟨⟩|j
  · rw [h.1, mul_one]
    exact hb _
  rw [h.2 i j]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hb _)

variable [Algebra ℂ R]

/-- The integral span is the underlying module of a unital subalgebra. -/
theorem Products.order {B : Basis S.Index ℂ R} (h : S.Products B) :
    ∃ (L : Subalgebra ℤ R) (C : Basis S.Index ℤ L),
      (∀ i, (C i).val = B i) ∧ S.Products C := by
  let P := Submodule.span ℤ (Set.range B)
  have h₁ : (1 : R) ∈ P := h.1 ▸ (show B (.inl ()) ∈ P from
    Submodule.subset_span (Set.mem_range_self _))
  let L := P.toSubalgebra h₁ (fun x y hx hy ↦ Submodule.mul_le.mp h.closed x hx y hy)
  let C : Basis S.Index ℤ L := (B.restrictScalars ℤ).map L.toSubmoduleEquiv
  have hc (i) : (C i).val = B i := (B.restrictScalars_apply ℤ i)
  refine ⟨L,C,hc,Subtype.ext ((hc _).trans h.1),fun i j ↦ ?_⟩
  apply (show Function.Injective L.val from Subtype.val_injective)
  rw [map_mul, map_sum]
  simpa only [map_zsmul, Subalgebra.val_apply, hc] using h.2 i j

theorem complexification {ι K : Type} [CommRing K] [Algebra K ℂ] [Algebra K R]
    [IsScalarTower K ℂ R] (L : Subalgebra K R)
    (C : Basis ι K L) (B : Basis ι ℂ R) (hc : ∀ i, (C i).val = B i) :
    ∃ f : ℂ ⊗[K] L ≃ₐ[ℂ] R, ∀ c x, f (c ⊗ₜ[K] x) = c • (x : R) := by
  let f : ℂ ⊗[K] L →ₐ[ℂ] R := Algebra.TensorProduct.productLeftAlgHom
    (Algebra.ofId ℂ R) L.val
  have hf (c : ℂ) (x : L) : f (c ⊗ₜ[K] x) = c • (x : R) := by
    rw [Algebra.smul_def]
    rfl
  let D := C.baseChange ℂ
  have he : f.toLinearMap = (D.equiv B (Equiv.refl _)).toLinearMap := by
    apply D.ext
    intro i
    change f (D i) = D.equiv B (Equiv.refl _) (D i)
    rw [Basis.equiv_apply, Equiv.refl_apply]
    simp only [D, Basis.baseChange_apply, hf, one_smul, hc]
  have hbij : Function.Bijective f := by
    change Function.Bijective f.toLinearMap
    rw [he]
    exact (D.equiv B (Equiv.refl _)).bijective
  exact ⟨AlgEquiv.ofBijective f hbij, hf⟩

end Algebra

theorem Represents.integral_form (h : S.Represents a) :
    ∃ (L : Subalgebra ℤ a.out.val.carrier) (C : Basis S.Index ℤ L),
      S.Products C ∧ (∀ i, (C (.inr i)).val ∈ maximal a.out.val) ∧
      ∃ f : ℂ ⊗[ℤ] L ≃ₐ[ℂ] a.out.val.carrier,
        ∀ c x, f (c ⊗ₜ[ℤ] x) = c • (x : a.out.val.carrier) := by
  obtain ⟨B,hB,hm⟩ := h.unital_basis
  obtain ⟨L,C,hc,hC⟩ := hB.order
  exact ⟨L,C,hC,fun i ↦ by rw [hc]; exact hm _,complexification L C B hc⟩

end TerminalGeometry.SparseTable

end

end IntegralForm

section CountableForms

/-!
# At most countably many classes descend to a fixed countable ring

Encode the entire multiplication, including the unit, in any basis of
a finite free form. Equal codes give isomorphic complexifications. No
assumption on uniqueness of the form, or locality over the smaller
ring, is needed.
-/

open HilbertModality Module TensorProduct Cardinal
namespace TerminalGeometry.Descent

variable {H : HF} {a b : Classes H}

/-- Finite free descent along the specified algebra structure on the complex numbers. -/
def HasForm (K : Type) [CommRing K] [Algebra K ℂ] (a : Classes H) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (n : ℕ),
    Nonempty (Basis (Fin n) K R) ∧ Nonempty (ℂ ⊗[K] R ≃ₐ[ℂ] a.out.val.carrier)

abbrev ArrayOf (K : Type) := Σ n : ℕ, Fin n → Fin n → Fin n → K

variable {K : Type} [CommRing K] [Algebra K ℂ] {t : ArrayOf K}

def Recorded (a : Classes H) (t : ArrayOf K) : Prop :=
  ∃ B : Basis (Fin t.1) ℂ a.out.val.carrier, ∀ i j,
    B i * B j = ∑ k, algebraMap K ℂ (t.2 i j k) • B k

theorem HasForm.record (h : HasForm K a) : ∃ t : ArrayOf K, Recorded a t := by
  obtain ⟨R,_,_,n,⟨B⟩,⟨f⟩⟩ := h
  let C := B.baseChange ℂ
  refine ⟨⟨n,fun i j k ↦ B.repr (B i * B j) k⟩,C.map f.toLinearEquiv,?_⟩
  intro i j
  have he (k : Fin n) (z : K) :
      (1 : ℂ) ⊗ₜ[K] (z • B k) = algebraMap K ℂ z • C k := by
    rw [← TensorProduct.smul_tmul z (1 : ℂ) (B k), ← Algebra.algebraMap_eq_smul_one]
    simp only [C, Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hm : C i * C j = ∑ k, algebraMap K ℂ (B.repr (B i * B j) k) • C k := by
    rw [show C i = (1 : ℂ) ⊗ₜ[K] B i from B.baseChange_apply _ _,
      show C j = (1 : ℂ) ⊗ₜ[K] B j from B.baseChange_apply _ _,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp_rw [← he]
    rw [← TensorProduct.tmul_sum, Basis.sum_repr]
  simpa only [Basis.map_apply, AlgEquiv.toLinearEquiv_apply, map_mul, map_sum,
    map_smul] using congrArg f hm

private theorem mul_ext {U V : Type} [CommRing U] [CommRing V] [Algebra ℂ U] [Algebra ℂ V]
    {ι : Type} (B : Basis ι ℂ U) (f : U ≃ₗ[ℂ] V)
    (h : ∀ i j, f (B i * B j) = f (B i) * f (B j)) :
    ∀ x y, f (x*y) = f x * f y := by
  have step (x : U) (hx : ∀ j, f (x * B j) = f x * f (B j)) :
      ∀ y, f (x*y) = f x * f y := by
    have he : f.toLinearMap.comp (LinearMap.mul ℂ U x) =
        (LinearMap.mul ℂ V (f x)).comp f.toLinearMap := B.ext hx
    exact fun y ↦ LinearMap.congr_fun he y
  exact fun x ↦ step x fun j ↦ by rw [mul_comm x, step (B j) (h j), mul_comm]

theorem Recorded.unique (ha : Recorded a t) (hb : Recorded b t) : a = b := by
  obtain ⟨B,hB⟩ := ha
  obtain ⟨C,hC⟩ := hb
  let f := B.equiv C (Equiv.refl _)
  have hf : ∀ x y, f (x*y) = f x * f y := by
    apply mul_ext B
    intro i j
    rw [hB]
    simp only [f, map_sum, map_smul, Basis.equiv_apply, Equiv.refl_apply, hC]
  have hu : f 1 = 1 := by
    obtain ⟨x,hx⟩ := f.surjective 1
    simpa only [one_mul,hx,mul_one] using (hf 1 x).symm
  have he : Quotient.mk (algebraIsomorphism H) a.out =
      Quotient.mk (algebraIsomorphism H) b.out :=
    Quotient.sound ⟨AlgEquiv.ofLinearEquiv f hu hf⟩
  simpa only [Quotient.out_eq] using he

theorem countable_forms (K : Type) [CommRing K] [Algebra K ℂ] [Countable K] (H : HF) :
    Countable {a : Classes H // HasForm K a} := by
  let c := fun a : {a : Classes H // HasForm K a} ↦ a.property.record.choose
  have hc : Function.Injective c := by
    intro x y he
    have hx : Recorded x.val (c x) := x.property.record.choose_spec
    rw [he] at hx
    exact Subtype.ext (hx.unique y.property.record.choose_spec)
  exact hc.countable

end TerminalGeometry.Descent

end CountableForms

section DefinitionFields

/-! # A common field of definition for a family of algebras -/

noncomputable section
open HilbertModality Module TensorProduct Cardinal
namespace TerminalGeometry.Descent

variable {H : HF}

section Basis

variable {ι : Type} [Fintype ι]
variable {A : Type} [CommRing A] [Algebra ℂ A] (B : Basis ι ℂ A)

/-- Coordinates of the unit and the multiplication tensor in one basis. -/
def coefficients : Set ℂ :=
  Set.range (fun i ↦ B.repr 1 i) ∪
  Set.range (fun t : ι × ι × ι ↦ B.repr (B t.1 * B t.2.1) t.2.2)

theorem coefficients_finite : (coefficients B).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem descend_basis (K : Subfield ℂ) (h : coefficients B ⊆ K) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R),
      Nonempty (Basis ι K R) ∧ Nonempty (ℂ ⊗[K] R ≃ₐ[ℂ] A) := by
  letI : Algebra K A := Algebra.compHom A K.subtype
  letI : IsScalarTower K ℂ A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let P := Submodule.span K (Set.range B)
  have hm (x : A) (hx : ∀ i, B.repr x i ∈ K) : x ∈ P := by
    rw [← B.sum_repr x]
    refine P.sum_mem fun i _ ↦ ?_
    exact P.smul_mem (⟨_,hx i⟩ : K) (Submodule.subset_span (Set.mem_range_self i))
  have ho : (1 : A) ∈ P := hm _ fun i ↦ h (Or.inl ⟨i,rfl⟩)
  have hp : P * P ≤ P := by
    unfold P
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact hm _ fun k ↦ h (Or.inr ⟨(i,j,k),rfl⟩)
  let L := P.toSubalgebra ho (fun x y hx hy ↦ Submodule.mul_le.mp hp x hx y hy)
  let C : Basis ι K L := (B.restrictScalars K).map L.toSubmoduleEquiv
  have hc (i) : (C i).val = B i := B.restrictScalars_apply K i
  obtain ⟨f,_⟩ := SparseTable.complexification L C B hc
  exact ⟨L,inferInstance,inferInstance,⟨C⟩,⟨f⟩⟩

end Basis

def parameters (a : Classes H) : Set ℂ :=
  coefficients (Module.finBasis ℂ a.out.val.carrier)

theorem parameters_finite (a : Classes H) : (parameters a).Finite := coefficients_finite _

theorem hasForm_of_parameters {a : Classes H} {K : Subfield ℂ} (h : parameters a ⊆ K) :
    HasForm K a := by
  obtain ⟨R,_,_,B,hf⟩ := descend_basis (Module.finBasis ℂ a.out.val.carrier) K h
  exact ⟨R,inferInstance,inferInstance,_,B,hf⟩

theorem common_field {U : Set (Classes H)} (hf : U.Finite) (k : Subfield ℂ) [Countable k] :
    ∃ (S : Set ℂ) (K : Subfield ℂ), S.Finite ∧ K = Subfield.closure (↑k ∪ S) ∧
      k ≤ K ∧ Countable K ∧ ∀ a ∈ U, HasForm K a := by
  let S := ⋃ a ∈ U, parameters a
  have hs : S.Finite := hf.biUnion fun a _ ↦ parameters_finite a
  let K := Subfield.closure (↑k ∪ S)
  refine ⟨S,K,hs,rfl,fun x hx ↦ Subfield.subset_closure (Or.inl hx),?_,?_⟩
  · have hc := (Set.countable_coe_iff.mp (inferInstance : Countable k)).union hs.countable
    exact mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le (mk_le_aleph0_iff.mpr hc.to_subtype) le_rfl))
  intro a ha
  apply hasForm_of_parameters
  intro z hz
  exact Subfield.subset_closure (Or.inr (Set.subset_iUnion₂ a ha hz : z ∈ S))

end TerminalGeometry.Descent

end

end DefinitionFields

section DefinitionCount

/-!
# The number of parameters needed to define an unmarked class

All choices are over the given base k inside the fixed ambient field ℂ.
No ordering or presentation is attached to the algebra.
-/

noncomputable section
open HilbertModality TerminalGeometry.Descent
namespace TerminalGeometry.Parameters

variable {H : HF} (k : Subfield ℂ) (a : Classes H)

def Uses (n : ℕ) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ S.ncard ≤ n ∧ HasForm (fieldOf k S) a

theorem exists_uses : ∃ n, Uses k a n :=
  ⟨_,parameters a,parameters_finite a,le_rfl,hasForm_of_parameters (subset_fieldOf k _)⟩

/-- Least number of complex parameters, with algebraic extensions allowed. -/
def count : ℕ := sInf {n | Uses k a n}

theorem realizes : Uses k a (count k a) :=
  Nat.sInf_mem (show {n | Uses k a n}.Nonempty from exists_uses k a)

theorem count_le_iff {n : ℕ} : count k a ≤ n ↔ Uses k a n := by
  constructor
  · intro h
    obtain ⟨S,hf,hs,ha⟩ := realizes k a
    exact ⟨S,hf,hs.trans h,ha⟩
  exact fun h ↦ Nat.sInf_le h

theorem count_zero : count k a = 0 ↔ HasForm (fieldOf k ∅) a := by
  rw [← Nat.le_zero,count_le_iff]
  constructor
  · rintro ⟨S,hf,hs,ha⟩
    have he := (Set.ncard_eq_zero hf).mp (Nat.eq_zero_of_le_zero hs)
    rwa [he] at ha
  exact fun h ↦ ⟨∅,Set.finite_empty,by simp,h⟩

theorem count_le_rank {B : Set ℂ} (hB : B.Finite)
    (h : ∀ K : Subfield ℂ, B ⊆ K → HasForm K a) :
    count k a ≤ trSize k B := by
  obtain ⟨S,_,hs,he,hf⟩ := select_basis k hB
  refine (count_le_iff k a).mpr ⟨S,hs,he.le,h _ ?_⟩
  rw [hf]
  exact subset_fieldOf _ _

end TerminalGeometry.Parameters

end

end DefinitionCount

section FormLower

/-!
# A form bounds the rank of every representative on a finite section

The form supplies a finite table for the full algebra. Even if the
table entries are only algebraic over the chosen parameters, they
introduce no further transcendence degree.
-/

noncomputable section
open HilbertModality TerminalGeometry.Descent
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {a : Classes H}

/-- The orbit as a subset of coordinate space, independent of the
chosen basis of the representative. -/
def tablesOf (a : Classes H) : Set (LawIndex (radicalDim H) → ℂ) :=
  rel _ (lawCoordinates (rep a).val)

theorem tablesOf_eq (a : Classes H) :
    tablesOf a = lawCoordinates '' lawOrbit (rep a).val :=
  FamilyComparison.orbit_coord _

theorem form_parameters {L : Subfield ℂ} (h : HasForm L a) (k : Subfield ℂ) :
    ∃ B : Set ℂ, B.Finite ∧ B ⊆ L ∧ Stable k B (tablesOf a) := by
  obtain ⟨t,B,hB⟩ := h.record
  let c := fun i j l ↦ algebraMap L ℂ (t.2 i j l)
  let E := Set.range (fun s : Fin t.1 × Fin t.1 × Fin t.1 ↦ c s.1 s.2.1 s.2.2)
  refine ⟨E,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (t.2 s.1 s.2.1 s.2.2).property
  rw [tablesOf_eq]
  rintro σ hσ _ ⟨β,hβ,rfl⟩
  have he := orbit_of_fixed_table σ (rep_models a) B c hB
    (fun i j l ↦ hσ.2 _ ⟨(i,j,l),rfl⟩)
  refine ⟨conjugate σ β,?_,coord_conjugate _ _⟩
  rw [← lawOrbit_eq he]
  exact conjugate_orbit σ hβ

variable {S T : Set (LawIndex (radicalDim H) → ℂ)}
  {x : LawIndex (radicalDim H) → ℂ}

theorem Section.count_lower (ht : Section k (rel _) S T)
    (hx : x ∈ T) (ha : x ∈ tablesOf a) :
    trSize k (Set.range x) ≤ count k a := by
  obtain ⟨P,hp,hn,hf⟩ := realizes k a
  obtain ⟨B,hb,hle,hs⟩ := form_parameters hf k
  have hi := coordinates_algebraic hs ht.stable (ht.finite _) ⟨ha,hx⟩
  exact (trSize_le_of_subset k hb hi).trans ((trSize_le_of_subset k hp hle).trans
    ((trSize_le k hp).trans hn))

end TerminalGeometry.Parameters

end

end FormLower

section FormUpper

/-!
# Descending the full algebra from a radical law

Appending the unit to a radical basis only adds coefficients zero and
one. Thus any subfield containing the radical coordinates defines the
unital algebra. This is the upper bound on parameters of definition.
-/

noncomputable section
open HilbertModality TerminalGeometry.Descent
namespace TerminalGeometry.Parameters

variable {d : ℕ} {A : LocalModel} {β γ : Law d} {K : Subfield ℂ}

theorem change_model (h : ModelsLaw A β) (ho : γ ∈ lawOrbit β) : ModelsLaw A γ := by
  obtain ⟨f,hi,hr,hm⟩ := h
  obtain ⟨g,hg⟩ := ho
  refine ⟨f.comp g.symm.toLinearMap,hi.comp g.symm.injective,?_,?_⟩
  · rw [LinearMap.range_comp,g.symm.range,Submodule.map_top,hr]
  intro x y
  obtain ⟨u,rfl⟩ := g.surjective x
  obtain ⟨v,rfl⟩ := g.surjective y
  rw [← hg]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hm]

theorem unital_coordinates (h : ModelsLaw A β) (hk : Set.range (lawCoordinates β) ⊆ K) :
    ∃ B : Basis (Unit ⊕ Fin d) ℂ A.carrier, coefficients B ⊆ K := by
  obtain ⟨F⟩ := RadicalFrame.nonempty h
  let B := ((Basis.singleton Unit ℂ).prod (Pi.basisFun ℂ (Fin d))).map F.split
  have hu : B (.inl ()) = 1 := by
    simp only [B,Basis.map_apply,Basis.prod_apply,Sum.elim_inl,Function.comp_apply,
      LinearMap.inl_apply,Basis.singleton_apply]
    change algebraMap ℂ A.carrier 1 + F.f 0 = _
    rw [map_one,map_zero,add_zero]
  have hf (i : Fin d) : B (.inr i) = F.f (basisVector i) := by
    simp only [B,Basis.map_apply,Basis.prod_apply,Sum.elim_inr,Function.comp_apply,
      LinearMap.inr_apply,Pi.basisFun_apply]
    change algebraMap ℂ A.carrier 0 + F.f (basisVector i) = _
    rw [map_zero,zero_add]
  have hb (i j) : B.repr (B i) j ∈ K := by
    rw [B.repr_self_apply]
    split
    · exact K.one_mem
    exact K.zero_mem
  refine ⟨B,?_⟩
  rintro _ (⟨l,rfl⟩|⟨⟨i,j,l⟩,rfl⟩)
  · rw [← hu]
    exact hb _ _
  change B.repr (B i * B j) l ∈ K
  rcases i with ⟨⟩|i
  · rw [hu,one_mul]
    exact hb _ _
  rcases j with ⟨⟩|j
  · rw [hu,mul_one]
    exact hb _ _
  let v := β (basisVector i) (basisVector j)
  let c : Unit ⊕ Fin d → ℂ := Sum.elim (fun _ ↦ 0) v
  have he : F.f v = ∑ s, c s • B s := by
    rw [Fintype.sum_sum_type]
    simp only [c,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,zero_add,hf,
      ← map_smul,← map_sum,sum_basis]
  rw [hf,hf,← F.mul]
  change B.repr (F.f v) l ∈ K
  rw [he,congrFun (B.repr_sum_self c) l]
  rcases l with ⟨⟩|l
  · exact K.zero_mem
  exact hk ⟨(i,j,l),rfl⟩

variable {H : HF} {a : Classes H} {x : LawIndex (radicalDim H) → ℂ}

theorem form_of_table (hx : x ∈ tablesOf a) (hk : Set.range x ⊆ K) : HasForm K a := by
  rw [tablesOf_eq] at hx
  obtain ⟨γ,hγ,rfl⟩ := hx
  obtain ⟨B,hB⟩ := unital_coordinates (change_model (rep_models a) hγ) hk
  obtain ⟨R,_,_,⟨C⟩,e⟩ := descend_basis B K hB
  exact ⟨R,inferInstance,inferInstance,_,⟨C.reindex (Fintype.equivFin _)⟩,e⟩

theorem count_le_table (k : Subfield ℂ) (hx : x ∈ tablesOf a) :
    count k a ≤ trSize k (Set.range x) :=
  count_le_rank k a (Set.finite_range x) fun _ ↦ form_of_table hx

theorem Section.count_eq {S T : Set (LawIndex (radicalDim H) → ℂ)}
    (ht : Section K (rel _) S T) (hx : x ∈ T) (ha : x ∈ tablesOf a) :
    count K a = trSize K (Set.range x) :=
  le_antisymm (count_le_table K ha) (ht.count_lower hx ha)

end TerminalGeometry.Parameters

end

end FormUpper

section ConstructibleClasses

/-!
# Cardinality of constructible unions of orbits

We use the transversal from HilbertModality on a fixed orbit-dimension
stratum. No family of representatives needs to be chosen algebraically.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry.Moduli

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

def Constructible (S : Set (Classes H)) : Prop :=
  ConstructibleSet (lawCoordinates '' Presentation.laws S)

theorem constructible_classes (H : HF) : Constructible (Set.univ : Set (Classes H)) := by
  rw [Constructible,Presentation.laws_univ]
  exact constructible_X H

def stratum (H : HF) (j : ℕ) : Set (Classes H) :=
  {a | orbitDimension a = j}

theorem orbit_in_laws {a : Classes H} (ha : a ∈ S) :
    orbit a ⊆ Presentation.laws S :=
  Set.subset_iUnion₂_of_subset a ha Set.Subset.rfl

theorem laws_stratum (H : HF) (j : ℕ) :
    Presentation.laws (stratum H j) = Xstratum H j := by
  ext b
  constructor
  · intro h
    refine ⟨Presentation.laws_subset _ h,?_⟩
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp h
    rw [lawOrbit_eq ho]
    exact (orbitDimension_spec a).trans (congrArg natDim ha)
  intro hb
  let c : Locus H := ⟨b,hb.1⟩
  apply (Presentation.mem_laws _ c).mpr
  apply natDim_injective
  rw [← orbitDimension_spec,orbit,lawOrbit_eq (rep_ofLaw_orbit c)]
  exact hb.2

theorem constructible_stratum (H : HF) (j : ℕ) : Constructible (stratum H j) := by
  rw [Constructible,laws_stratum]
  exact FamilyComparison.stratum_def H j

theorem Constructible.inter {T : Set (Classes H)} (hs : Constructible S) (ht : Constructible T) :
    Constructible (S ∩ T) := by
  have he : Presentation.laws (S ∩ T) = Presentation.laws S ∩ Presentation.laws T := by
    ext b
    by_cases h : b ∈ X H
    · let c : Locus H := ⟨b,h⟩
      exact (Presentation.mem_laws _ c).trans (and_congr
        (Presentation.mem_laws S c).symm (Presentation.mem_laws T c).symm)
    exact iff_of_false (fun hb ↦ h (Presentation.laws_subset _ hb))
      (fun hb ↦ h (Presentation.laws_subset _ hb.1))
  rw [Constructible,he,Set.image_inter lawCoordinates_injective]
  exact ConstructibleSet.inter hs ht

theorem positive_excess (hi : S.Infinite) (hs : S ⊆ stratum H j) :
    natDim (j+1) ≤ lawDim (Presentation.laws S) := by
  by_contra hn
  let I := equations (Presentation.laws S)
  have hf := I.finite_minimalPrimes_of_isNoetherianRing
  letI := hf.to_subtype
  have he (a : S) : ∃ p : ↥I.minimalPrimes, p.val ∈ (equations (orbit a.val)).minimalPrimes := by
    obtain ⟨p,hp,hq⟩ := common_minimalPrime_of_full_dimension
      (Set.image_mono (f := lawCoordinates) (orbit_in_laws a.property))
      ((orbitDimension_spec a.val).trans (congrArg natDim (hs a.property))) hn
    exact ⟨⟨p,hq⟩,hp⟩
  choose p hp using he
  apply hi
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective p
  intro a b he
  have hb := he ▸ hp a
  obtain ⟨_,ha,hb⟩ := lawOrbit_inter_of_common_minimalPrime (rep a.val).val (rep b.val).val
    (p b).val hb (hp b)
  have hab := (ofLaw_eq_iff (rep a.val) (rep b.val)).mpr (lawOrbit_trans ha (lawOrbit_symm hb))
  exact Subtype.ext (by simpa only [ofLaw_rep] using hab)

theorem many_of_slice {U : Set (LawIndex (radicalDim H) → ℂ)}
    (hs : U ⊆ lawCoordinates '' Presentation.laws S) (hc : ConstructibleSet U)
    (hd : natDim 1 ≤ affineDim U)
    (hf : ∀ x, (U ∩ FamilyComparison.orbit (radicalDim H) x).Finite) :
    Nonempty (S ≃ ℂ) := by
  have hu : U.Infinite := fun h ↦ Nat.not_succ_le_zero 0
    (natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite h)))
  have he (x : U) : ∃ a : S, x.val ∈ lawCoordinates '' orbit a.val := by
    obtain ⟨b,hb,hx⟩ := hs x.property
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
    exact ⟨⟨a,ha⟩,b,ho,hx⟩
  choose f he using he
  have hfin (a : S) : (f ⁻¹' {a}).Finite := by
    have h := hf (lawCoordinates (rep a.val).val)
    rw [FamilyComparison.orbit_coord] at h
    apply (h.preimage (Set.injOn_of_injective (f := fun x : U ↦ x.val) Subtype.val_injective)).subset
    intro x hx
    exact ⟨x.property,(show f x = a from hx) ▸ he x⟩
  exact continuum_of_finite_fibres hfin (constructible_card hc hu).ge
    ((mk_set_le S).trans (classes_le_complex H))

theorem stratum_continuum (hi : S.Infinite) (hc : Constructible S)
    (hs : S ⊆ stratum H j) : Nonempty (S ≃ ℂ) := by
  have hinv (x) (hx : x ∈ lawCoordinates '' Presentation.laws S) :
      FamilyComparison.orbit (radicalDim H) x ⊆ lawCoordinates '' Presentation.laws S := by
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
    rw [FamilyComparison.orbit_coord,lawOrbit_eq ho]
    exact Set.image_mono (orbit_in_laws ha)
  have hdim (x) (hx : x ∈ lawCoordinates '' Presentation.laws S) :
      affineDim (FamilyComparison.orbit (radicalDim H) x) = natDim j := by
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
    rw [FamilyComparison.orbit_coord,lawOrbit_eq ho]
    exact (orbitDimension_spec a).trans (congrArg natDim (hs ha))
  obtain ⟨U,hU,ht,hd,hf⟩ := Fibers.transversal (FamilyComparison.orbit_def _) hc
    FamilyComparison.orbit_eq FamilyComparison.orbit_symm hinv hdim (positive_excess hi hs)
  exact many_of_slice hU ht hd hf

theorem dimensions_finite (H : HF) : (Set.range (orbitDimension (H := H))).Finite := by
  obtain ⟨n,hn⟩ := exists_law_bound (radicalDim H)
  refine (Set.finite_Iic n).subset ?_
  rintro _ ⟨a,rfl⟩
  exact natDim_le_natDim.mp ((orbitDimension_spec a).ge.trans (hn _))

theorem finite_of_strata (S : Set (Classes H)) (h : ∀ j, (S ∩ stratum H j).Finite) :
    S.Finite :=
  Set.Finite.of_finite_fibers orbitDimension
    ((dimensions_finite H).subset (Set.image_subset_range _ _)) (fun j _ ↦ h j)

theorem infinite_stratum (hi : S.Infinite) : ∃ j, (S ∩ stratum H j).Infinite := by
  by_contra hn
  exact hi (finite_of_strata S fun j ↦ by_contra fun hj ↦ hn ⟨j,hj⟩)

theorem continuum_of_subset {T : Set (Classes H)} (ht : T ⊆ S)
    (he : Nonempty (T ≃ ℂ)) : Nonempty (S ≃ ℂ) := by
  apply lift_mk_eq'.mp
  have h := lift_mk_eq'.mpr he
  rw [lift_uzero] at h ⊢
  exact le_antisymm ((mk_set_le S).trans (classes_le_complex H))
    (h.ge.trans (mk_le_mk_of_subset ht))

/-- All infinite constructible unions have continuum many isomorphism classes. -/
theorem Constructible.continuum (hc : Constructible S) (hi : S.Infinite) :
    Nonempty (S ≃ ℂ) := by
  obtain ⟨j,hj⟩ := infinite_stratum hi
  exact continuum_of_subset Set.inter_subset_left
    (stratum_continuum hj (hc.inter (constructible_stratum H j)) Set.inter_subset_right)

end TerminalGeometry.Moduli

end

end ConstructibleClasses

section ParameterSpectrum

/-!
# Modality measures the number of parameters of definition

The comparison is for actual algebras, on every orbit dimension
stratum. It includes the empty locus and the threshold zero.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {H : HF} {j r : ℕ} {x : LawIndex (radicalDim H) → ℂ}

theorem represented (hx : x ∈ locus H j) :
    ∃ a ∈ Moduli.stratum H j, x ∈ tablesOf a := by
  obtain ⟨β,hb,rfl⟩ := hx
  rw [← Moduli.laws_stratum] at hb
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
  exact ⟨a,ha,by rw [tablesOf_eq]; exact ⟨β,ho,rfl⟩⟩

theorem rep_mem_locus {a : Classes H} (ha : a ∈ Moduli.stratum H j) :
    lawCoordinates (rep a).val ∈ locus H j :=
  ⟨_,⟨(rep a).property,(orbitDimension_spec a).trans (congrArg natDim ha)⟩,rfl⟩

variable (k : Subfield ℂ)

/-- Through every class there is a finite section whose tables have
least possible transcendence degree in their respective classes. -/
theorem representative {a : Classes H} (ha : a ∈ Moduli.stratum H j) :
    ∃ T, Section k (rel (radicalDim H)) (locus H j) T ∧
      ∃ x ∈ T, x ∈ tablesOf a ∧ count k a = trSize k (Set.range x) := by
  obtain ⟨T,ht,x,hx,hxt⟩ := (law_invariant k _).through (FamilyComparison.stratum_def H j)
    (locus_stable k H j) (FamilyComparison.stratum_invariant H j _ (rep_mem_locus ha))
  exact ⟨T,ht,x,hxt,hx,ht.count_eq hxt hx⟩

theorem count_isLeast (a : Classes H) :
    IsLeast {n | ∃ x ∈ tablesOf a, trSize k (Set.range x) = n} (count k a) := by
  obtain ⟨_,_,x,_,hx,he⟩ := representative k (j := orbitDimension a) (a := a) rfl
  exact ⟨⟨x,hx,he.symm⟩,by rintro _ ⟨y,hy,rfl⟩; exact count_le_table k hy⟩

theorem stratum_bound {a : Classes H} (ha : a ∈ Moduli.stratum H j) :
    natDim (j + count k a) ≤ lawDim (Xstratum H j) := by
  obtain ⟨T,ht,x,hx,_,he⟩ := representative k ha
  rw [he]
  exact ht.point_bound (law_invariant k _) (FamilyComparison.stratum_invariant H j)
    (FamilyComparison.stratum_dim H j) hx

theorem count_available (a : Classes H) : Available k (count k a) := by
  obtain ⟨x,_,he⟩ := (count_isLeast k a).1
  rw [← he]
  exact trSize_available k (Set.finite_range x)

theorem stratum_spectrum [Countable k] (H : HF) (j r : ℕ) :
    natDim (j+r) ≤ lawDim (Xstratum H j) ↔
      ∃ a ∈ Moduli.stratum H j, count k a = r := by
  constructor
  · intro h
    obtain ⟨T,ht,x,hx,rfl⟩ := (locus_spectrum k H j r).mp h
    obtain ⟨a,ha,he⟩ := represented (ht.subset hx)
    exact ⟨a,ha,ht.count_eq hx he⟩
  rintro ⟨a,ha,rfl⟩
  exact stratum_bound k ha

theorem modality_count (a : Classes H) : ModalityAtLeast H (count k a) :=
  ⟨orbitDimension a,⟨_,(rep a).property,orbitDimension_spec a⟩,
    stratum_bound k (a := a) rfl⟩

variable [Countable k]

/-- Every intermediate number of parameters occurs. -/
theorem modality_iff (H : HF) (r : ℕ) :
    ModalityAtLeast H r ↔ ∃ a : Classes H, count k a = r := by
  constructor
  · rintro ⟨j,_,hd⟩
    obtain ⟨a,_,ha⟩ := (stratum_spectrum k H j r).mp hd
    exact ⟨a,ha⟩
  rintro ⟨a,rfl⟩
  exact modality_count k a

theorem atMost_iff (H : HF) (r : ℕ) :
    ModalityAtMost H r ↔ ∀ a : Classes H, Uses k a r := by
  simp only [← count_le_iff]
  constructor
  · intro h a
    by_contra! hn
    obtain ⟨j,hs,hd⟩ := modality_count k a
    exact h ⟨j,hs,(natDim_le_natDim.mpr (Nat.add_le_add_left hn j)).trans hd⟩
  intro h hr
  obtain ⟨a,ha⟩ := (modality_iff k H (r+1)).mp hr
  exact (Nat.not_succ_le_self r) (ha.ge.trans (h a))

theorem exactly_iff (H : HF) (r : ℕ) :
    ModalityExactly H r ↔ IsGreatest (Set.range (count (H := H) k)) r := by
  rw [ModalityExactly,modality_iff k,← ModalityAtMost,atMost_iff k]
  simp only [← count_le_iff,IsGreatest,Set.mem_range,mem_upperBounds,forall_exists_index,
    forall_apply_eq_imp_iff]

end TerminalGeometry.Parameters

end

end ParameterSpectrum

section FiniteExtension

/-!
# Finite extensions define any finite collection of algebraic classes

The field in the parameter count is exactly the relative algebraic
closure of k(B) in ℂ. At level zero, every class admits a radical table
over a finite extension. A finite list of these extensions suffices
for any finite collection of classes.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ) {H : HF} {B : Set ℂ} {z : ℂ}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mem_field_iff :
    z ∈ fieldOf k B ↔ IsAlgebraic (IntermediateField.adjoin k B) z :=
  (mem_fieldOf k).trans (IsFractionRing.isAlgebraic_iff _ _ _)

theorem mem_algebraic_iff : z ∈ fieldOf k ∅ ↔ IsAlgebraic k z := by
  rw [mem_fieldOf, Algebra.adjoin_empty]
  exact Subalgebra.isAlgebraic_bot_iff (algebraMap k ℂ).injective

theorem fieldOf_mono : Monotone (fieldOf k) := by
  intro S T h
  change (fieldOf k S : Set ℂ) ⊆ (fieldOf k T : Set ℂ)
  rw [fieldOf_eq,fieldOf_eq]
  exact (AlgebraicIndependent.matroid k ℂ).closure_mono h

theorem trSize_zero_iff (hb : B.Finite) : trSize k B = 0 ↔ B ⊆ fieldOf k ∅ := by
  constructor
  · intro h
    obtain ⟨S,_,hs,hn,hf⟩ := select_basis k hb
    rw [(Set.ncard_eq_zero hs).mp (hn.trans h)] at hf
    rw [hf]
    exact subset_fieldOf _ _
  intro h
  exact Nat.eq_zero_of_le_zero ((trSize_le_of_subset k Set.finite_empty h).trans_eq (trSize_empty k))

theorem count_zero_table {a : Classes H} (h : count k a = 0) :
    ∃ x ∈ tablesOf a, ∀ i, IsAlgebraic k (x i) := by
  obtain ⟨x,hx,he⟩ := (count_isLeast k a).1
  have hx' := (trSize_zero_iff k (Set.finite_range x)).mp (he.trans h)
  exact ⟨x,hx,fun i ↦ (mem_algebraic_iff k).mp (hx' (Set.mem_range_self i))⟩

theorem zero_countable [Countable k] (H : HF) :
    Countable {a : Classes H // count k a = 0} := by
  haveI : Countable (fieldOf k ∅) :=
    (field_countable k Set.countable_empty).to_subtype
  let e := Equiv.subtypeEquivRight (count_zero (H := H) k)
  exact @Function.Injective.countable _ _ (Descent.countable_forms (fieldOf k ∅) H) _ e.injective

theorem common_extension {U : Set (Classes H)} (hu : U.Finite)
    (ha : ∀ a ∈ U, count k a = 0) :
    ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧ ∀ a ∈ U, Descent.HasForm L a := by
  choose f hf ht using fun a : U ↦ count_zero_table k (ha a a.property)
  letI := hu.to_subtype
  let T := ⋃ a : U, Set.range (f a)
  have hfT : T.Finite := Set.finite_iUnion fun _ ↦ Set.finite_range _
  letI := hfT.to_subtype
  let L := IntermediateField.adjoin k T
  refine ⟨L,IntermediateField.finiteDimensional_adjoin ?_,?_⟩
  · intro z hz
    obtain ⟨a,i,rfl⟩ := Set.mem_iUnion.mp hz
    exact (ht a i).isIntegral
  intro a h
  have hs : Set.range (f ⟨a,h⟩) ⊆ L.toSubfield := fun _ hz ↦
    IntermediateField.subset_adjoin k T (Set.mem_iUnion.mpr ⟨⟨a,h⟩,hz⟩)
  exact form_of_table (hf ⟨a,h⟩) hs

end TerminalGeometry.Parameters

end

end FiniteExtension

section ConjugateDegree

/-!
# Degree of the field of a finite tuple

All subfields are allowed. Restricting an embedding to the generators
identifies it with a conjugate of the tuple.
-/

noncomputable section
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {ι : Type} {x : ι → ℂ}

def conjugates (k : Subfield ℂ) (x : ι → ℂ) : Set (ι → ℂ) :=
  {y | ∃ σ, Fixes k ∅ σ ∧ σ ∘ x = y}

theorem conjugates_finite_extension [Finite ι] (h : (conjugates k x).Finite) :
    FiniteDimensional k (IntermediateField.adjoin k (Set.range x)) := by
  refine IntermediateField.finiteDimensional_adjoin ?_
  rintro _ ⟨i,rfl⟩
  apply IsAlgebraic.isIntegral
  rw [← mem_algebraic_iff]
  apply algebraic_of_finite (h.image (fun y ↦ y i))
  exact fun σ hσ ↦ ⟨σ ∘ x,⟨σ,hσ,rfl⟩,rfl⟩

theorem conjugates_degree_of_finiteDimensional
    (h : FiniteDimensional k (IntermediateField.adjoin k (Set.range x))) :
    Module.finrank k (IntermediateField.adjoin k (Set.range x)) = (conjugates k x).ncard := by
  let E := IntermediateField.adjoin k (Set.range x)
  letI : FiniteDimensional k E := h
  letI : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
  letI : Algebra.IsSeparable k E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let u (i : ι) : E := ⟨x i,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  let f (φ : E →ₐ[k] ℂ) : conjugates k x :=
    ⟨φ ∘ u, by
      obtain ⟨σ,hσ,he⟩ := extend_embedding φ
      exact ⟨σ,hσ,funext fun i ↦ he (u i)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ he
      apply IntermediateField.adjoin_algHom_ext k
      rintro _ ⟨i,rfl⟩
      exact congrFun (congrArg Subtype.val he) i
    · rintro ⟨_,σ,hσ,rfl⟩
      let g : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ hσ.1 _ r.property⟩
      exact ⟨g.comp E.val,Subtype.ext rfl⟩
  rw [← Set.Nat.card_coe_set_eq,← AlgHom.natCard_of_splits k E ℂ
    (fun _ ↦ IsAlgClosed.splits_codomain _)]
  exact Nat.card_congr (Equiv.ofBijective f hf)

theorem conjugates_degree [Finite ι] (h : (conjugates k x).Finite) :
    Module.finrank k (IntermediateField.adjoin k (Set.range x)) = (conjugates k x).ncard :=
  conjugates_degree_of_finiteDimensional (conjugates_finite_extension h)

private theorem field_degree_pos {K E : Type} [Field K] [Field E] [Algebra K E]
    (h : FiniteDimensional K E) : 0 < Module.finrank K E :=
  Module.finrank_pos

theorem conjugates_finite_iff [Finite ι] :
    (conjugates k x).Finite ↔ FiniteDimensional k (IntermediateField.adjoin k (Set.range x)) := by
  refine ⟨conjugates_finite_extension,fun h ↦ ?_⟩
  rw [← Set.finite_coe_iff]
  have hp : 0 < Nat.card (conjugates k x) := by
    rw [Set.Nat.card_coe_set_eq,← conjugates_degree_of_finiteDimensional h]
    exact field_degree_pos (K := k) (E := IntermediateField.adjoin k (Set.range x)) h
  exact (Nat.card_pos_iff.mp hp).2

/-- In characteristic zero the fixed field in ℂ is the given subfield. -/
theorem fixed_iff_mem {z : ℂ} :
    (∀ σ, Fixes k ∅ σ → σ z = z) ↔ z ∈ k := by
  refine ⟨fun h ↦ ?_,fun hz _ hσ ↦ hσ.1 _ hz⟩
  let v : Unit → ℂ := fun _ ↦ z
  have he : conjugates k v = {v} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨σ,hσ,rfl⟩
      exact Set.mem_singleton_iff.mpr (funext fun _ ↦ h σ hσ)
    rintro _ rfl
    exact ⟨RingEquiv.refl _,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,rfl⟩
  have hf : (conjugates k v).Finite := he ▸ Set.finite_singleton _
  have hd := conjugates_degree hf
  rw [he,Set.ncard_singleton,IntermediateField.finrank_eq_one_iff] at hd
  have hz : z ∈ IntermediateField.adjoin k (Set.range v) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self ())
  rw [hd,IntermediateField.mem_bot] at hz
  obtain ⟨x,rfl⟩ := hz
  exact x.property


/-- Pointwise fixation of the field is equivalent to fixation of the generators. -/
theorem fixes_adjoin_iff {σ : ℂ ≃+* ℂ} {B : Set ℂ} :
    Fixes (IntermediateField.adjoin k B).toSubfield ∅ σ ↔ Fixes k B σ := by
  refine ⟨fun h ↦ ⟨fun z hz ↦ h.1 z ?_,fun z hz ↦ h.1 z ?_⟩,fun h ↦ ?_⟩
  · exact IntermediateField.adjoin_contains_field_as_subfield B k hz
  · exact IntermediateField.subset_adjoin k B hz
  let E := IntermediateField.adjoin k B
  let g : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ h.1 _ r.property⟩
  have he : g.comp E.val = E.val :=
    IntermediateField.adjoin_algHom_ext k (fun z hz ↦ h.2 z hz)
  exact ⟨fun z hz ↦ DFunLike.congr_fun he ⟨z,hz⟩,fun _ hz ↦ hz.elim⟩

theorem mem_generated_iff {z : ℂ} {B : Set ℂ} :
    z ∈ (IntermediateField.adjoin k B).toSubfield ↔ ∀ σ, Fixes k B σ → σ z = z := by
  rw [← fixed_iff_mem]
  simp_rw [fixes_adjoin_iff]

end TerminalGeometry.Parameters

end

end ConjugateDegree
