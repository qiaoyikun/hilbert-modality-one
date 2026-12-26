import HilbertModality.Terminal.Kernels
import HilbertModality.Terminal.Projection
import Mathlib.Data.Sym.Card

section LetterChange

/-!
# Change of coordinates for the operator on letters
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {n : ℕ} {T : Square n} {k : Subfield ℂ}

theorem letters_onto (D : Module.End ℂ (Vec n)) : ∃ T : Square n, letters T = D := by
  refine ⟨fun i ↦ D (basisVector i), LinearMap.ext fun x ↦ ?_⟩
  rw [letters_apply]
  conv_rhs => rw [← sum_basis x]
  rw [map_sum]
  simp only [map_smul]

theorem letter_change {S : Square n} {σ : ℂ ≃+* ℂ}
    (h : ∀ i j, σ (T i j) = S i j) (v : Vec n) :
    σ ∘ letters T v = letters S (σ ∘ v) := by
  funext j
  simp only [Function.comp_apply,letters_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    map_sum,map_mul,h]

theorem letters_fixed (T : Square n) (σ : ℂ ≃+* ℂ) (h : Fixes k (entries T) σ) :
    (vectorTransport n).commutes (letters T) σ :=
  letter_change (fun i j ↦ h.2 _ ⟨(i,j),rfl⟩)

theorem eigen_letter_change {S : Square n} {σ : ℂ ≃+* ℂ}
    (h : ∀ i j, σ (T i j) = S i j) {v : Vec n} {a : ℂ}
    (he : letters T v = a • v) :
    letters S (σ ∘ v) = σ a • (σ ∘ v) := by
  rw [← letter_change h,he]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]

theorem simple_letter {v : Vec n} (b : Basis (Fin n) ℂ (Vec n)) {d : Vec n}
    (hd : Function.Injective d) (hb : ∀ i, letters T (b i) = d i • b i)
    (i : Fin n) (hv : letters T v = d i • v) :
    ∃ a : ℂ, v = a • b i := by
  have he (j : Fin n) (w : Vec n) :
      b.coord j (letters T w) = d j * b.coord j w := by
    have hr : (b.coord j).comp (letters T) = d j • b.coord j := by
      apply b.ext
      intro l
      rw [LinearMap.comp_apply,hb,map_smul,LinearMap.smul_apply,Basis.coord_apply,
        Basis.repr_self_apply]
      split
      · subst l
        rfl
      simp
    exact DFunLike.congr_fun hr w
  refine ⟨b.coord i v,b.ext_elem_iff.mpr fun j ↦ ?_⟩
  rw [map_smul,Finsupp.smul_apply,Basis.repr_self_apply]
  split
  · subst j
    rw [smul_eq_mul,mul_one,Basis.coord_apply]
  rename_i hij
  have hh := he j v
  rw [hv,map_smul,smul_eq_mul] at hh
  rw [smul_zero]
  exact (mul_eq_mul_right_iff.mp hh).resolve_left (hd.ne hij)

end TerminalGeometry.Terminal.Flow

end

end LetterChange

section RealParameters

/-! Rank and conjugacy for arbitrary finite index types. -/
noncomputable section
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {n : ℕ} {ι : Type} [Finite ι]

theorem family_rank (k : Subfield ℂ) (x : ι → ℂ) :
    trSize k (Set.range x) = Nat.card ι ↔ AlgebraicIndependent k x := by
  let e := Finite.equivFin ι
  rw [← e.symm.surjective.range_comp x,tuple_rank_iff]
  refine ⟨fun h ↦ ?_,fun h ↦ h.comp e.symm e.symm.injective⟩
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    using h.comp e e.injective

theorem conjugate_family {x y : ι → ℂ}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    ∃ σ, Fixes k ∅ σ ∧ σ ∘ x = y := by
  let e := (Finite.equivFin ι).symm
  obtain ⟨σ,hs,he⟩ := conjugate_independent (hx.comp e e.injective) (hy.comp e e.injective)
  refine ⟨σ,hs,funext fun i ↦ ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

end TerminalGeometry.Parameters

end

end RealParameters

section GenericOperator

/-!
# A matrix with independent eigenvalues and independent entries

Choose a basis with all coordinates independent and put the i-th
diagonal entry in the i-th eigenvalue. Each eigenvector is recovered
over the algebraic closure by prescribing its i-th coordinate.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {n : ℕ} {T : Square n} {k : Subfield ℂ}

theorem full_basis (k : Subfield ℂ) [Countable k] (n : ℕ) :
    ∃ b : Basis (Fin n) ℂ (Vec n), AlgebraicIndependent k
      (fun p : Fin n × Fin n ↦ b p.1 p.2) := by
  obtain ⟨z,hz,hr⟩ := independent_matrix k Set.finite_empty n
  let g := Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin n)) (squareMatrix z)
    (isUnit_iff_ne_zero.mpr hz)
  let b := (Pi.basisFun ℂ (Fin n)).map g
  have hb : (fun p : Fin n × Fin n ↦ b p.1 p.2) = z ∘ Prod.swap := by
    funext p
    simp only [b,Basis.map_apply,g,Matrix.toLinearEquiv_apply,Matrix.toLin_eq_toLin',
      Matrix.toLin'_apply,Pi.basisFun_apply,Matrix.mulVec_single_one]
    rfl
  refine ⟨b,?_⟩
  rw [hb]
  apply AlgebraicIndependent.comp _ _ Prod.swap_injective
  rw [← family_rank,Nat.card_prod,Nat.card_fin,← sq]
  simpa only [Set.empty_union,trSize_empty,zero_add] using hr

theorem independent_operator (k : Subfield ℂ) [Countable k] (n : ℕ) :
    ∃ (T : Square n) (b : Basis (Fin n) ℂ (Vec n)) (d : Vec n),
      AlgebraicIndependent k (Function.uncurry T) ∧ AlgebraicIndependent k d ∧
      ∀ i, letters T (b i) = d i • b i := by
  obtain ⟨b,hb⟩ := full_basis k n
  let d : Vec n := fun i ↦ b i i
  have hd : AlgebraicIndependent k d :=
    hb.comp (fun i ↦ (i,i)) (fun _ _ he ↦ congrArg Prod.fst he)
  obtain ⟨T,hT⟩ := letters_onto (b.constr ℂ (fun i ↦ d i • b i))
  have he (i : Fin n) : letters T (b i) = d i • b i := by rw [hT,Basis.constr_basis]
  refine ⟨T,b,d,?_,hd,he⟩
  have hs : Set.range (fun p : Fin n × Fin n ↦ b p.1 p.2) ⊆ fieldOf k (entries T) := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have ht : (letters T).HasEigenvalue (d i) := Module.End.hasEigenvalue_of_hasEigenvector
      (x := b i) ⟨Module.End.mem_eigenspace_iff.mpr (he i),b.ne_zero i⟩
    have hd' : σ (d i) = d i :=
      hσ.1 _ ((vectorTransport n).eigen_field (letters_fixed T) ht)
    have hσ' (l m) : σ (T l m) = T l m := hσ.1 _ (subset_fieldOf k _ ⟨(l,m),rfl⟩)
    have ha := eigen_letter_change hσ' (he i)
    rw [hd'] at ha
    obtain ⟨a,ha⟩ := simple_letter b hd.injective he i ha
    have hi : d i = a * d i := hd'.symm.trans (congrFun ha i)
    have ha1 : a = 1 := (mul_right_cancel₀ (hd.linearIndependent.ne_zero i))
      (hi.symm.trans (one_mul _).symm)
    rw [ha1,one_smul] at ha
    exact congrFun ha j
  rw [← family_rank] at hb ⊢
  apply le_antisymm
  · rw [Nat.card_prod,Nat.card_fin,← sq]
    exact (trSize_le k (entries_finite T)).trans (entries_size T)
  rw [← hb]
  exact trSize_le_of_subset k (entries_finite T) hs

theorem generic_operator (hn : 0 < n) (ht : trSize ⊥ (entries T) = n^2) :
    ∃ (b : Basis (Fin n) ℂ (Vec n)) (d : Vec n),
      AlgebraicIndependent (⊥ : Subfield ℂ) d ∧
      ∀ i, letters T (b i) = d i • b i := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI := prime_countable
  obtain ⟨S,b,d,hs,hd,he⟩ := independent_operator ⊥ n
  have ht' : AlgebraicIndependent (⊥ : Subfield ℂ) (Function.uncurry T) := by
    rw [← family_rank,Nat.card_prod,Nat.card_fin,← sq]
    exact ht
  obtain ⟨σ,hσ,hg⟩ := conjugate_family hs ht'
  let v : Fin n → Vec n := fun i ↦ σ ∘ b i
  have hd' : AlgebraicIndependent (⊥ : Subfield ℂ) (σ ∘ d) := by
    rw [← family_rank,hσ.point,(family_rank _ _).mpr hd]
  have he' (i : Fin n) : letters T (v i) = (σ ∘ d) i • v i :=
    eigen_letter_change (fun i j ↦ congrFun hg (i,j)) (he i)
  have hi := (letters T).eigenvectors_linearIndependent' (σ ∘ d) hd'.injective v
    (fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (he' i),(vectorTransport n).nonzero σ (b.ne_zero i)⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank hi
    (by rw [Module.finrank_pi,Fintype.card_fin])
  refine ⟨e,σ ∘ d,hd',?_⟩
  simpa only [e,coe_basisOfLinearIndependentOfCardEqFinrank] using he'

end TerminalGeometry.Terminal.Flow

end

end GenericOperator

section IndependentWeights

/-!
# Sums of independent eigenvalues remember their multiplicities
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {n : ℕ} {T : Square n} {k : Subfield ℂ}

theorem weight_injective {d : Vec n} (h : LinearIndependent k d)
    {s t : Multiset (Fin n)} (he : (s.map d).sum = (t.map d).sum) : s = t := by
  apply Multiset.ext.mpr
  intro i
  let b := Basis.span h
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (b.coord i)
  have hd (j) : f (d j) = if i = j then 1 else 0 := by
    have hr := DFunLike.congr_fun hf (b j)
    rw [LinearMap.comp_apply,Submodule.subtype_apply,show (b j).val = d j from
      Basis.span_apply _ _,Basis.coord_apply,Basis.repr_self_apply] at hr
    simpa only [eq_comm (a := j)] using hr
  have hc (u : Multiset (Fin n)) : f (u.map d).sum = ↑(u.count i) := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons j u ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,map_add,hd,ih,Multiset.count_cons,Nat.cast_add]
      split <;> simp [add_comm]
  apply Nat.cast_injective (R := k)
  rw [← hc,← hc,he]

theorem triple_weight {d : Vec n} (h : LinearIndependent k d)
    {i j l a b c : Fin n} (he : d i + d j + d l = d a + d b + d c) :
    ({i,j,l} : Multiset (Fin n)) = {a,b,c} := by
  apply weight_injective h
  change ((i ::ₘ j ::ₘ l ::ₘ 0).map d).sum = ((a ::ₘ b ::ₘ c ::ₘ 0).map d).sum
  simpa [add_assoc] using he

end TerminalGeometry.Terminal.Flow

end

end IndependentWeights

section UnorderedCubic

/-!
# Unordered triples on a subspace

A symmetric trilinear form on W is determined by one entry per
multiset of three basis elements. Repeated indices are allowed.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

namespace Solution

variable (C : Solution A t)

theorem unordered_pair {x y z u v : V} (h : ({y,z} : Multiset V) = {u,v}) :
    C.val x y z = C.val x u v := by
  have hy : y = u ∨ y = v := by
    have hm : y ∈ ({u,v} : Multiset V) := h ▸ (by simp : y ∈ ({y,z} : Multiset V))
    simpa using hm
  rcases hy with rfl|rfl
  · have hz : z = v := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    rw [hz]
  · change y ::ₘ z ::ₘ 0 = u ::ₘ y ::ₘ 0 at h
    rw [Multiset.cons_swap u y] at h
    have hz : z = u := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    rw [hz,C.last]

theorem unordered {x y z u v w : V} (h : ({x,y,z} : Multiset V) = {u,v,w}) :
    C.val x y z = C.val u v w := by
  have hx : x = u ∨ x = v ∨ x = w := by
    have hm : x ∈ ({u,v,w} : Multiset V) := h ▸ (by simp : x ∈ ({x,y,z} : Multiset V))
    simpa using hm
  rcases hx with rfl|rfl|rfl
  · exact C.unordered_pair ((Multiset.cons_inj_right _).mp h)
  · change x ::ₘ y ::ₘ z ::ₘ 0 = u ::ₘ x ::ₘ w ::ₘ 0 at h
    rw [Multiset.cons_swap u x] at h
    rw [C.first u]
    exact C.unordered_pair ((Multiset.cons_inj_right _).mp h)
  · change x ::ₘ y ::ₘ z ::ₘ 0 = u ::ₘ v ::ₘ x ::ₘ 0 at h
    rw [Multiset.cons_swap v x,Multiset.cons_swap u x] at h
    rw [← C.cycle x u v]
    exact C.unordered_pair ((Multiset.cons_inj_right _).mp h)

theorem extend {W : Submodule ℂ V} {ι : Type} (b : Basis ι ℂ W)
    (h : ∀ i j k, C.val (b i).val (b j).val (b k).val = 0) :
    ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0 := by
  intro x hx y hy z hz
  apply C.on_basis b _ hx
  intro i
  rw [C.cycle]
  apply C.on_basis b _ hy
  intro j
  rw [C.cycle]
  apply C.on_basis b _ hz
  intro k
  rw [C.cycle]
  exact h i j k

end Solution

theorem restriction_set [FiniteDimensional ℂ V] (W : Submodule ℂ V) :
    ∃ S : Set (Triple V), S.Finite ∧ S.ncard ≤ monomialCount (finrank ℂ W) 3 ∧
    ∀ C : Solution A t, (∀ p ∈ S, C.val p.1 p.2.1 p.2.2 = 0) →
      ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0 := by
  let d := finrank ℂ W
  let b := finBasis ℂ W
  let v := fun i : Fin d ↦ (b i).val
  have hs (s : Sym (Fin d) 3) : ∃ i j k, (s : Multiset (Fin d)) = {i,j,k} :=
    Multiset.card_eq_three.mp s.property
  choose i j k hijk using hs
  let a := fun s : Sym (Fin d) 3 ↦ (v (i s),v (j s),v (k s))
  refine ⟨Set.range a,Set.finite_range _,?_,fun C h ↦ C.extend b ?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]
    exact le_refl _
  intro l m n
  let s : Sym (Fin d) 3 := Sym.mk {l,m,n} (by simp)
  have he : ({v l,v m,v n} : Multiset V) = {v (i s),v (j s),v (k s)} := by
    have he' : ({l,m,n} : Multiset (Fin d)) = {i s,j s,k s} := hijk s
    simpa using congrArg (Multiset.map v) he'
  exact (C.unordered he).trans (h _ (Set.mem_range_self s))

end TerminalGeometry.Terminal.Cubic

end

end UnorderedCubic

section SimpleCubic

/-!
# One cubic coefficient for a matrix of full transcendence degree
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Terminal.Flow TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Cubic

variable {n : ℕ} {T : Square n} {t : ℂ}

theorem supported (C : Solution (letters T) t)
    {x y z : Vec n} {a b c : ℂ} (hx : letters T x = a • x) (hy : letters T y = b • y)
    (hz : letters T z = c • z) (h : C.val x y z ≠ 0) : a+b+c = t := by
  have he := C.equation x y z
  rw [hx,hy,hz,C.smul,C.first x (b • y),C.smul,C.first y x,
    ← C.cycle (c • z),C.smul,C.cycle z x,← add_mul,← add_mul] at he
  exact mul_right_cancel₀ h he

theorem simple (hn : 0 < n) (ht : trSize ⊥ (Flow.entries T) = n^2) (t : ℂ) :
    Bounds (letters T) t 1 := by
  obtain ⟨b,d,hd,hb⟩ := generic_operator hn ht
  have hs (C : Solution (letters T) t) (i j l : Fin n)
      (he : C.val (b i) (b j) (b l) ≠ 0) : d i+d j+d l = t :=
    supported C (hb i) (hb j) (hb l) he
  have hu (C : Solution (letters T) t) (h : ∀ i j l, C.val (b i) (b j) (b l) = 0)
      (x : Vec n) : C.val x x x = 0 := by
    apply C.on_span (S := Set.range b) _ (by rw [b.span_eq]; trivial)
    rintro _ ⟨i,rfl⟩
    rw [C.cycle]
    apply C.on_span (S := Set.range b) _ (by rw [b.span_eq]; trivial)
    rintro _ ⟨j,rfl⟩
    rw [C.cycle]
    apply C.on_span (S := Set.range b) _ (by rw [b.span_eq]; trivial)
    rintro _ ⟨l,rfl⟩
    exact h l i j
  by_cases h : ∃ i j l, d i+d j+d l = t
  · obtain ⟨a,b',c,he⟩ := h
    refine ⟨{(b a,b b',b c)},Set.finite_singleton _,by simp,fun C hc ↦ hu C ?_⟩
    intro i j l
    by_contra hn
    have hw := triple_weight hd.linearIndependent ((hs C i j l hn).trans he.symm)
    have he' : ({b i,b j,b l} : Multiset (Vec n)) = {b a,b b',b c} := by
      simpa using congrArg (Multiset.map b) hw
    exact hn ((C.unordered he').trans (hc _ (Set.mem_singleton _)))
  refine ⟨∅,Set.finite_empty,by simp,fun C _ ↦ hu C ?_⟩
  intro i j l
  by_contra hn
  exact h ⟨i,j,l,hs C i j l hn⟩

end TerminalGeometry.Terminal.Cubic

end

end SimpleCubic

section CyclicRows

/-!
# Rows of a symmetric solution in a cyclic basis

Write vᵢ = Aⁱv. If all previous rows C(v,vⱼ,-) vanish, the entries
C(vₐ,vᵦ,-) with a+b=i alternate along this antidiagonal. Symmetry
then forces every odd row without any prescribed coefficients.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}
variable {v : V} {n : ℕ}

namespace Solution

variable (C : Solution A t)

theorem alternate (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (a b : ℕ) (ha : a+b ≤ n) (y : V) :
    C.val (chain A v a) (chain A v b) y = (-1 : ℂ)^a * C.val v (chain A v (a+b)) y := by
  induction a generalizing b y with
  | zero =>
    rw [zero_add,pow_zero,one_mul]
    simp only [chain,pow_zero,Module.End.one_apply]
  | succ a ih =>
    have he := C.equation (chain A v a) (chain A v b) y
    have hz (z : V) := (ih b (by omega) z).trans
      (by rw [h (a+b) (by omega) z,mul_zero] :
        (-1 : ℂ)^a * C.val v (chain A v (a+b)) z = 0)
    rw [hz,hz,← chain_next,← chain_next,ih (b+1) (by omega),add_zero,mul_zero] at he
    rw [show a.succ + b = a + (b+1) by omega,pow_succ]
    linear_combination he

theorem odd_row (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (ho : Odd n) (y : V) : C.val v (chain A v n) y = 0 := by
  have he := C.alternate h n 0 (by omega) y
  have hz : chain A v 0 = v := by simp [chain]
  rw [hz,add_zero,ho.neg_one_pow,C.first] at he
  linear_combination he / 2

end Solution

end TerminalGeometry.Terminal.Cubic

end

end CyclicRows

section AdjacentCubic

/-!
# The adjacent entry of an even row

Suppose the previous rows vanish and C(v,vᵢ,vᵢ)=0. At total
index i+1 the equation gives the successive multiples
1, -2, 3, -4, ... of C(v,vᵢ,vᵢ₊₁). If i is even the multiple
at the other endpoint is -(i+2), but symmetry gives the same value.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}
variable {v : V} {n : ℕ}

namespace Solution

variable (C : Solution A t)

theorem next_multiple (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (hh : C.val v (chain A v n) (chain A v n) = 0)
    (a b : ℕ) (ha : a+b = n+1) :
    C.val (chain A v a) (chain A v b) (chain A v n) =
      (-1 : ℂ)^a * (a+1 : ℂ) * C.val v (chain A v n) (chain A v (n+1)) := by
  induction a generalizing b with
  | zero =>
    have hb : b = n+1 := by omega
    have hz : chain A v 0 = v := by simp [chain]
    rw [hz,hb,pow_zero,Nat.cast_zero,zero_add,one_mul,one_mul,C.last]
  | succ a ih =>
    have he := C.equation (chain A v a) (chain A v b) (chain A v n)
    have hab : a+b = n := by omega
    rw [← chain_next,← chain_next,← chain_next,ih (b+1) (by omega),
      C.alternate h a b hab.le,C.alternate h a b hab.le,hab,hh,mul_zero,mul_zero] at he
    rw [pow_succ,Nat.cast_succ]
    linear_combination he

theorem adjacent (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (hh : C.val v (chain A v n) (chain A v n) = 0) (hn : Even n) :
    C.val v (chain A v n) (chain A v (n+1)) = 0 := by
  have he := C.next_multiple h hh (n+1) 0 rfl
  have hz : chain A v 0 = v := by simp [chain]
  rw [hz,C.cycle,pow_succ,hn.neg_one_pow,Nat.cast_succ] at he
  have hn' : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
  apply (mul_eq_zero.mp (show ((n : ℂ)+3) * C.val v (chain A v n)
    (chain A v (n+1)) = 0 from by linear_combination he)).resolve_left hn'

end Solution

end TerminalGeometry.Terminal.Cubic

end

end AdjacentCubic

section CyclicCoefficients

/-!
# Coefficients needed on a cyclic space

Only nonadjacent entries at and above the diagonal of the even
rows are prescribed. The equation determines all the other rows.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {v : V} {n : ℕ}

def chosen (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    p.1.val % 2 = 0 ∧ p.1.val ≤ p.2.val ∧ p.2.val ≠ p.1.val+1

theorem chosen_small : (chosen 4).card = 4 ∧ (chosen 5).card = 7 := by decide

namespace Solution

variable (C : Solution A t) [FiniteDimensional ℂ V]

theorem span_chain (hv : Cyclic A v) (hn : finrank ℂ V ≤ n)
    {y z : V} (h : ∀ j < n, C.val (chain A v j) y z = 0) (x : V) :
    C.val x y z = 0 := by
  apply C.on_span (S := chain A v '' Set.Iio n) _ (x := x) (by rw [hv.span hn]; trivial)
  rintro _ ⟨j,hj,rfl⟩
  exact h _ hj

theorem rows (hv : Cyclic A v) (hn : finrank ℂ V ≤ n)
    (h : ∀ p ∈ chosen n, C.val v (chain A v p.1.val) (chain A v p.2.val) = 0)
    (i : ℕ) (hi : i < n) (x : V) : C.val v (chain A v i) x = 0 := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    have hl (j : ℕ) (hj : j < i) (y : V) := ih j hj (hj.trans hi) y
    rcases Nat.even_or_odd i with he|ho
    · have hh (j : ℕ) (hj : j < n) (hl : i ≤ j) (hne : j ≠ i + 1) :
          C.val v (chain A v i) (chain A v j) = 0 :=
        h (⟨i,hi⟩,⟨j,hj⟩) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Nat.even_iff.mp he,hl,hne⟩)
      rw [← C.cycle]
      apply C.span_chain hv hn _ x
      intro j hj
      rw [C.cycle]
      rcases lt_or_ge j i with hji|hij
      · rw [C.last,hl _ hji]
      by_cases hj' : j = i+1
      · rw [hj']
        exact C.adjacent hl (hh i hi le_rfl (by omega)) he
      exact hh j hj hij hj'
    exact C.odd_row hl ho x

theorem controls (hv : Cyclic A v) (hn : finrank ℂ V ≤ n)
    (h : ∀ p ∈ chosen n, C.val v (chain A v p.1.val) (chain A v p.2.val) = 0)
    (x : V) : C.val x x x = 0 := by
  have he (i : ℕ) (y z : V) : C.val (chain A v i) y z = 0 := by
    induction i generalizing y z with
    | zero =>
      have hz : chain A v 0 = v := by simp [chain]
      rw [hz,C.first]
      apply C.span_chain hv hn _ y
      intro j hj
      rw [C.first,C.rows hv hn h _ hj]
    | succ i ih =>
      have he := C.equation (chain A v i) y z
      rw [ih,ih,ih,mul_zero,add_zero,add_zero] at he
      rw [chain_next]
      exact he
  exact C.span_chain hv hn (fun i _ ↦ he i x x) x

end Solution

end TerminalGeometry.Terminal.Cubic

end

end CyclicCoefficients

section ThreeCyclic

/-!
# Two coefficients in three variables

The last diagonal coefficient is also determined. Apply the
equation at three copies of A v after killing the first two rows.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}
variable [FiniteDimensional ℂ V] {v : V}

namespace Solution
variable (C : Solution A t)

theorem third_diagonal (hv : Cyclic A v) (hn : finrank ℂ V ≤ 3)
    (h₀ : C.val v v v = 0) (h₂ : C.val v v (A (A v)) = 0) :
    C.val v (A (A v)) (A (A v)) = 0 := by
  have hh := C.equation v v v
  rw [C.cycle (A v) v v,C.last v (A v) v,h₀,mul_zero] at hh
  have h₁ : C.val v v (A v) = 0 := by linear_combination hh / 3
  have hr (y : V) : C.val v v y = 0 := by
    rw [← C.cycle]
    apply C.span_chain hv hn _ y
    intro j hj
    rw [C.cycle]
    interval_cases j <;> simp only [chain_next,show chain A v 0 = v by simp [chain]]
    · exact h₀
    · exact h₁
    exact h₂
  have ha (y : V) : C.val v (A v) y = 0 := by
    have he := C.equation v v y
    rw [C.first (A v) v,hr,hr,mul_zero,add_zero] at he
    linear_combination he / 2
  have hb : C.val (A v) (A v) (A v) = 0 := by
    have he := C.equation v (A v) (A v)
    rw [C.last v (A (A v)),ha,ha,mul_zero,add_zero,add_zero] at he
    exact he
  have hc : C.val (A v) (A v) (A (A v)) = 0 := by
    have he := C.equation (A v) (A v) (A v)
    rw [C.cycle (A (A v)) (A v),C.last (A v) (A (A v)),hb,mul_zero] at he
    linear_combination he / 3
  have he := C.equation v (A v) (A (A v))
  rw [hc,ha,ha,mul_zero,zero_add,add_zero] at he
  exact he

end Solution


theorem ternary_cyclic (hn : finrank ℂ V ≤ 3)
    (h : ∀ a, finrank ℂ (A.eigenspace a) ≤ 1) (t : ℂ) : Bounds A t 2 := by
  obtain ⟨v,hv⟩ := cyclic h
  refine ⟨{(v,v,v),(v,v,A (A v))},(Set.finite_singleton _).insert _,?_,fun C hc ↦ ?_⟩
  · refine (Set.ncard_insert_le _ _).trans (by simp)
  have h₀ : C.val v v v = 0 := hc _ (Set.mem_insert _ _)
  have h₂ : C.val v v (A (A v)) = 0 := hc _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have he : chosen 3 = {(0,0),(0,2),(2,2)} := by decide
  apply C.controls hv hn
  rw [he]
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact h₀
  · exact h₂
  exact C.third_diagonal hv hn h₀ h₂

end TerminalGeometry.Terminal.Cubic

end

end ThreeCyclic
