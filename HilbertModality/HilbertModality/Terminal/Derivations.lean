import HilbertModality.LawToIdeal
import HilbertModality.Terminal.Charts
import HilbertModality.Terminal.Coordinates
import HilbertModality.Terminal.Duality
import HilbertModality.Terminal.Fields
import HilbertModality.Terminal.Profiles
import HilbertModality.Terminal.Quartic
import HilbertModality.Terminal.Stabilizers
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Ring

section MonomialField

/-!
# Differentiating monomial relations

A nondiagonal coefficient records the ordered pair of variables
replaced. There can be no cancellation between such replacements.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

open Finsupp (single)

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

def unitMon {n : ℕ} (m : Exponent n) : Poly n := MvPolynomial.monomial m 1

variable {n : ℕ} {i j u v : Fin n} {m : Exponent n} {D : Finset (Exponent n)}

def replace (m : Exponent n) (i j : Fin n) := m - single i 1 + single j 1

theorem replace_self (hi : i ∈ m.support) : replace m i i = m :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))

theorem replace_smaller (hi : i ∈ m.support) (hj : i ≠ j) : replace m i j i < m i := by
  simpa [replace,Finsupp.single_apply,hj.symm] using
    Nat.sub_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (show 0 < 1 by decide)

theorem replace_inj (hi : i ∈ m.support) (hj : i ≠ j)
    (he : replace m u v = replace m i j) : u = i ∧ v = j := by
  have hu : u = i := by
    by_contra hn
    have hh := replace_smaller hi hj
    rw [← he] at hh
    simp [replace,Finsupp.single_apply,hn] at hh
  subst u
  exact ⟨rfl,Finsupp.single_left_injective one_ne_zero (add_left_cancel he)⟩

theorem differentiate_monomial (T : Square n) (m : Exponent n) :
    fieldMap n T (unitMon m) =
      ∑ i ∈ m.support, ∑ j : Fin n, ((m i:ℂ)*T i j) • unitMon (replace m i j) := by
  change mkDerivation ℂ (fun i ↦ linearForm (T i)) (monomial m 1) = _
  rw [mkDerivation_monomial,one_smul]
  simp only [Finsupp.sum,smul_eq_mul,linearForm,Finset.mul_sum,mul_smul_comm,
    MvPolynomial.X,unitMon,monomial_mul,smul_monomial,replace,mul_one]

theorem replace_entry (T : Square n) (hi : i ∈ m.support) (hj : i ≠ j) :
    MvPolynomial.coeff (replace m i j) (fieldMap n T (unitMon m)) = (m i:ℂ)*T i j := by
  rw [differentiate_monomial,coeff_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [coeff_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [unitMon,coeff_monomial]
    intro v _ hv
    have hh : replace m i v ≠ replace m i j := fun he ↦ hv (replace_inj hi hj he).2
    simp [unitMon,coeff_monomial,hh]
  intro u _ hu
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hh : replace m u v ≠ replace m i j := fun he ↦ hu (replace_inj hi hj he).1
  simp [unitMon,coeff_monomial,hh]

end TerminalGeometry.Terminal.Flow

end

end MonomialField

section MonomialBlocks

/-! The ordered replacements that leave a given set of monomials. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n : ℕ} {i j u v : Fin n} {m : Exponent n} {D : Finset (Exponent n)}

def blocks (D : Finset (Exponent n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p ↦ ∃ m ∈ D, p.1 ∈ m.support ∧ replace m p.1 p.2 ∉ D

theorem mem_blocks {p : Fin n × Fin n} : p ∈ blocks D ↔
    ∃ m ∈ D, p.1 ∈ m.support ∧ replace m p.1 p.2 ∉ D := by
  simp only [blocks,Finset.mem_filter,Finset.mem_univ,true_and]

def monomials (D : Finset (Exponent n)) : Submodule ℂ (Poly n) :=
  Submodule.span ℂ (unitMon '' (D : Set (Exponent n)))

theorem mon_mem (hm : m ∈ D) : unitMon m ∈ monomials D :=
  Submodule.subset_span (Set.mem_image_of_mem _ hm)

theorem outside {p : Poly n} (hp : p ∈ monomials D) (hm : m ∉ D) :
    MvPolynomial.coeff m p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    have hn : a ≠ m := by rintro rfl; exact hm ha
    simp [unitMon,coeff_monomial,hn]
  | zero => simp
  | add _ _ _ _ hu hv => simp [hu,hv]
  | smul c _ _ hu => simp [hu]

theorem blocks_iff (D : Finset (Exponent n)) (T : Square n) :
    (∀ p ∈ monomials D, fieldMap n T p ∈ monomials D) ↔
      ∀ ij ∈ blocks D, T ij.1 ij.2 = 0 := by
  constructor
  · rintro h ⟨i,j⟩ hb
    obtain ⟨m,hm,hi,hj⟩ := mem_blocks.mp hb
    have hn : i ≠ j := by
      rintro rfl
      exact hj ((replace_self hi).symm ▸ hm)
    have h₀ := outside (h _ (mon_mem hm)) hj
    rw [replace_entry _ hi hn] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left
      (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  intro h p hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    rw [differentiate_monomial]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : replace a i j ∈ D
    · exact Submodule.smul_mem _ _ (mon_mem hj)
    have he : T i j = 0 := h (i,j) (mem_blocks.mpr ⟨a,ha,hi,hj⟩)
    simp only [he,mul_zero,zero_smul,Submodule.zero_mem]
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c _ _ hu => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hu

def readBlocks (D : Finset (Exponent n)) :
    Square n →ₗ[ℂ] (↥(blocks D) → ℂ) where
  toFun T p := T p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readBlocks_onto (D : Finset (Exponent n)) : Function.Surjective (readBlocks D) := by
  intro x
  refine ⟨fun i j ↦ if h : (i,j) ∈ blocks D then x ⟨(i,j),h⟩ else 0,?_⟩
  funext p
  rcases p with ⟨⟨i,j⟩,h⟩
  exact dif_pos h

theorem blocks_rank (D : Finset (Exponent n)) :
    (blocks D).card + finrank ℂ (LinearMap.ker (readBlocks D)) = n^2 := by
  have he := (readBlocks D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (readBlocks_onto D)] at he
  simpa [Square,finrank_pi_fintype,sq] using he

theorem blocks_singleton (m : Exponent n) :
    (blocks {m}).card = m.support.card * (n-1) := by
  let t := fun i : Fin n ↦ (Finset.univ.erase i).image (fun j ↦ (i,j))
  have hm : blocks {m} = m.support.biUnion t := by
    ext ⟨i,j⟩
    simp only [mem_blocks,Finset.mem_singleton,exists_eq_left,Finset.mem_biUnion,t,
      Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true,Prod.mk.injEq]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨i,h,j,fun e ↦ h' (by rw [e,replace_self h]),rfl,rfl⟩
    rintro ⟨a,ha,b,hb,rfl,rfl⟩
    exact ⟨ha,fun e ↦ (replace_smaller ha (Ne.symm hb)).ne (DFunLike.congr_fun e _)⟩
  have hd : (m.support : Set (Fin n)).PairwiseDisjoint t := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
    exact hij (congrArg Prod.fst he.symm)
  rw [hm,Finset.card_biUnion hd]
  have h (i : Fin n) : (t i).card = n-1 := by
    unfold t
    rw [Finset.card_image_of_injective _ (fun _ _ he ↦ congrArg Prod.snd he),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  simp [h]

end TerminalGeometry.Terminal.Flow

end

end MonomialBlocks

section FieldFiltration

/-!
# Derivations increasing the filtration by at least k

A generator assignment in degree at least k+1 increases the
order of any polynomial by at least k.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n k d : ℕ} {D : Derivation ℂ (Poly n) (Poly n)}

theorem field_values (hD : ∀ i, D (X i) ∈ variableIdeal n ^ (k+1)) (p : Poly n) :
    D p ∈ variableIdeal n ^ (k+1) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change D (algebraMap ℂ _ c) ∈ _
    rw [D.map_algebraMap]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hD i)) (Ideal.mul_mem_left _ _ hp)

theorem field_order (hD : ∀ i, D (X i) ∈ variableIdeal n ^ (k+1))
    {p : Poly n} (hp : p ∈ variableIdeal n ^ d) :
    D p ∈ variableIdeal n ^ (d+k) := by
  induction d generalizing p with
  | zero =>
    rw [zero_add]
    exact Ideal.pow_le_pow_right (Nat.le_succ _) (field_values hD p)
  | succ d ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [show d.succ+k = d+(k+1) by omega,pow_add]
        exact Ideal.mul_mem_mul hx (field_values hD y)
      rw [show d.succ+k = 1+(d+k) by omega,pow_add,pow_one]
      exact Ideal.mul_mem_mul hy (ih hx)
    intro x y hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy

theorem linear_order (T : Square n) {p : Poly n} (hp : p ∈ variableIdeal n ^ d) :
    fieldMap n T p ∈ variableIdeal n ^ d := by
  apply field_order (k := 0) _ hp
  intro i
  rw [field_X]
  exact homogeneous_mem_variable_power (linearForm_homogeneous _)

/-- Descent through any surjective algebra homomorphism. -/
theorem descend {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (q : R →ₐ[ℂ] S) (hs : Function.Surjective q) (d : Derivation ℂ R R)
    (hd : ∀ p, q p = 0 → q (d p) = 0) :
    ∃ E : Derivation ℂ S S, ∀ p, E (q p) = q (d p) := by
  obtain ⟨σ,hσ⟩ := LinearMap.exists_rightInverse_of_surjective q.toLinearMap
    (LinearMap.range_eq_top.mpr hs)
  let f := q.toLinearMap.comp (d.toLinearMap.comp σ)
  have hf (p : R) : f (q p) = q (d p) := by
    have he : q (σ (q p)) = q p := DFunLike.congr_fun hσ (q p)
    have hp := hd (σ (q p) - p) (by rw [map_sub,he,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at hp
    exact hp
  have hl (a b) : f (a*b) = a • f b + b • f a := by
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [← map_mul,hf,d.leibniz,hf,hf]
    simp only [smul_eq_mul,map_add,map_mul]
  exact ⟨Derivation.mk' f hl,hf⟩

end TerminalGeometry.Terminal.Flow

end

end FieldFiltration

section StabilizerLift

/-! Every linear stabilizer and every independent correction lifts to the algebra. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ} {a : Space H} {A : LocalModel}

variable (h : Shape H r) (Q : QuotientMap a A)
variable {T : Square (embDim H)} {p : Poly (embDim H)}

theorem in_cutoff {p : Poly (embDim H)} (hp : p ∈ cutoff H) : proj H p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hp

include h in
theorem split_kernel (hp : proj H p ∈ a.J) :
    ∃ f : relations a, p - f.val.val ∈ cutoff H := by
  have hz : proj H p ∈ W H := (h.subspace a.mem).1 hp
  obtain ⟨g,hg,he⟩ := PlaneCubic.top (H := H) rfl hz
  let F : Forms (embDim H) (lastDegree H) := ⟨g,hg⟩
  have hf : F ∈ relations a := (relation_mem a _).mpr (by change proj H g ∈ _; rwa [he])
  exact ⟨⟨F,hf⟩,Ideal.Quotient.eq.mp he.symm⟩

include h in
theorem field_kernel (ht : T ∈ stabilizer a) (hp : proj H p ∈ a.J) :
    proj H (fieldMap _ T p) ∈ a.J := by
  obtain ⟨f,hf⟩ := split_kernel h hp
  have he := in_cutoff (H := H) (linear_order T (d := lastDegree H+1) hf)
  rw [map_sub,map_sub,sub_eq_zero] at he
  rw [he]
  exact ht f

include h in
theorem high_kernel (D : Derivation ℂ (Poly (embDim H)) (Poly (embDim H)))
    (hD : ∀ i, D (X i) ∈ variableIdeal (embDim H) ^ 2) (hp : proj H p ∈ a.J) :
    proj H (D p) = 0 := by
  obtain ⟨f,hf⟩ := split_kernel h hp
  have hm : p ∈ variableIdeal (embDim H) ^ lastDegree H := by
    rw [← sub_add_cancel p f.val.val]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hf)
      (homogeneous_mem_variable_power f.val.property)
  exact in_cutoff (field_order (k := 1) hD hm)

include Q in
theorem correction (u : powerSpace A 2) :
    ∃ p ∈ variableIdeal (embDim H) ^ 2, Q.π (proj H p) = u.val := by
  have hm : u.val ∈ maximal A ^ 2 := u.property
  rw [← Q.radical,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective Q.π Q.onto] at hm
  obtain ⟨x,hx,he⟩ := hm
  rw [plusIdeal,← Ideal.map_pow] at hx
  obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (Ideal.Quotient.mkₐ_surjective ℂ (cutoff H))).mp hx
  exact ⟨p,hp,he⟩

include h in
theorem lift_assignment (T : stabilizer a) (u : Fin (embDim H) → powerSpace A 2) :
    ∃ D : Derivation ℂ A.carrier A.carrier, generatorValues Q.π D = generatorSpace Q (T,u) := by
  choose v hv he using fun i ↦ correction Q (u i)
  let d := mkDerivation ℂ v
  have hd (i) : d (X i) ∈ variableIdeal (embDim H) ^ 2 := by
    rw [show d (X i) = v i from mkDerivation_X _ _ _]
    exact hv i
  let q := Q.π.comp (proj H)
  have hs : Function.Surjective q := Q.onto.comp projects
  have hk (p) (hp : q p = 0) : q ((fieldMap _ T.val+d) p) = 0 := by
    have h₀ := (Q.kernel _).mp hp
    change Q.π (proj H _) = 0
    rw [Derivation.add_apply,map_add,high_kernel h d hd h₀,add_zero,Q.kernel]
    exact field_kernel h T.property h₀
  obtain ⟨D,hD⟩ := descend q hs _ hk
  refine ⟨D,?_⟩
  funext i
  change D (q (X i)) = Q.π (lin H (T.val i)) + (u i).val
  rw [hD,Derivation.add_apply,field_X,show d (X i) = v i from mkDerivation_X _ _ _]
  simp only [q,AlgHom.comp_apply,map_add,linearForm_proj,he]

end TerminalGeometry.Terminal.Flow

end

end StabilizerLift

section StabilizerEquality

/-!
# Exact stabilizer and orbit dimensions on terminal profiles

All higher-order generator corrections are free, independently of
the linear part. The relation ideal contributes no linear terms.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ} {a : Space H} {A : LocalModel}

variable (h : Shape H r) (Q : QuotientMap a A)

include h in
theorem first_injective {v : Vec (embDim H)} (hv : Q.π (lin H v) ∈ powerSpace A 2) :
    v = 0 := by
  obtain ⟨p,hp,he⟩ := correction Q ⟨_,hv⟩
  have hk : lin H v - proj H p ∈ a.J := (Q.kernel _).mp (by rw [map_sub,he]; exact sub_self _)
  obtain ⟨f,hf⟩ := split_kernel h (a := a) (p := linearForm v-p)
    (by rw [map_sub,linearForm_proj]; exact hk)
  have h₁ : linearForm v ∈ variableIdeal (embDim H) ^ 2 := by
    rw [← sub_add_cancel (linearForm v) p,← sub_add_cancel (linearForm v - p) f.val.val]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) hp
    · exact Ideal.pow_le_pow_right (h.degree.trans (Nat.le_succ _)) hf
    exact Ideal.pow_le_pow_right h.degree (homogeneous_mem_variable_power f.val.property)
  have hz := component_zero_of_mem_variable_power h₁ (show 1 < 2 by decide)
  rw [homogeneousComponent_of_mem (linearForm_homogeneous v),if_pos rfl] at hz
  funext i
  rw [← read_linear v i,hz,map_zero]; rfl

include h in
theorem free_generators : Function.Injective (generatorSpace Q) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨T,u⟩ he
  have ht (i) : Q.π (lin H (T.val i)) + (u i).val = 0 := congrFun he i
  have hs : T = 0 := by
    apply Subtype.ext
    funext i
    apply first_injective h Q
    rw [eq_neg_of_add_eq_zero_left (ht i)]
    exact Submodule.neg_mem _ (u i).property
  subst T
  have hu : u = 0 := by
    funext i
    exact Subtype.ext (by simpa using ht i)
  rw [hu]
  rfl

include h in
theorem generator_range :
    LinearMap.range (generatorValues Q.π) = LinearMap.range (generatorSpace Q) := by
  apply le_antisymm
  · rintro _ ⟨D,rfl⟩
    obtain ⟨T,ht⟩ := Q.linear_parts D
    have hs := stabilizes h Q D T ht
    choose z hz he using ht
    refine ⟨(⟨T,hs⟩,fun i ↦ ⟨_,Q.in_square (hz i)⟩),?_⟩
    funext i
    exact (map_add Q.π _ _).symm.trans (he i).symm
  rintro _ ⟨⟨T,u⟩,rfl⟩
  exact lift_assignment h Q T u

def derivationCoordinates (h : Shape H r) :
    Derivation ℂ A.carrier A.carrier ≃ₗ[ℂ]
      (stabilizer a × (Fin (embDim H) → powerSpace A 2)) :=
  (LinearEquiv.ofInjective (generatorValues Q.π) (generatorValues_injective _ Q.onto)).trans
    ((LinearEquiv.ofEq _ _ (generator_range h Q)).trans
      (LinearEquiv.ofInjective (generatorSpace Q) (free_generators h Q)).symm)

include Q h in
theorem derivation_dimension (ha : HasHilbert A H) :
    finrank ℂ (Derivation ℂ A.carrier A.carrier) =
      finrank ℂ (stabilizer a) + embDim H * (H.drop 2).sum := by
  rw [(derivationCoordinates Q h).finrank_eq]
  simp [Module.finrank_prod,Module.finrank_pi_fintype,ha.power_rank]

include h in
theorem stabilizer_dimension {b : Classes H} (hp : classOf a = b) :
    fiberDimension b + finrank ℂ (stabilizer a) = embDim H ^ 2 := by
  obtain ⟨π,hs,hm,hk⟩ := projection_of_point hp
  let P : QuotientMap a b.out.val := ⟨π,hs,hk,hm⟩
  have he : fiberDimension (Quotient.mk (algebraIsomorphism H) b.out) +
      finrank ℂ (Derivation ℂ b.out.val.carrier b.out.val.carrier) =
        embDim H * radicalDim H := (intrinsic_dimensions b.out.property).2
  have hr : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa only [radicalDim,embDim,List.drop_one] using drop_sum_eq H 1
  rw [Quotient.out_eq,hr,mul_add,← sq,derivation_dimension h P b.out.property] at he
  omega

end TerminalGeometry.Terminal.Flow

end

end StabilizerEquality

section TerminalLine

/-!
# A presentation with one relation in its last degree
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} (h : Shape H 1)

def line {z : W H} (hz : z ≠ 0) : Space H :=
  h.present (Submodule.span ℂ {z}) (finrank_span_singleton hz)

@[simp] theorem plane_line {z : W H} (hz : z ≠ 0) :
    plane (h.line hz) = Submodule.span ℂ {z} :=
  h.plane_present _ _

theorem line_of_mem {a : Space H} {z : W H} (hz : z ≠ 0) (ha : z ∈ plane a) :
    h.line hz = a := by
  apply h.plane_injective
  rw [plane_line]
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) ?_
  intro w hw
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z,ha⟩ : plane a)
    (fun he ↦ hz (congrArg Subtype.val he))).mp (h.plane_dim a) ⟨w,hw⟩
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

theorem exists_line (a : Space H) : ∃ (z : W H) (hz : z ≠ 0), h.line hz = a := by
  have hn : plane a ≠ ⊥ := by
    intro he
    have hd := h.plane_dim a
    rw [he,finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨z,ha,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨z,hz,h.line_of_mem hz ha⟩

def point {z : W H} (hz : z ≠ 0) : Classes H := classOf (h.line hz)

theorem point_iff {z w : W H} (hz : z ≠ 0) (hw : w ≠ 0) :
    h.point hz = h.point hw ↔ ∃ (f : Move H) (c : ℂ), c ≠ 0 ∧ action f z = c • w := by
  rw [point,point,h.orbit_iff,plane_line,plane_line]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      ((hf z).mp (Submodule.mem_span_singleton_self z))
    refine ⟨f,c,fun he ↦ hz ((action f).map_eq_zero_iff.mp ?_),hc.symm⟩
    rw [← hc,he,zero_smul]
  rintro ⟨f,c,hc,he⟩
  refine ⟨f,fun x ↦ ?_⟩
  rw [← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) w,← he]
  simp only [Submodule.mem_span_singleton]
  refine exists_congr fun a ↦ ?_
  rw [← (action f).map_smul a z,(action f).injective.eq_iff]

end TerminalGeometry.Terminal.Shape

end

end TerminalLine

section TerminalMonomial

/-!
# The presentation dimension for every monomial relation plane

This includes the single-relation formula m(n-1) for support size m.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ} {a : Space H} {A : LocalModel}

def equationSpace (a : Space H) : Submodule ℂ (Poly (embDim H)) :=
  (relations a).map (homogeneousSubmodule (Fin (embDim H)) ℂ (lastDegree H)).subtype

theorem equations_iff (h : Shape H r) (T : Square (embDim H)) :
    T ∈ stabilizer a ↔
    ∀ p ∈ equationSpace a, fieldMap _ T p ∈ equationSpace a := by
  constructor
  · rintro ht _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg⟩ := invariant h ht ⟨f,hf⟩
    exact ⟨_,g.property,hg.symm⟩
  intro ht f
  obtain ⟨g,hg,he⟩ := ht _ ⟨_,f.property,rfl⟩
  change g.val = fieldMap _ T f.val.val at he
  rw [← he]
  exact (relation_mem _ _).mp hg

variable {D : Finset (Exponent (embDim H))}

theorem monomial_stabilizer (h : Shape H r) (he : equationSpace a = monomials D) :
    stabilizer a = LinearMap.ker (readBlocks D) := by
  ext T
  rw [equations_iff h,he,blocks_iff,LinearMap.mem_ker]
  constructor
  · intro h
    exact funext fun ij ↦ h ij.val ij.property
  intro e ij hij
  exact congrFun e ⟨ij,hij⟩

theorem monomial_dimension (h : Shape H r) (he : equationSpace a = monomials D) :
    fiberDimension (classOf a) = (blocks D).card := by
  have hd := stabilizer_dimension h (a := a) rfl
  rw [monomial_stabilizer h he] at hd
  exact Nat.add_right_cancel (hd.trans (blocks_rank D).symm)

theorem equation_line (h : Shape H 1) (p : Forms (embDim H) (lastDegree H))
    (hp : homogeneousEquiv H p ≠ 0) :
    equationSpace (h.line hp) = Submodule.span ℂ {p.val} := by
  rw [equationSpace,relations,h.plane_line,Submodule.map_span,Set.image_singleton]
  simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [Submodule.map_span,Set.image_singleton]
  rfl

theorem single_monomial (h : Shape H 1) (m : Exponent (embDim H))
    (p : Forms (embDim H) (lastDegree H)) (hm : p.val = unitMon m)
    (hp : homogeneousEquiv H p ≠ 0) :
    fiberDimension (h.point hp) = m.support.card * (embDim H-1) := by
  rw [← blocks_singleton]
  apply monomial_dimension h
  rw [equation_line,hm,monomials,Finset.coe_singleton,Set.image_singleton]

theorem one_relation (h : Shape H 1) {z : W H} (hz : z ≠ 0)
    (m : Exponent (embDim H)) (hm : ((homogeneousEquiv H).symm z).val = unitMon m) :
    fiberDimension (h.point hz) = m.support.card * (embDim H-1) := by
  have he := single_monomial h m _ hm (by simpa using hz)
  simpa only [LinearEquiv.apply_symm_apply] using he

theorem unit_letter {n : ℕ} (i : Fin n) :
    linearForm (basisVector i) = MvPolynomial.X i := by
  simp [linearForm,basisVector,Pi.single_apply]

theorem support_sum {n : ℕ} (m w : Exponent n) :
    (m+w).support = m.support ∪ w.support := by
  ext i
  simp [Finsupp.mem_support_iff]
  tauto

end TerminalGeometry.Terminal.Flow

end

end TerminalMonomial

section DualCoordinate

/-! A single equation and the coordinate on the last power of its polar quotient. -/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H K : HF} {A : LocalModel} {b : Space K}

theorem QuotientMap.top_mem (Q : QuotientMap b A) (v : W K) :
    Q.π v.val ∈ maximal A ^ lastDegree K := by
  rw [← Q.radical,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ v.property

variable (h : Paired H K) (s : Shape H 1) {z : W H} (hz : z ≠ 0)
  (Q : QuotientMap (h.opposite (s.line hz)) A)

set_option synthInstance.maxHeartbeats 80000

theorem Paired.dual_zero (v : W K) : Q.π v.val = 0 ↔ h.polar z v = 0 := by
  rw [Q.kernel]
  change v ∈ plane (h.opposite (s.line hz)) ↔ _
  rw [h.plane_opposite,s.plane_line,h.mem_perp]
  constructor
  · exact fun hs ↦ hs z (Submodule.subset_span rfl)
  intro hv w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [h.polar.map_smul,LinearMap.smul_apply,hv,smul_zero]

set_option maxHeartbeats 600000 in
theorem Paired.dual_coordinate :
    ∃ w : A.carrier, w ∈ maximal A ^ lastDegree K ∧ w ≠ 0 ∧
      ∀ v : W K, Q.π v.val = h.polar z v • w := by
  have hn : h.polar z ≠ 0 := fun he ↦ hz (h.polar.injective
    (he.trans h.polar.map_zero.symm))
  obtain ⟨u,hu⟩ : ∃ u, h.polar z u ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext he)
  let v := (h.polar z u)⁻¹ • u
  have hv : h.polar z v = 1 := by
    unfold v
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  refine ⟨Q.π v.val,Q.top_mem v,mt (h.dual_zero s hz Q v).mp (hv.trans_ne one_ne_zero),?_⟩
  intro x
  have he : Q.π (x - h.polar z x • v).val = 0 := by
    rw [h.dual_zero s hz,map_sub,map_smul,smul_eq_mul,hv,mul_one,sub_self]
  rwa [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,sub_eq_zero] at he

theorem Paired.powers_coordinate :
    ∃ w : A.carrier, w ∈ maximal A ^ lastDegree K ∧ w ≠ 0 ∧
      ∀ y : Vec (embDim K), Q.π (PlaneCubic.lin K y) ^ lastDegree K =
        sample (identifyVec h.letters.symm y) z • w := by
  obtain ⟨w,hm,hn,he⟩ := h.dual_coordinate s hz Q
  refine ⟨w,hm,hn,fun y ↦ ?_⟩
  rw [← map_pow,← h.polar_power]
  exact he (purePower K y)

end TerminalGeometry.Terminal

end

end DualCoordinate

section MonomialWeight

/-!
# Separating weights for a finite radical filtration

Use the exponent vector as a string of base-(e+2) digits, with total
degree in a more significant position. The score is additive on all
monomials, and injective through degree e.
-/

namespace TerminalGeometry.Monomial

abbrev Word (n : ℕ) := Multiset (Fin n)

variable {n e : ℕ} {a b : Word n}

private theorem digits_add (m : ℕ) (f g : Fin n → ℕ) :
    Nat.ofDigits m (List.ofFn fun i ↦ f i + g i) =
      Nat.ofDigits m (List.ofFn f) + Nat.ofDigits m (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,Nat.ofDigits_cons]
    rw [ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)]
    ring

def digits (e : ℕ) (a : Word n) : ℕ :=
  Nat.ofDigits (e+2) (List.ofFn fun i ↦ a.count i)

def weight (e : ℕ) (a : Word n) : ℕ := digits e a + (e+2)^n * a.card

theorem weight_add (e : ℕ) (a b : Word n) :
    weight e (a+b) = weight e a + weight e b := by
  simp only [weight,digits,Multiset.card_add,Multiset.count_add]
  rw [digits_add _ (fun i ↦ a.count i) (fun i ↦ b.count i)]
  ring

private theorem digits_small (ha : a.card ≤ e) :
    ∀ z ∈ List.ofFn (fun i ↦ a.count i), z < e + 2 := by
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  have := Multiset.count_le_card i a
  omega

theorem digits_lt (ha : a.card ≤ e) : digits e a < (e+2)^n := by
  simpa [digits] using Nat.ofDigits_lt_base_pow_length (by omega : 1 < e+2)
    (digits_small ha)

theorem degree_lt_weight (ha : a.card ≤ e) :
    weight e a < (e+2)^n * (a.card+1) := by
  rw [weight,mul_add,mul_one,add_comm (digits e a)]
  exact Nat.add_lt_add_left (digits_lt ha) _

theorem weight_bound (ha : a.card ≤ e) : weight e a < (e+2)^n * (e+1) :=
  (degree_lt_weight ha).trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ ha))

theorem card_le (hb : b.card ≤ e) (h : weight e a ≤ weight e b) : a.card ≤ b.card := by
  by_contra! hl
  have := (degree_lt_weight hb).trans_le (Nat.mul_le_mul_left ((e+2)^n) hl)
  exact h.not_gt (this.trans_le (Nat.le_add_left _ _))

theorem weight_injective (ha : a.card ≤ e) (hb : b.card ≤ e)
    (h : weight e a = weight e b) : a = b := by
  have hc := le_antisymm (card_le hb h.le) (card_le ha h.ge)
  rw [weight,weight,hc] at h
  have hd := Nat.ofDigits_inj_of_len_eq (by omega : 1 < e+2)
    (by simp) (digits_small ha) (digits_small hb) (Nat.add_right_cancel h)
  exact Multiset.ext.mpr (fun i ↦ congrFun (List.ofFn_injective hd) i)

end TerminalGeometry.Monomial

end MonomialWeight

section MonomialEvaluation

/-!
# Evaluation of monomials on a minimal generating tuple

The companion's truncated projection supplies exactly h₁ generators.
We pass to ordinary polynomials to work with the monomial ideal itself.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Monomial

variable {A : LocalModel} {H : HF} {n : ℕ}

def mon (w : Word n) : Poly n := MvPolynomial.monomial w.toFinsupp 1

@[simp] theorem mon_zero : mon (0 : Word n) = 1 := by
  simp [mon,MvPolynomial.monomial_zero']

@[simp] theorem mon_letter (i : Fin n) : mon {i} = MvPolynomial.X i := by
  rw [mon,Multiset.toFinsupp_singleton]
  rfl

theorem mon_add (u v : Word n) : mon (u+v) = mon u * mon v := by
  rw [mon,mon,mon,map_add,MvPolynomial.monomial_mul,one_mul]

theorem term (m : Fin n →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial m c = c • mon m.toMultiset := by
  rw [mon,Finsupp.toMultiset_toFinsupp,MvPolynomial.smul_monomial,smul_eq_mul,mul_one]

theorem scalar_zero {c : ℂ} (h : algebraMap ℂ A.carrier c ∈ maximal A) : c = 0 := by
  by_contra hn
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h))
    ((isUnit_iff_ne_zero.mpr hn).map _)

variable (g : Poly n →ₐ[ℂ] A.carrier)

theorem mem_power (hg : ∀ i, g (MvPolynomial.X i) ∈ maximal A) (w : Word n) :
    g (mon w) ∈ maximal A ^ w.card := by
  induction w using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | cons i w ih =>
    rw [Multiset.card_cons,← Multiset.singleton_add,mon_add,mon_letter,map_mul,pow_succ']
    exact Ideal.mul_mem_mul (hg i) ih

theorem positive_span (hg : Function.Surjective g)
    (h : ∀ i, g (MvPolynomial.X i) ∈ maximal A) :
    powerSpace A 1 ≤ Submodule.span ℂ ((g ∘ mon) '' {w | w ≠ 0}) := by
  let U := Submodule.span ℂ ((g ∘ mon) '' {w | w ≠ 0})
  have hm : U ≤ powerSpace A 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact Ideal.pow_le_pow_right (Multiset.card_pos.mpr hw) (mem_power g h w)
  have hall (p : Poly n) : ∃ c : ℂ, g p - algebraMap ℂ A.carrier c ∈ U := by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [term,map_smul]
      by_cases hz : m.toMultiset = 0
      · refine ⟨c,?_⟩
        rw [hz,mon_zero,map_one,Algebra.smul_def,mul_one,sub_self]
        exact zero_mem _
      refine ⟨0,?_⟩
      rw [map_zero,sub_zero]
      exact U.smul_mem c (Submodule.subset_span ⟨_,hz,rfl⟩)
    | add p q hp hq =>
      obtain ⟨c,hc⟩ := hp
      obtain ⟨d,hd⟩ := hq
      exact ⟨c+d,by rw [map_add,map_add,add_sub_add_comm]; exact add_mem hc hd⟩
  intro x hx
  obtain ⟨p,rfl⟩ := hg x
  obtain ⟨c,hc⟩ := hall p
  have he := sub_mem hx (hm hc)
  rw [sub_sub_cancel,powerSpace,pow_one] at he
  rw [scalar_zero (A := A) he,map_zero,sub_zero] at hc
  exact hc

theorem presentation (ha : HasHilbert A H) :
    ∃ g : Poly (embDim H) →ₐ[ℂ] A.carrier,
      Function.Surjective g ∧ ∀ i, g (MvPolynomial.X i) ∈ maximal A := by
  obtain ⟨f,hf,_,he⟩ := ha.exists_trunc_projection
  refine ⟨f.comp (Ideal.Quotient.mkₐ ℂ (cutoff H)),
    hf.comp (Ideal.Quotient.mkₐ_surjective ℂ (cutoff H)),fun i ↦ ?_⟩
  rw [← he]
  exact Ideal.mem_map_of_mem _ (truncVar_mem H i)

end TerminalGeometry.Monomial

end

end MonomialEvaluation

section ProjectionGenerators

/-! A spanning criterion for multiplication tables of arbitrary quotients. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {b : Space H} {a : Classes H} {A : LocalModel}

theorem quotient_point (h : classOf b = a) : Nonempty (QuotientMap b a.out.val) := by
  obtain ⟨π,hs,hm,hk⟩ := projection_of_point h
  exact ⟨π,hs,hk,hm⟩

namespace QuotientMap

variable (Q : QuotientMap b A)

theorem generators (S : Submodule ℂ A.carrier)
    (hX : ∀ i, Q.π (truncVar H i) ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) : powerSpace A 1 ≤ S := by
  let g := Q.π.comp (proj H)
  have hs : Function.Surjective g :=
    Q.onto.comp (Ideal.Quotient.mkₐ_surjective ℂ (cutoff H))
  refine (Monomial.positive_span g hs Q.in_radical).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨w,hw,rfl⟩
  change g (Monomial.mon w) ∈ S
  induction w using Multiset.induction_on with
  | empty => exact False.elim (hw rfl)
  | cons i w ih =>
    rw [← Multiset.singleton_add,Monomial.mon_add,Monomial.mon_letter,map_mul]
    by_cases h : w = 0
    · rw [h,Monomial.mon_zero,map_one,mul_one]
      exact hX i
    exact hm _ (hX i) _ (ih h)

end QuotientMap

end TerminalGeometry.Terminal

end

end ProjectionGenerators

section ProjectionTable

/-! Produce an integral table by checking the products on a spanning family. -/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Terminal
namespace TerminalGeometry.IntegralTable

variable {H : HF} {b : Space H} {a : Classes H}
variable {ι : Type} [FinEnum ι] (m : ι → ι → Entry ι)

theorem number_of_model (B : Basis ι ℂ (Vec (radicalDim H)))
    (h : ModelsLaw a.out.val (Words.table B (fun i j ↦ eval B (m i j)))) :
    (number m).Represents a := by
  obtain ⟨g,hg⟩ := (isomorphic_iff_lawOrbit h (rep_models a)).mp ⟨AlgEquiv.refl⟩
  let C := B.map g
  let e : ι ≃ Fin (FinEnum.card ι) := FinEnum.equiv
  refine ⟨C.reindex e, ?_⟩
  intro i j
  change _ = eval (C.reindex e) (rename e (m (e.symm i) (e.symm j)))
  have he : (C.reindex e) ∘ e = g.toLinearMap ∘ B := by
    ext k : 1
    simp [C]
  simp only [eval_rename, he, Basis.reindex_apply, C, Basis.map_apply, ← hg, Words.table_apply]
  exact map_eval g.toLinearMap B _

theorem of_quotient (Q : QuotientMap b a.out.val)
    (hd : FinEnum.card ι = radicalDim H) (v : ι → a.out.val.carrier)
    (hv : ∀ i, v i ∈ maximal a.out.val)
    (hX : ∀ i, Q.π (truncVar H i) ∈ Set.range v)
    (hm : ∀ i j, v i * v j = eval v (m i j)) :
    (number m).Represents a := by
  classical
  letI : Fintype ι := Fintype.ofEquiv (Fin (FinEnum.card ι)) FinEnum.equiv.symm
  let e : ι ≃ Fin (radicalDim H) := Fintype.equivFinOfCardEq
    (FinEnum.card_eq_fintypeCard.symm.trans hd)
  let B := (Pi.basisFun ℂ (Fin (radicalDim H))).reindex e.symm
  let f := B.constr ℂ v
  have hf (i) : f (B i) = v i := Basis.constr_basis _ _ _ _
  have hs (i j) : f (eval B (m i j)) = f (B i) * f (B j) := by
    rw [map_eval,show f ∘ B = v by funext k; exact hf k,hf,hf,hm]
  apply number_of_model m B
  refine Words.models B f ?_ (by simp [a.out.property.power_rank,radicalDim]) ?_
  · have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
      rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
    apply le_antisymm
    · rw [he,Submodule.span_le,powerSpace,pow_one]
      rintro _ ⟨i,rfl⟩
      change f (B i) ∈ maximal a.out.val
      rw [hf]
      exact hv i
    apply Q.generators
    · intro i
      obtain ⟨k,hk⟩ := hX i
      exact ⟨B k,(hf k).trans hk⟩
    apply Submodule.mul_le.mp
    conv_lhs => rw [he,Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨_,hs i j⟩
  intro i j
  rw [Words.table_apply]
  exact hs i j

end TerminalGeometry.IntegralTable

end

end ProjectionTable
