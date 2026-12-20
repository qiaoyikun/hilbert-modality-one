import HilbertModality.TangentCount
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Real.Cardinality

/-! Extending partial derivations by adjoining one complex number at a time. -/
noncomputable section
namespace HilbertModality.Infinitesimal
open Polynomial TrivSqZeroExt

abbrev Dual := TrivSqZeroExt ℂ ℂ

def lift (x v : ℂ) : Dual := (x,v)

def first (S : Subring Dual) : S →+* ℂ :=
  (fstHom ℂ ℂ ℂ).toRingHom.comp S.subtype

def Clean (S : Subring Dual) := Function.Injective (first S)

def base (S : Subring Dual) (x : ℂ) : S[X] →+* ℂ := eval₂RingHom (first S) x
def jet (S : Subring Dual) (x v : ℂ) : S[X] →+* Dual := eval₂RingHom S.subtype (lift x v)

section
variable {S : Subring Dual} {x v : ℂ}

theorem base_C (a : S) : base S x (C a) = first S a := eval₂_C _ _
theorem jet_C (a : S) : jet S x v (C a) = (a : Dual) := eval₂_C _ _
theorem base_X : base S x Polynomial.X = x := eval₂_X _ _
theorem jet_X : jet S x v Polynomial.X = lift x v := eval₂_X _ _

set_option synthInstance.maxHeartbeats 80000 in
theorem jet_first (f : S[X]) : (jet S x v f).fst = base S x f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add (jet S x v),map_add (base S x),fst_add,hf,hg]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,base_C,jet_C,jet_X,base_X,
      fst_mul,fst_pow]
    rfl

set_option synthInstance.maxHeartbeats 80000 in
theorem jet_second (f : S[X]) :
    (jet S x v f).snd = (jet S x 0 f).snd + v * base S x (derivative f) := by
  induction f using Polynomial.induction_on with
  | C a => simp [jet_C]
  | add f g hf hg =>
    simp only [map_add,fst_add,snd_add,hf,hg];ring
  | monomial n a hf =>
    rw [pow_succ,← mul_assoc]
    rw [derivative_mul,derivative_X,map_add,map_mul (base S x),base_X,mul_one,
      map_mul (jet S x v),map_mul (jet S x 0),jet_X,jet_X,snd_mul,snd_mul,hf,
      jet_first,jet_first]
    simp only [lift,fst_mk,snd_mk,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring

end

section
variable {R : Type} [CommRing R] [IsDomain R] {f g : R[X]}

/-- Cancel the highest term without passing to a fraction field. -/
theorem lower_degree (hf : f ≠ 0) (hg : g ≠ 0) (hle : f.natDegree ≤ g.natDegree) :
    (g * C f.leadingCoeff - f * C g.leadingCoeff *
      Polynomial.X^(g.natDegree-f.natDegree)).degree < g.degree := by
  have ha := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  have hb := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)
  have hd : (g * C f.leadingCoeff).degree = g.degree := by
    rw [degree_mul,degree_C (leadingCoeff_ne_zero.mpr hf),add_zero]
  rw [← hd]
  apply degree_sub_lt _ (mul_ne_zero hg ha)
  · simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one,one_mul,mul_comm]
  rw [hd,degree_eq_natDegree hg,
    degree_eq_natDegree (mul_ne_zero (mul_ne_zero hf hb) (pow_ne_zero _ X_ne_zero)),
    natDegree_mul (mul_ne_zero hf hb) (pow_ne_zero _ X_ne_zero),natDegree_mul hf hb,
    natDegree_X_pow,natDegree_C]
  congr 1
  omega

end

variable {S : Subring Dual} {x v : ℂ}

theorem cancel (a b : Dual) (ha : a.fst ≠ 0) (h : b*a = 0) : b = 0 := by
  have hb := congrArg TrivSqZeroExt.fst h
  rw [fst_mul,fst_zero] at hb
  have hh := (mul_eq_zero.mp hb).resolve_right ha
  have hd := congrArg TrivSqZeroExt.snd h
  rw [snd_mul,snd_zero,hh,zero_smul,zero_add,MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at hd
  exact TrivSqZeroExt.ext hh ((mul_eq_zero.mp hd).resolve_right ha)

theorem descend (h : Clean S) {f : S[X]} (hf : f ≠ 0) (he : base S x f = 0)
    (hm : ∀ g : S[X], g ≠ 0 → base S x g = 0 → f.natDegree ≤ g.natDegree)
    (hz : jet S x v f = 0) (g : S[X]) (hg : base S x g = 0) : jet S x v g = 0 := by
  letI := Function.Injective.isDomain (first S) h
  by_cases hn : g = 0
  · rw [hn,map_zero]
  let a := g * C f.leadingCoeff - f * C g.leadingCoeff *
    Polynomial.X^(g.natDegree-f.natDegree)
  have ha : base S x a = 0 := by
    simp only [a,map_sub,map_mul,hg,he,zero_mul,sub_zero]
  have hb : jet S x v a = 0 := by
    by_cases hd : a = 0
    · rw [hd,map_zero]
    exact descend h hf he hm hz a ha
  simp only [a,map_sub,map_mul,hz,zero_mul,sub_zero,jet_C] at hb
  apply cancel _ _ _ hb
  change first S f.leadingCoeff ≠ 0
  exact fun hh ↦ (leadingCoeff_ne_zero.mpr hf) (h (hh.trans (map_zero (first S)).symm))
termination_by g.natDegree
decreasing_by
  letI := Function.Injective.isDomain (first S) h
  exact natDegree_lt_natDegree hd (lower_degree hf hn (hm _ hn hg))

theorem clean_iff : Clean S ↔ ∀ z ∈ S, (z : Dual).fst = 0 → z = 0 := by
  rw [Clean,injective_iff_map_eq_zero]
  exact ⟨fun h z hz e ↦ congrArg Subtype.val (h ⟨z,hz⟩ e),
    fun h z e ↦ Subtype.ext (h z z.property e)⟩

theorem clean_range (h : ∀ g : S[X], base S x g = 0 → jet S x v g = 0) :
    Clean (jet S x v).range := by
  rw [clean_iff]
  rintro _ ⟨g,rfl⟩ e
  rw [jet_first] at e
  exact h _ e

theorem jet_le : S ≤ (jet S x v).range :=
  fun z h ↦ ⟨C (⟨z,h⟩ : S),jet_C _⟩

theorem jet_mem : lift x v ∈ (jet S x v).range := ⟨Polynomial.X,jet_X⟩

theorem extend (h : Clean S) (x : ℂ) : ∃ v, Clean (jet S x v).range := by
  classical
  by_cases ht : ∃ n, ∃ f : S[X], f ≠ 0 ∧ base S x f = 0 ∧ f.natDegree = n
  · obtain ⟨f,hf,he,hd⟩ := Nat.find_spec ht
    have hm : ∀ g : S[X], g ≠ 0 → base S x g = 0 → f.natDegree ≤ g.natDegree :=
      fun g h₁ h₂ ↦ hd.trans_le (Nat.find_min' ht ⟨g,h₁,h₂,rfl⟩)
    have hp : f.natDegree ≠ 0 := by
      intro hn
      obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hn
      rw [← hc,base_C] at he
      exact hf (hc.symm.trans (by rw [h (he.trans (map_zero _).symm),map_zero]))
    letI : NoZeroSMulDivisors ℕ S := Function.Injective.noZeroSMulDivisors
      (first S) h (map_zero _) (fun i a ↦ map_nsmul (first S) i a)
    have hu : base S x (derivative f) ≠ 0 := by
      intro hu
      exact (natDegree_derivative_lt hp).not_ge
        (hm _ (fun hh ↦ hp (natDegree_eq_zero_of_derivative_eq_zero hh)) hu)
    refine ⟨-(jet S x 0 f).snd / base S x (derivative f),
      clean_range (descend h hf he hm ?_)⟩
    apply TrivSqZeroExt.ext
    · rw [jet_first,he,fst_zero]
    rw [jet_second,div_mul_cancel₀ _ hu,add_neg_cancel,snd_zero]
  refine ⟨0,clean_range ?_⟩
  intro g hg
  have ha : g = 0 := by
    by_contra hn
    exact ht ⟨_,g,hn,hg,rfl⟩
  rw [ha,map_zero]

/-- A complex derivation over the prime field. -/
def Leibniz (D : ℂ →+ ℂ) : Prop :=
  ∀ x y, D (x*y) = D x * y + x * D y

theorem realize (h : Clean S) :
    ∃ D : ℂ →+ ℂ, Leibniz D ∧ ∀ z ∈ S, D (z : Dual).fst = z.snd := by
  have step : ∀ c ⊆ {T : Subring Dual | Clean T}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ T ∈ {T : Subring Dual | Clean T}, ∀ z ∈ c, z ≤ T := by
    intro c hc hchain y hy
    letI : Nonempty c := ⟨⟨y,hy⟩⟩
    refine ⟨⨆ t : c, t.val,?_,fun z hz ↦ le_iSup Subtype.val (⟨z,hz⟩ : c)⟩
    apply clean_iff.mpr
    intro z hz
    obtain ⟨t,ht⟩ := (Subring.mem_iSup_of_directed hchain.directedOn.directed_val).mp hz
    exact clean_iff.mp (hc t.property) _ ht
  obtain ⟨T,hT,hM⟩ := zorn_le_nonempty₀ _ step _ h
  have all : ∀ x, ∃ v, lift x v ∈ T := by
    intro x
    obtain ⟨v,hv⟩ := extend hM.1 x
    exact ⟨v,hM.2 hv jet_le jet_mem⟩
  choose d hd using all
  have val : ∀ z ∈ T, d (z : Dual).fst = z.snd := by
    intro z hz
    have inj : Clean T := hM.1
    have he : lift z.fst (d z.fst) = z :=
      congrArg Subtype.val (inj (a₁ := ⟨_,hd z.fst⟩)
        (a₂ := ⟨_,hz⟩) rfl)
    exact congrArg TrivSqZeroExt.snd he
  let D : ℂ →+ ℂ := {
    toFun := d
    map_zero' := val 0 T.zero_mem
    map_add' := fun a b ↦ val _ (T.add_mem (hd a) (hd b)) }
  refine ⟨D,?_,fun z hz ↦ val _ (hT hz)⟩
  intro x y
  have e := val _ (T.mul_mem (hd x) (hd y))
  rw [snd_mul,smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,add_comm] at e
  exact e

theorem avoid (h : Clean S) [Countable S] :
    ∃ N : Set ℂ, N.Countable ∧ ∀ x ∉ N, Clean (jet S x 1).range := by
  classical
  letI : Countable (AddMonoidAlgebra S ℕ) := inferInstanceAs (Countable (ℕ →₀ S))
  letI : Countable S[X] := (Polynomial.toFinsuppIso S).injective.countable
  refine ⟨⋃ f : S[X], {x | x ∈ (f.map (first S)).roots},
    Set.countable_iUnion fun _ ↦ (Multiset.finite_toSet _).countable,?_⟩
  intro x hx
  apply clean_range
  intro g hg
  by_cases he : g = 0
  · rw [he,map_zero]
  have hu : g.map (first S) ≠ 0 := by
    intro hh
    exact he (Polynomial.map_injective _ h (hh.trans (Polynomial.map_zero _).symm))
  apply False.elim
  apply hx
  apply Set.mem_iUnion.mpr
  refine ⟨g,(mem_roots hu).mpr ?_⟩
  rw [IsRoot,eval_map]
  exact hg

/-- Outside a countable set, a coefficient can move while all the listed values stay fixed. -/
theorem separate {ι : Type} [Countable ι] (t : ι → ℂ) :
    ∃ N : Set ℂ, N.Countable ∧ ∀ x ∉ N, ∃ D : ℂ →+ ℂ,
      Leibniz D ∧ (∀ i, D (t i) = 0) ∧ D x = 1 := by
  let f := (inlHom ℂ ℂ).comp (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) t)
  letI : Countable (MvPolynomial ι ℤ) :=
    inferInstanceAs (Countable ((ι →₀ ℕ) →₀ ℤ))
  letI : Countable f.range := (Set.countable_range f).to_subtype
  have hc : Clean f.range := by
    apply clean_iff.mpr
    rintro _ ⟨p,rfl⟩ he
    exact TrivSqZeroExt.ext he rfl
  obtain ⟨N,hN,hs⟩ := avoid hc
  refine ⟨N,hN,?_⟩
  intro x hx
  obtain ⟨D,hD,hv⟩ := realize (hs x hx)
  refine ⟨D,hD,?_,hv _ jet_mem⟩
  intro i
  apply hv (lift (t i) 0)
  apply jet_le
  refine ⟨MvPolynomial.X i,?_⟩
  rw [show f = _ from rfl,RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
  rfl
end HilbertModality.Infinitesimal
