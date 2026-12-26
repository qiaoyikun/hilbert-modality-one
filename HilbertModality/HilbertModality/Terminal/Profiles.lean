import HilbertModality.AlgebraicSystem
import HilbertModality.CubicHyperplane
import HilbertModality.ExtraOrbit
import HilbertModality.Full
import HilbertModality.Generators
import HilbertModality.IdealGeometry
import HilbertModality.Terminal.Forms
import HilbertModality.Terminal.PlaneCost
import HilbertModality.Words
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.Polynomial.UniqueFactorization

section TerminalProfile

/-!
# Full growth before a last degree of arbitrary size
-/

open HilbertModality
namespace TerminalGeometry.Terminal

def lower (n d : ℕ) : HF := (List.range d).map (monomialCount n)
def profile (n d q : ℕ) : HF := lower n d ++ [q]

variable {n d q i : ℕ}

@[simp] theorem lower_length (n d) : (lower n d).length = d := by simp [lower]

@[simp] theorem degree (n d q) : lastDegree (profile n d q) = d := by
  simp [lastDegree,profile]

theorem coeff_lt (n q) (hi : i < d) :
    coeff (profile n d q) i = monomialCount n i := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [profile]; omega)]
  simp only [profile,List.getElem_append_left (by simpa using hi : i < (lower n d).length)]
  simp [lower]

theorem last (n d q) : coeff (profile n d q) d = q := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [profile])]
  simp [profile,List.getElem_append_right]

theorem emb (n q) (hd : 2 ≤ d) : embDim (profile n d q) = n := by
  rw [embDim,coeff_lt n q hd]
  simp [monomialCount]

theorem head (n q) (hd : 2 ≤ d) : (profile n d q).head? = some 1 := by
  have h := coeff_lt n q (show 0 < d by omega)
  rw [coeff,List.getD_eq_getElem _ _ (by simp [profile])] at h
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [profile]),h]
  simp [monomialCount]

theorem well (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) :
    wellFormed (profile n d q) = true := by
  rw [wellFormed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨head n q hd,fun x hx ↦ decide_eq_true ?_⟩
  have hm := List.mem_of_mem_tail hx
  rcases List.mem_append.mp hm with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Nat.choose_pos (by omega)
  simpa using (List.mem_singleton.mp h).symm ▸ hq

theorem full (hn : 0 < n) (hd : 2 ≤ d) :
    f1 (profile n d (monomialCount n d)) = true := by
  simp only [f1,emb _ _ hd,degree,head _ _ hd,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true,List.mem_range]
  refine ⟨⟨⟨hn,by omega⟩,trivial⟩,fun i hi ↦ ?_⟩
  rcases (show i+1 ≤ d from hi).eq_or_lt with he|he
  · rw [he,last]
  exact coeff_lt _ _ he

theorem tail_sum (n q) (h : i ≤ d) :
    ((profile n d q).drop i).sum = ((lower n d).drop i).sum + q := by
  rw [profile,List.drop_append_of_le_length (by simpa using h),List.sum_append]
  simp

end TerminalGeometry.Terminal

end TerminalProfile

section TerminalTrunc

/-!
# Last-layer ranks and their invariance under a change of truncation
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Terminal

variable {H K : HF}

abbrev W (H : HF) := power H (lastDegree H)
def lastSize (H : HF) := (H.drop (lastDegree H)).sum

/-- The same constant defect in the rank of each positive power. -/
structure Shape (H : HF) (r : ℕ) : Prop where
  well : wellFormed H = true
  degree : 2 ≤ lastDegree H
  ranks : ∀ i : ℕ, 1 ≤ i → i ≤ lastDegree H →
    finrank ℂ (power H i) = (H.drop i).sum + r

structure Paired (H K : HF) : Prop where
  letters : embDim H = embDim K
  degree : lastDegree H = lastDegree K
  left : Shape H (lastSize K)
  right : Shape K (lastSize H)

theorem Paired.flip (h : Paired H K) : Paired K H :=
  ⟨h.letters.symm,h.degree.symm,h.right,h.left⟩

theorem Shape.size {r : ℕ} (h : Shape H r) :
    finrank ℂ (W H) = lastSize H + r :=
  h.ranks _ (by have := h.degree; omega) le_rfl

private def agree {n m d e : ℕ} (h : n = m) (k : d = e) :
    (Poly n ⧸ variableIdeal n ^ (d+1)) ≃ₐ[ℂ] (Poly m ⧸ variableIdeal m ^ (e+1)) := by
  subst n d
  exact AlgEquiv.refl

def truncEquiv (hn : embDim H = embDim K) (hd : lastDegree H = lastDegree K) :
    Trunc H ≃ₐ[ℂ] Trunc K := agree hn hd

theorem carries_plus (f : Trunc H ≃ₐ[ℂ] Trunc K) {x : Trunc H} (hx : x ∈ plusIdeal H) :
    f x ∈ plusIdeal K := by
  have := nontrivial_trunc K
  exact mem_plusIdeal_of_not_isUnit ((isNilpotent_of_mem_plusIdeal hx).map f).not_isUnit

theorem carries_power (f : Trunc H ≃ₐ[ℂ] Trunc K) (i : ℕ) :
    (power H i).map f.toLinearEquiv.toLinearMap = power K i := by
  have h : Ideal.map f.toRingEquiv.toRingHom (plusIdeal H) = plusIdeal K := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact carries_plus f hx
    exact fun hy ↦ ⟨_,carries_plus f.symm hy,f.apply_symm_apply _⟩
  ext y
  change (∃ x ∈ plusIdeal H ^ i, f x = y) ↔ y ∈ plusIdeal K ^ i
  rw [← h,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
  rfl

theorem same_ranks (hn : embDim H = embDim K) (hd : lastDegree H = lastDegree K) (i : ℕ) :
    finrank ℂ (power H i) = finrank ℂ (power K i) := by
  let f := truncEquiv hn hd
  rw [← carries_power f i]
  exact (Submodule.equivMapOfInjective _ f.toLinearEquiv.injective (power H i)).finrank_eq


variable {n d q r : ℕ}

@[simp] theorem last_size (n d q) : lastSize (profile n d q) = q := by
  rw [lastSize,degree,tail_sum _ _ le_rfl,
    List.drop_eq_nil_of_le (by simp : (lower n d).length ≤ d)]
  simp

theorem shape (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hs : q + r = monomialCount n d) : Shape (profile n d q) r := by
  refine ⟨well hn hd hq,by rwa [degree],fun i _ hi ↦ ?_⟩
  rw [degree] at hi
  have he := same_ranks ((emb n q hd).trans (emb n (monomialCount n d) hd).symm)
    (by simp) i
  rw [he,rank_full (full hn hd),tail_sum _ _ hi,tail_sum _ _ hi,← hs,Nat.add_assoc]

theorem paired (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) (hr : 0 < r)
    (hs : q + r = monomialCount n d) : Paired (profile n d q) (profile n d r) := by
  refine ⟨(emb _ _ hd).trans (emb _ _ hd).symm,by simp,?_,?_⟩
  · rw [last_size]
    exact shape hn hd hq hs
  rw [last_size]
  exact shape hn hd hr ((Nat.add_comm _ _).trans hs)

end TerminalGeometry.Terminal

end

end TerminalTrunc

section TerminalForms

/-!
# Homogeneous coefficients on the truncation

For i at most the cutoff degree, the i-th component of any lift is
independent of the lift. Evaluation separates the last layer.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal

variable {H : HF} {i : ℕ}

theorem projects (z : Trunc H) : ∃ p, proj H p = z :=
  Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) z

theorem lift_component (hi : i ≤ lastDegree H) {p q : Poly (embDim H)}
    (he : proj H p = proj H q) : homogeneousComponent i p = homogeneousComponent i q := by
  rw [← sub_eq_zero,← map_sub]
  have h : p-q ∈ cutoff H := Ideal.Quotient.eq.mp he
  exact component_zero_of_mem_variable_power h (by omega)

def part (hi : i ≤ lastDegree H) : Trunc H →ₗ[ℂ] Poly (embDim H) where
  toFun z := homogeneousComponent i (projects z).choose
  map_add' x y := by
    rw [← map_add]
    exact lift_component hi (by rw [(projects _).choose_spec,map_add,
      (projects _).choose_spec,(projects _).choose_spec])
  map_smul' c x := by
    change _ = c • homogeneousComponent i (projects x).choose
    rw [← map_smul]
    exact lift_component hi (by rw [(projects _).choose_spec,map_smul,(projects _).choose_spec])

theorem part_proj (hi : i ≤ lastDegree H) (p : Poly (embDim H)) :
    part hi (proj H p) = homogeneousComponent i p :=
  lift_component hi (projects (proj H p)).choose_spec

theorem last_recover (z : W H) :
    proj H (part (le_refl (lastDegree H)) z.val) = z.val := by
  obtain ⟨p,hp,he⟩ := PlaneCubic.top (H := H) rfl z.property
  rw [← he,part_proj,homogeneousComponent_of_mem hp,if_pos rfl]

def sample (v : Vec (embDim H)) : Dual ℂ (W H) :=
  (aeval v).toLinearMap.comp ((part (le_refl (lastDegree H))).comp (W H).subtype)

theorem sample_separates {z w : W H} (h : ∀ v, sample (H := H) v z = sample (H := H) v w) :
    z = w := by
  apply Subtype.ext
  rw [← last_recover z,← last_recover w]
  apply congrArg
  apply MvPolynomial.funext
  intro v
  exact h v

def linearForm {n : ℕ} (x : Vec n) : Poly n := ∑ i, x i • MvPolynomial.X i

theorem linearForm_homogeneous {n : ℕ} (x : Vec n) :
    (linearForm x).IsHomogeneous 1 := by
  apply (homogeneousSubmodule (Fin n) ℂ 1).sum_mem
  exact fun i _ ↦ (homogeneousSubmodule (Fin n) ℂ 1).smul_mem _ (isHomogeneous_X ℂ i)

theorem linearForm_proj (x : Vec (embDim H)) : proj H (linearForm x) = lin H x := by
  conv_rhs => rw [← expand x]
  simp only [linearForm,map_sum,map_smul,lin_basis]
  rfl

end TerminalGeometry.Terminal

end

end TerminalForms

section FlowForms

/-!
# Homogeneous forms in any degree

Use the multiset description of the exponents also used for monomial ideals.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

abbrev Forms (n d : ℕ) := ↥(homogeneousSubmodule (Fin n) ℂ d)

abbrev Exponents (n d : ℕ) := {e : Fin n →₀ ℕ | e.degree = d}

def multisetEquiv (n d : ℕ) : _root_.Sym (Fin n) d ≃ ↥(Exponents n d) :=
  _root_.Sym.equivNatSum (Fin n) d

theorem forms_size (n d : ℕ) :
    FiniteDimensional ℂ (Forms n d) ∧ finrank ℂ (Forms n d) = monomialCount n d := by
  letI := Fintype.ofEquiv _ (multisetEquiv n d)
  unfold Forms
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e := Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) (Exponents n d)
  refine ⟨e.symm.finiteDimensional,?_⟩
  change finrank ℂ (Finsupp.supported ℂ ℂ (Exponents n d)) = _
  rw [e.finrank_eq,Module.finrank_finsupp_self,← Fintype.card_congr (multisetEquiv n d),
    _root_.Sym.card_sym_eq_choose,Fintype.card_fin]
  rfl

instance (n d : ℕ) : FiniteDimensional ℂ (Forms n d) := (forms_size n d).1

theorem vector_size (n d r : ℕ) :
    finrank ℂ (Fin r → Forms n d) = r * monomialCount n d := by
  simp [Module.finrank_pi_fintype,(forms_size n d).2]

def timesLinear {L : Poly n} (hl : L.IsHomogeneous 1) (d r : ℕ) :
    (Fin r → Forms n d) →ₗ[ℂ] (Fin r → Forms n (d+1)) where
  toFun f i := ⟨(f i).val * L, (mem_homogeneousSubmodule d _).mp (f i).property |>.mul hl⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (smul_mul_assoc _ _ _)

theorem timesLinear_injective {L : Poly n} (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (d r : ℕ) :
    Function.Injective (timesLinear hl d r) := by
  intro f g h
  exact funext fun i ↦ Subtype.ext (mul_right_cancel₀ hn (congrArg Subtype.val (congrFun h i)))

end TerminalGeometry.Terminal.Flow

end

end FlowForms

section FlowCoordinates

/-!
# Coordinate projections for tuples of forms

On a linear space of tuples of homogeneous forms, some collection of
monomial coefficients gives linear coordinates.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

def formCoeffs (n d : ℕ) : Forms n d →ₗ[ℂ] (↥(Exponents n d) → ℂ) where
  toFun f m := MvPolynomial.coeff m.val f.val
  map_add' _ _ := funext fun _ ↦ MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ ↦ MvPolynomial.coeff_smul _ _ _

theorem coeffs_injective (n d : ℕ) : Function.Injective (formCoeffs n d) := by
  intro f g h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree = d
  · exact congrFun h ⟨m,hm⟩
  rw [((mem_homogeneousSubmodule d _).mp f.property).coeff_eq_zero hm,
    ((mem_homogeneousSubmodule d _).mp g.property).coeff_eq_zero hm]

def tupleCoeffs (n d r : ℕ) :
    (Fin r → Forms n d) →ₗ[ℂ] (Fin r × ↥(Exponents n d) → ℂ) where
  toFun f u := formCoeffs n d (f u.1) u.2
  map_add' _ _ := funext fun _ ↦ MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ ↦ MvPolynomial.coeff_smul _ _ _

theorem coefficients_determine (S : Submodule ℂ (Fin r → Forms n d)) :
    ∃ j : Fin (finrank ℂ S) → Fin r × ↥(Exponents n d),
    ∀ f ∈ S, ∀ g ∈ S, (∀ i, tupleCoeffs _ _ _ f (j i) = tupleCoeffs _ _ _ g (j i)) → f = g := by
  letI := Fintype.ofEquiv _ (multisetEquiv n d)
  let L := (tupleCoeffs n d r).comp S.subtype
  have hi : Function.Injective L := by
    intro f g h
    exact Subtype.ext (funext fun i ↦ coeffs_injective n d (funext fun m ↦ congrFun h (i,m)))
  obtain ⟨j,e,he⟩ := Coordinates.projections (V := ↥S) (ι := Fin r × ↥(Exponents n d)) L hi
  refine ⟨j,fun f hf g hg h ↦ ?_⟩
  have h' : e ⟨f,hf⟩ = e ⟨g,hg⟩ := by
    funext i
    rw [he,he]
    exact h i
  exact congrArg Subtype.val (e.injective h')

end TerminalGeometry.Terminal.Flow

end

end FlowCoordinates

section FlowLinear

/-!
# Linear divisors

A linear form that divides another linear form is a scalar factor.
We use total degree so that no choice of new variables is needed.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

variable {L f : Poly n}

theorem degree_bound (h : L ∣ f) (hf : f ≠ 0) :
    totalDegree L ≤ totalDegree f := by
  obtain ⟨g,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)]
  exact Nat.le_add_right _ _

theorem of_degree_zero (hf : f ≠ 0) (h : totalDegree f = 0) : IsUnit f := by
  have he := totalDegree_eq_zero_iff_eq_C.mp h
  have hn : MvPolynomial.coeff 0 f ≠ 0 := by
    intro e
    exact hf (he.trans (C_eq_zero.mpr e))
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map C

theorem linear_prime (h : L.IsHomogeneous 1) (hn : L ≠ 0) : Prime L := by
  have he := h.totalDegree hn
  apply Irreducible.prime
  constructor
  · intro hu
    have ht := degree_bound (hu.dvd (a := (1 : Poly n))) one_ne_zero
    rw [totalDegree_one,he] at ht
    omega
  intro a b hab
  rw [hab] at he hn
  have ha := left_ne_zero_of_mul hn
  have hb := right_ne_zero_of_mul hn
  rw [totalDegree_mul_of_isDomain ha hb] at he
  by_cases hz : totalDegree a = 0
  · exact Or.inl (of_degree_zero ha hz)
  exact Or.inr (of_degree_zero hb (by omega))

theorem linear_dvd (h : L.IsHomogeneous 1) (hf : f.IsHomogeneous 1)
    (hd : L ∣ f) : ∃ c : ℂ, f = c • L := by
  by_cases hz : f = 0
  · exact ⟨0,by rw [zero_smul,hz]⟩
  obtain ⟨g,rfl⟩ := hd
  have hl := left_ne_zero_of_mul hz
  have he := hf.totalDegree hz
  rw [totalDegree_mul_of_isDomain hl (right_ne_zero_of_mul hz),h.totalDegree hl] at he
  refine ⟨MvPolynomial.coeff 0 g,?_⟩
  rw [smul_eq_C_mul,← totalDegree_eq_zero_iff_eq_C.mp (show totalDegree g = 0 by omega),mul_comm]

theorem degree_linear_pow (h : L.IsHomogeneous 1) (hn : L ≠ 0) (m : ℕ) :
    totalDegree (L ^ m) = m := by
  simpa using (h.pow m).totalDegree (pow_ne_zero m hn)

end TerminalGeometry.Terminal.Flow

end

end FlowLinear

section MovingHyperplane

/-!
# Restriction to a moving hyperplane

If a derivation preserves a subspace of polynomials vanishing on L = 0
and moves that hyperplane, the whole subspace vanishes. No bound on the
number of equations or their degrees is needed.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

variable {L f : Poly n} {D : Derivation ℂ (Poly n) (Poly n)}

theorem raise_order (hl : Prime L) (hm : ¬ L ∣ D L) (k : ℕ)
    (hf : L ^ (k+1) ∣ f) (hd : L ^ (k+1) ∣ D f) :
    L ^ (k+2) ∣ f := by
  obtain ⟨g,rfl⟩ := hf
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,dvd_add_right (dvd_mul_right _ _),
    D.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul] at hd
  have he : IsUnit ((↑(k+1 : ℕ)) : Poly n) := by
    rw [← map_natCast (C : ℂ →+* Poly n)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).map C
  rw [pow_succ,show g * ((↑(k+1 : ℕ) : Poly n) * (L ^ k * D L)) =
    L ^ k * (↑(k+1 : ℕ) * (D L * g)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero k hl.ne_zero),he.dvd_mul_left] at hd
  rw [pow_succ L (k+1)]
  exact mul_dvd_mul_left _ ((hl.dvd_or_dvd hd).resolve_left hm)

theorem hyperplane_zero (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (hm : ¬ L ∣ D L)
    (S : Submodule ℂ (Poly n)) (hd : ∀ f ∈ S, D f ∈ S)
    (h : ∀ f ∈ S, L ∣ f) : S = ⊥ := by
  have hi (k : ℕ) : ∀ f ∈ S, L ^ (k+1) ∣ f := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      exact fun f hf ↦ raise_order (linear_prime hl hn) hm k (ih f hf) (ih _ (hd f hf))
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  have := degree_bound (hi (totalDegree f) f hf) hne
  rw [degree_linear_pow hl hn] at this
  omega

end TerminalGeometry.Terminal.Flow

end

end MovingHyperplane

section FlowSystem

/-!
# Linear systems on homogeneous forms

Fix a derivation D and a matrix B. The solutions of D f = B f
are determined by their restriction to a hyperplane moved by D.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

abbrev Square (r : ℕ) := Fin r → Fin r → ℂ

def solutions (D : Derivation ℂ (Poly n) (Poly n)) (B : Square r) (d : ℕ) :
    Submodule ℂ (Fin r → Forms n d) where
  carrier := {f | ∀ i, D (f i).val = ∑ j, B i j • (f j).val}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i
    simp only [Pi.add_apply,Submodule.coe_add,map_add,hf i,hg i,smul_add,Finset.sum_add_distrib]
  smul_mem' := by
    intro c f hf i
    simp only [Pi.smul_apply,Submodule.coe_smul,D.map_smul,hf i,Finset.smul_sum,
      smul_comm c (B i _)]

variable {L : Poly n} {D : Derivation ℂ (Poly n) (Poly n)} {B : Square r}

theorem solution_zero (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (hm : ¬ L ∣ D L)
    {f : Fin r → Forms n d} (hf : f ∈ solutions D B d) (hv : ∀ i, L ∣ (f i).val) :
    f = 0 := by
  let S := Submodule.span ℂ (Set.range fun i ↦ (f i).val)
  have hi : S ≤ S.comap D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D (f i).val ∈ S
    rw [hf i]
    exact S.sum_mem fun j _ ↦ S.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hv' : S ≤ (Ideal.span {L}).restrictScalars ℂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_span_singleton.mpr (hv i)
  have hz := hyperplane_zero hl hn hm S (fun _ h ↦ hi h)
    (fun _ h ↦ Ideal.mem_span_singleton.mp (hv' h))
  funext i
  have h : (f i).val ∈ S := Submodule.subset_span (Set.mem_range_self i)
  rw [hz,Submodule.mem_bot] at h
  exact Subtype.ext h

theorem solution_dimension (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (hm : ¬ L ∣ D L)
    (B : Square r) (d : ℕ) :
    finrank ℂ (solutions D B (d+1)) + r * monomialCount n d ≤
      r * monomialCount n (d+1) := by
  let U := solutions D B (d+1)
  let V := LinearMap.range (timesLinear hl d r)
  have h : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    rintro _ hf ⟨g,rfl⟩
    exact solution_zero hl hn hm hf fun i ↦ dvd_mul_left _ _
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [h.eq_bot,finrank_bot,add_zero] at he
  have hv : finrank ℂ V = r * monomialCount n d :=
    (LinearMap.finrank_range_of_inj (timesLinear_injective hl hn d r)).trans (vector_size n d r)
  rw [← hv,← he,← vector_size]
  exact Submodule.finrank_le _

end TerminalGeometry.Terminal.Flow

end

end FlowSystem

section FlowMatrix

/-!
# Vector fields induced by linear maps

Only scalar matrices leave every hyperplane invariant. It suffices
to test the coordinates and their pairwise sums.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

def fieldMap (n : ℕ) : Square n →ₗ[ℂ] Derivation ℂ (Poly n) (Poly n) :=
  let g : Square n →ₗ[ℂ] (Fin n → Poly n) :=
    { toFun := fun T i ↦ linearForm (T i)
      map_add' := by
        intro T U
        funext i
        simp [linearForm,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c T
        funext i
        simp [linearForm,mul_smul,Finset.smul_sum] }
  (mkDerivationEquiv ℂ).toLinearMap.comp g

theorem field_X (T : Square n) (i : Fin n) :
    fieldMap n T (MvPolynomial.X i) = linearForm (T i) :=
  mkDerivation_X ℂ (fun j ↦ linearForm (T j)) i

theorem read_linear (x : Vec n) (i : Fin n) :
    aeval (basisVector i) (linearForm x) = x i := by
  simp [linearForm,basisVector,Pi.single_apply]

def Scalar (T : Square n) := ∃ c : ℂ, ∀ i, T i = c • basisVector i

theorem scalar_field {T : Square n}
    (h : ∀ L : Poly n, L.IsHomogeneous 1 → L ∣ fieldMap n T L) : Scalar T := by
  have hx (i : Fin n) : ∃ c : ℂ, linearForm (T i) = c • MvPolynomial.X i := by
    apply linear_dvd (isHomogeneous_X ℂ i) (linearForm_homogeneous _)
    rw [← field_X]
    exact h _ (isHomogeneous_X ℂ i)
  choose c hc using hx
  have hall (i j : Fin n) : c i = c j := by
    by_cases he : i = j
    · rw [he]
    have hl := (isHomogeneous_X ℂ i).add (isHomogeneous_X ℂ j)
    have hd := h _ hl
    rw [map_add,field_X,field_X] at hd
    obtain ⟨a,ha⟩ := linear_dvd hl
      ((linearForm_homogeneous _).add (linearForm_homogeneous _)) hd
    rw [hc,hc] at ha
    have hi := congrArg (aeval (basisVector i)) ha
    have hj := congrArg (aeval (basisVector j)) ha
    simp [basisVector,Pi.single_apply,he,Ne.symm he] at hi hj
    exact hi.trans hj.symm
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    refine ⟨c i,fun j ↦ ?_⟩
    funext k
    rw [← read_linear (T j) k,hc,hall j i,map_smul,aeval_X]
    simp [basisVector,Pi.single_apply,eq_comm]
  exact ⟨0,fun i ↦ (hn ⟨i⟩).elim⟩

theorem field_dimension {T : Square n} (ht : ¬ Scalar T) (B : Square r)
    {d : ℕ} (hd : 0 < d) :
    finrank ℂ (solutions (fieldMap n T) B d) + r * monomialCount n (d-1) ≤
      r * monomialCount n d := by
  have h := mt (scalar_field (T := T)) ht
  push_neg at h
  obtain ⟨L,hl,hm⟩ := h
  have hn : L ≠ 0 := by
    rintro rfl
    simp at hm
  cases d with
  | zero => omega
  | succ m => exact solution_dimension hl hn hm B m

end TerminalGeometry.Terminal.Flow

end

end FlowMatrix

section ConjugateTruncation

/-!
# Coefficient automorphisms of the truncated polynomial ring
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

def polyAut (n : ℕ) : Poly n ≃+* Poly n := MvPolynomial.mapEquiv (Fin n) σ

theorem polyAut_X {n : ℕ} (i : Fin n) :
    polyAut σ n (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _

theorem polyAut_ideal (n : ℕ) :
    Ideal.map (polyAut σ n).toRingHom (variableIdeal n) = variableIdeal n := by
  rw [variableIdeal,Ideal.map_span,← Set.range_comp]
  have h : (polyAut σ n).toRingHom ∘ (MvPolynomial.X : Fin n → Poly n) = MvPolynomial.X :=
    funext (polyAut_X σ)
  rw [h]

theorem polyAut_cutoff (H : HF) :
    Ideal.map (polyAut σ (embDim H)).toRingHom (cutoff H) = cutoff H := by
  rw [cutoff,Ideal.map_pow,polyAut_ideal]

def truncAut (H : HF) : Trunc H ≃+* Trunc H :=
  Ideal.quotientEquiv _ _ (polyAut σ _) (polyAut_cutoff σ H).symm

theorem truncAut_mk (p : Poly (embDim H)) :
    truncAut σ H (Ideal.Quotient.mk (cutoff H) p) =
      Ideal.Quotient.mk (cutoff H) (polyAut σ _ p) :=
  Ideal.quotientEquiv_mk _ _ _ _ _

theorem truncAut_var (i : Fin (embDim H)) :
    truncAut σ H (truncVar H i) = truncVar H i := by
  rw [truncVar,truncAut_mk,polyAut_X]

theorem truncAut_scalar (H : HF) (c : ℂ) :
    truncAut σ H (algebraMap ℂ (Trunc H) c) = algebraMap ℂ (Trunc H) (σ c) := by
  rw [← Ideal.Quotient.mk_algebraMap,← Ideal.Quotient.mk_algebraMap,truncAut_mk]
  exact congrArg _ (MvPolynomial.map_C _ _)

theorem truncAut_smul (c : ℂ) (x : Trunc H) :
    truncAut σ H (c • x) = σ c • truncAut σ H x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,truncAut_scalar]

theorem truncAut_word (w : Word H) :
    truncAut σ H (wordValue H w) = wordValue H w := by
  rw [wordValue,truncAut_mk,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases w i with
  | none => exact map_one _
  | some j => exact polyAut_X σ j

set_option synthInstance.maxHeartbeats 80000 in
theorem truncAut_power (H : HF) (n : ℕ) :
    Ideal.map (truncAut σ H).toRingHom (plusIdeal H ^ n) = plusIdeal H ^ n := by
  rw [Ideal.map_pow,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
  have h : (truncAut σ H).toRingHom ∘ truncVar H = truncVar H :=
    funext (truncAut_var σ)
  rw [h]

end TerminalGeometry.Presentation

end

end ConjugateTruncation

section FlowTwist

/-!
# Coefficient conjugation of a polynomial system

A field automorphism fixing both matrices acts on its solution space.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

variable (σ : ℂ ≃+* ℂ)
variable {T : Square n} {B : Square r}

theorem poly_smul (c : ℂ) (f : Poly n) :
    polyAut σ n (c • f) = σ c • polyAut σ n f := by
  rw [smul_eq_C_mul,smul_eq_C_mul,map_mul]
  exact congrArg (· * _) (MvPolynomial.map_C σ.toRingHom c)

theorem field_commutes (ht : ∀ i j, σ (T i j) = T i j) (f : Poly n) :
    polyAut σ n (fieldMap _ T f) = fieldMap _ T (polyAut σ n f) := by
  have hc (c : ℂ) : polyAut σ n (C c) = C (σ c) := MvPolynomial.map_C σ.toRingHom c
  have hz (c : ℂ) : fieldMap _ T (C c) = 0 := (fieldMap _ T).map_algebraMap c
  have hl (i : Fin n) : polyAut σ n (linearForm (T i)) = linearForm (T i) := by
    simp only [linearForm,map_sum,poly_smul,ht,polyAut_X]
  induction f using MvPolynomial.induction_on with
  | C c => rw [hc,hz,hz,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,
      polyAut_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,field_X,hf,hl]

def conjugate (f : Forms n d) : Forms n d :=
  ⟨polyAut σ n f.val,by
    have h := (mem_homogeneousSubmodule d _).mp f.property
    apply (mem_homogeneousSubmodule _ _).mpr
    intro m hm
    apply h
    intro he
    apply hm
    exact (MvPolynomial.coeff_map σ.toRingHom f.val m).trans (by rw [he,map_zero])⟩

theorem conjugate_solution (ht : ∀ i j, σ (T i j) = T i j) (hb : ∀ i j, σ (B i j) = B i j)
    {f : Fin r → Forms n d} (hf : f ∈ solutions (fieldMap _ T) B d) :
    (fun i ↦ conjugate σ (f i)) ∈ solutions (fieldMap _ T) B d := by
  intro i
  change fieldMap _ T (polyAut σ n (f i).val) = ∑ j, B i j • polyAut σ n (f j).val
  rw [← field_commutes σ ht,hf i,map_sum]
  simp only [poly_smul,hb]

end TerminalGeometry.Terminal.Flow

end

end FlowTwist

section GenericFrame

/-!
# Independent entries in a frame

A basis of an r-dimensional subspace can be chosen so that a square
block of its ambient coordinates contributes r² parameters over any
prescribed finite set. This does not assume descent of the subspace.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {k : Subfield ℂ} [Countable k] {B : Set ℂ}
variable {r : ℕ}

def squareMatrix (z : Fin r × Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ z (i,j)

theorem independent_matrix (k : Subfield ℂ) [Countable k] (hB : B.Finite) (r : ℕ) :
    ∃ z : Fin r × Fin r → ℂ, (squareMatrix z).det ≠ 0 ∧
      trSize k (B ∪ Set.range z) = trSize k B + r^2 := by
  let U := {z : Fin r × Fin r → ℂ | (squareMatrix z).det ≠ 0}
  have hc : AlgebraicSet Uᶜ := by
    have hp : PolyOn id (fun z : Fin r × Fin r → ℂ ↦ (squareMatrix z).det) :=
      PolyOn.det fun i j ↦ PolyOn.coord id (i,j)
    simpa only [U,Set.compl_setOf,ne_eq,not_not] using
      algebraic_equation hp (PolyOn.const id 0)
  have hn : U.Nonempty := by
    refine ⟨fun p ↦ (1 : Matrix (Fin r) (Fin r) ℂ) p.1 p.2,?_⟩
    change (1 : Matrix (Fin r) (Fin r) ℂ).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero
  have hs : Stable k B U := by
    intro σ _ x hx
    change (σ.mapMatrix (squareMatrix x)).det ≠ 0
    rw [← σ.map_det]
    exact (map_ne_zero_iff σ σ.injective).mpr hx
  have hd := Quad.dim_of_algebraic_compl hc hn
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at hd
  obtain ⟨z,hz,hr⟩ := (hs.spectrum hB (by simpa using hc.constructible.compl) _).mp hd.ge
  exact ⟨z,hz,by rw [← rankAt_add k hB,hr]⟩

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Fintype ι]

theorem independent_basis (k : Subfield ℂ) [Countable k] (hB : B.Finite)
    (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) (hr : finrank ℂ V = r) :
    ∃ (b : Basis (Fin r) ℂ V) (j : Fin r → ι),
      trSize k (B ∪ Set.range fun p : Fin r × Fin r ↦ f (b p.2) (j p.1)) =
        trSize k B + r^2 := by
  subst r
  let s := finrank ℂ V
  obtain ⟨j,e,he⟩ := Coordinates.projections f hf
  obtain ⟨z,hz,h⟩ := independent_matrix k hB s
  let g := Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin s)) (squareMatrix z)
    (isUnit_iff_ne_zero.mpr hz)
  let b := (Pi.basisFun ℂ (Fin s)).map (g.trans e.symm)
  refine ⟨b,j,?_⟩
  have hb (i l : Fin s) : f (b l) (j i) = z (i,l) := by
    rw [← he]
    simp only [b,Basis.map_apply,LinearEquiv.trans_apply,
      g,Matrix.toLinearEquiv_apply,Matrix.toLin_eq_toLin',Matrix.toLin'_apply,
      Pi.basisFun_apply,Matrix.mulVec_single_one]
    exact congrFun (e.apply_symm_apply ((squareMatrix z).col l)) i
  exact (show (fun p : Fin s × Fin s ↦ f (b p.2) (j p.1)) = z from
    funext fun p ↦ hb p.1 p.2).symm ▸ h

theorem independent_vector (k : Subfield ℂ) [Countable k] (hB : B.Finite)
    (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) :
    ∃ (v : V) (j : Fin (finrank ℂ V) → ι),
      trSize k (B ∪ Set.range fun i ↦ f v (j i)) =
        trSize k B + finrank ℂ V := by
  obtain ⟨j,e,he⟩ := Coordinates.projections f hf
  let s := finrank ℂ V
  have hs : Stable k B (Set.univ : Set (Vec s)) := fun _ _ _ _ ↦ trivial
  have hd : natDim s ≤ affineDim (Set.univ : Set (Vec s)) := by
    rw [Extra.univ_dim,Fintype.card_fin]
  obtain ⟨z,_,hr⟩ := (hs.spectrum hB constructible_univ s).mp hd
  refine ⟨e.symm z,j,?_⟩
  have h : (fun i ↦ f (e.symm z) (j i)) = z := by
    ext i
    rw [← he,e.apply_symm_apply]
  rw [h,← rankAt_add k hB,hr]

end TerminalGeometry.Terminal.Flow

end

end GenericFrame

section FreshMatrix

/-!
# A nonscalar matrix with independent entries in a linear subspace
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Flow

variable {k : Subfield ℂ} [Countable k] {B : Set ℂ}
variable {r : ℕ}

variable {n : ℕ}

def entries (T : Square n) : Set ℂ := Set.range (Function.uncurry T)

theorem entries_finite (T : Square n) : (entries T).Finite := Set.finite_range _

theorem scalar_rank_bound (k : Subfield ℂ) (hB : B.Finite) {T : Square n} (ht : Scalar T) :
    trSize k (B ∪ entries T) ≤ trSize k B + 1 := by
  obtain ⟨c,hc⟩ := ht
  refine (trSize_le_of_subset k (hB.insert c) ?_).trans (trSize_insert k hB c)
  rintro x (hx|⟨⟨i,j⟩,rfl⟩)
  · exact subset_fieldOf k _ (Set.mem_insert_of_mem _ hx)
  change T i j ∈ fieldOf k (insert c B)
  simp only [hc,basisVector,Pi.smul_apply,Pi.single_apply]
  split
  · simpa using (subset_fieldOf k (insert c B) (Set.mem_insert c B))
  rw [smul_zero]
  exact (fieldOf k _).zero_mem

theorem fresh_matrix (k : Subfield ℂ) [Countable k] (hB : B.Finite)
    (S : Submodule ℂ (Square n)) (hs : 1 < finrank ℂ S) :
    ∃ T ∈ S, ¬ Scalar T ∧
      trSize k B + finrank ℂ S ≤ trSize k (B ∪ entries T) := by
  let f : S →ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun t ↦ Function.uncurry t.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective f := fun t u h ↦
    Subtype.ext (funext fun i ↦ funext fun j ↦ congrFun h (i,j))
  obtain ⟨t,j,h⟩ := independent_vector k hB f hi
  have hl : trSize k B + finrank ℂ S ≤ trSize k (B ∪ entries t.val) := by
    rw [← h]
    apply trSize_mono k (hB.union (entries_finite _))
    exact Set.union_subset_union_right _ (fun _ ⟨i,he⟩ ↦ ⟨j i,he⟩)
  refine ⟨t.val,t.property,?_,hl⟩
  intro hc
  have := scalar_rank_bound k hB hc
  omega

end TerminalGeometry.Terminal.Flow

end

end FreshMatrix

section SolutionParameters

/-!
# Fields of definition of solutions

Over the entries of the two matrices, the dimension of the solution
space bounds the extra parameters needed for any one solution.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {n d r : ℕ}

variable {T : Square n} {B : Square r}

theorem range_size {ι : Type} [Fintype ι] (z : ι → ℂ) :
    (Set.range z).ncard ≤ Fintype.card ι := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ : (Set.univ : Set ι).Finite)).trans
    (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])

theorem entries_size (T : Square n) : (entries T).ncard ≤ n^2 := by
  simpa only [entries,Fintype.card_prod,Fintype.card_fin,sq] using
    range_size (Function.uncurry T)

theorem solution_parameters {f : Fin r → Forms n d}
    (hf : f ∈ solutions (fieldMap _ T) B d) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ finrank ℂ (solutions (fieldMap _ T) B d) ∧
      ∀ K : Subfield ℂ, entries T ∪ entries B ∪ Z ⊆ K →
        ∀ i m, MvPolynomial.coeff m (f i).val ∈ K := by
  obtain ⟨j,hj⟩ := coefficients_determine (solutions (fieldMap _ T) B d)
  let z := fun i ↦ tupleCoeffs n d r f (j i)
  refine ⟨Set.range z,Set.finite_range z,by simpa using range_size z,?_⟩
  intro K hk i m
  apply fixed_iff_mem.mp
  intro σ hσ
  have ht (u v) : σ (T u v) = T u v :=
    hσ.1 _ (hk (.inl (.inl ⟨(u,v),rfl⟩)))
  have hb (u v) : σ (B u v) = B u v :=
    hσ.1 _ (hk (.inl (.inr ⟨(u,v),rfl⟩)))
  have he : (fun l ↦ conjugate σ (f l)) = f := by
    refine hj _ (conjugate_solution σ ht hb hf) _ hf fun l ↦ ?_
    exact (MvPolynomial.coeff_map σ.toRingHom (f (j l).1).val (j l).2.val).trans
      (hσ.1 _ (hk (.inr (Set.mem_range_self l))))
  exact (MvPolynomial.coeff_map σ.toRingHom (f i).val m).symm.trans
    (congrArg (fun g : Fin r → Forms n d ↦ MvPolynomial.coeff m (g i).val) he)

end TerminalGeometry.Terminal.Flow

end

end SolutionParameters

section MatrixLetters

/-!
# A matrix and its induced map on the letters

The i-th row of T records the coefficients of the image of X_i.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {n : ℕ}

def letters (T : Square n) : Module.End ℂ (Vec n) := (Pi.basisFun ℂ (Fin n)).constr ℂ T

theorem letters_basis (T : Square n) (i : Fin n) : letters T (basisVector i) = T i := by
  rw [show basisVector i = (Pi.basisFun ℂ _) i by rw [Pi.basisFun_apply]; rfl,
    letters,Basis.constr_basis]

theorem letters_apply (T : Square n) (x : Vec n) : letters T x = ∑ i, x i • T i := by
  conv_lhs => rw [← sum_basis x]
  simp only [map_sum,map_smul,letters_basis]

theorem scalar_iff (T : Square n) : Scalar T ↔ ∃ t : ℂ, letters T = t • 1 := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,LinearMap.ext fun x ↦ ?_⟩
    rw [letters_apply,LinearMap.smul_apply,Module.End.one_apply]
    conv_rhs => rw [← sum_basis x]
    simp only [h,Finset.smul_sum,smul_comm t (x _)]
  rintro ⟨t,h⟩
  exact ⟨t,fun i ↦ by rw [← letters_basis T i,h,LinearMap.smul_apply,Module.End.one_apply]⟩

def vectorTransport (n : ℕ) : Transport (Vec n) (Fin n) where
  read := LinearMap.id
  injective := Function.injective_id
  act σ v := σ ∘ v
  coord _ _ _ := rfl

theorem plane_entries (W : Submodule ℂ (Vec n)) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ finrank ℂ W * (n - finrank ℂ W) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ v ∈ W, σ ∘ v ∈ W := by
  obtain ⟨Z,hz,hc,hf⟩ := (vectorTransport n).flag_cost (W := W) bot_le le_top
  rw [finrank_bot,Nat.sub_zero,finrank_top,Module.finrank_pi,Fintype.card_fin] at hc
  refine ⟨Z,hz,hc,fun σ hσ ↦ hf σ ?_ (fun _ _ ↦ trivial) hσ⟩
  intro v hv
  rw [Submodule.mem_bot] at hv
  rw [hv,Submodule.mem_bot]
  exact funext fun i ↦ map_zero σ

end TerminalGeometry.Terminal.Flow

end

end MatrixLetters

section RecordEntries

/-!
# Recover the matrix entries after recording a scalar shift
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem entries_bound (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite)
    (hr : (vectorTransport n).records (letters T - a • 1) ⊤ Z) :
    trSize k (Flow.entries T) ≤ Z.ncard + 1 := by
  let K := fieldOf k (insert a Z)
  have hs : Flow.entries T ⊆ K := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have ha := hσ.1 a (subset_fieldOf k (insert a Z) (Set.mem_insert a Z))
    have he := hr σ (fun _ _ ↦ trivial)
      (fun z h ↦ hσ.1 z (subset_fieldOf k _ (Set.mem_insert_of_mem _ h)))
    have hb := Transport.onPlane.unshift (vectorTransport n) he ha (basisVector i)
      Submodule.mem_top
    have hi : (vectorTransport n).act σ (basisVector i) = basisVector i := by
      funext l
      simp only [vectorTransport,Function.comp_apply,basisVector,Pi.single_apply]
      split <;> simp
    rw [hi,letters_basis] at hb
    exact congrFun hb j
  exact (trSize_le_of_subset k (hz.insert a) hs).trans ((trSize_le k (hz.insert a)).trans
    (Set.ncard_insert_le a Z))

theorem rank_pos (hT : ¬ Scalar T) (a : ℂ) :
    0 < finrank ℂ (LinearMap.range (letters T - a • 1)) := by
  apply Nat.pos_of_ne_zero
  intro he
  apply hT
  exact (scalar_iff T).mpr ⟨a,sub_eq_zero.mp (LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp he))⟩

end TerminalGeometry.Terminal.Quadrics

end

end RecordEntries

section DualEquation

/-!
# The dual eigenspace has the same dimension
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

theorem dual_dimension [FiniteDimensional ℂ V] (A : Module.End ℂ V) (t : ℂ) :
    finrank ℂ (Module.End.eigenspace A.dualMap t) = finrank ℂ (A.eigenspace t) := by
  have h : A.dualMap - t • 1 = (A - t • 1).dualMap := by
    ext f x
    simp [LinearMap.dualMap_apply]
  rw [Module.End.eigenspace_def,Module.End.eigenspace_def,h,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  let B := A - t • 1
  exact Nat.add_left_cancel ((Subspace.finrank_add_finrank_dualAnnihilator_eq
    (LinearMap.range B)).trans B.finrank_range_add_finrank_ker.symm)

end TerminalGeometry.Terminal.Cubic

end

end DualEquation
