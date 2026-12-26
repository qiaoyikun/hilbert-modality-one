import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

section RegularSystems

/-! A nonsingular member identifies the remaining forms with operators. -/
noncomputable section
open Module
namespace TerminalGeometry.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
variable {B : U →ₗ[K] U →ₗ[K] W} {C : V →ₗ[K] V →ₗ[K] Z} {a : Dual K W} {b : Dual K Z}

def member (B : U →ₗ[K] U →ₗ[K] W) (a : Dual K W) : U →ₗ[K] Dual K U :=
  B.compr₂ a

theorem member_apply (x y : U) : member B a x y = a (B x y) := rfl

def Regular (B : U →ₗ[K] U →ₗ[K] W) (a : Dual K W) : Prop :=
  Function.Bijective (member B a)

def Regular.pairing (h : Regular B a) : U ≃ₗ[K] Dual K U :=
  LinearEquiv.ofBijective _ h

theorem Regular.pair (h : Regular B a) (x y : U) :
    h.pairing x y = a (B x y) := rfl

def ratio (h : Regular B a) (l : Dual K W) : End K U :=
  h.pairing.symm.toLinearMap.comp (member B l)

theorem ratio_spec (h : Regular B a) (l : Dual K W) (x y : U) :
    a (B (ratio h l x) y) = l (B x y) := by
  rw [← h.pair,ratio,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem Regular.ext (h : Regular B a) {x y : U}
    (he : ∀ z, a (B x z) = a (B y z)) : x = y :=
  h.pairing.injective (LinearMap.ext he)

theorem ratio_self (h : Regular B a) : ratio h a = 1 :=
  LinearMap.ext fun x ↦ h.ext (ratio_spec h a x)

theorem ratio_change {b' : Dual K W} (h : Regular B a) (h' : Regular B b') (l : Dual K W) :
    ratio h b' * ratio h' l = ratio h l := by
  refine LinearMap.ext fun x ↦ h.ext fun y ↦ ?_
  rw [End.mul_apply,ratio_spec,ratio_spec,ratio_spec]

theorem regular_iff (h : Regular B a) (l : Dual K W) :
    Regular B l ↔ Function.Bijective (ratio h l) := by
  change Function.Bijective (member B l) ↔ Function.Bijective (h.pairing.symm ∘ member B l)
  exact (Function.Bijective.of_comp_iff' h.pairing.symm.bijective _).symm

end TerminalGeometry.Congruence

end

end RegularSystems

section RegularTransport

/-! Fixing the output transformation reduces equivalence to simultaneous similarity. -/
noncomputable section
open Module
namespace TerminalGeometry.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
variable {B : U →ₗ[K] U →ₗ[K] W} {C : V →ₗ[K] V →ₗ[K] Z} {a : Dual K W} {b : Dual K Z}

def Transports (w : W ≃ₗ[K] Z) (u v : U ≃ₗ[K] V)
    (B : U →ₗ[K] U →ₗ[K] W) (C : V →ₗ[K] V →ₗ[K] Z) : Prop :=
  ∀ x y, w (B x y) = C (u x) (v y)

def Intertwines {w : W ≃ₗ[K] Z} (h : Regular B (w.dualMap b)) (k : Regular C b)
    (u : U ≃ₗ[K] V) : Prop :=
  ∀ (l : Dual K Z) (x : U), u (ratio h (w.dualMap l) x) = ratio k l (u x)

variable {w : W ≃ₗ[K] Z} {u v : U ≃ₗ[K] V}

theorem Transports.regular (ht : Transports w u v B C) (k : Regular C b) :
    Regular B (w.dualMap b) := by
  have he : ⇑(member B (w.dualMap b)) = v.dualMap ∘ member C b ∘ u := by
    funext x
    apply LinearMap.ext
    intro y
    change b (w (B x y)) = b (C (u x) (v y))
    rw [ht x y]
  unfold Regular
  rw [he]
  exact v.dualMap.bijective.comp (Function.Bijective.comp k u.bijective)

theorem Transports.similar (ht : Transports w u v B C) (k : Regular C b) :
    Intertwines (ht.regular k) k u := by
  intro l x
  apply k.ext
  intro z
  obtain ⟨y,rfl⟩ := v.surjective z
  rw [ratio_spec,← ht,← ht]
  exact ratio_spec (ht.regular k) (w.dualMap l) x y

def partner (h : Regular B (w.dualMap b)) (k : Regular C b) (u : U ≃ₗ[K] V) :
    U ≃ₗ[K] V :=
  (h.pairing.trans u.dualMap.symm).trans k.pairing.symm

theorem partner_pair (h : Regular B (w.dualMap b)) (k : Regular C b)
    (u : U ≃ₗ[K] V) (x y : U) :
    b (C (partner h k u y) (u x)) = b (w (B y x)) := by
  rw [← k.pair,partner,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply,← LinearEquiv.dualMap_apply,u.dualMap.apply_symm_apply]
  rfl

theorem Intertwines.transports (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x)
    {h : Regular B (w.dualMap b)} {k : Regular C b} (hi : Intertwines h k u) :
    Transports w u (partner h k u) B C := by
  intro x y
  apply (Free.chooseBasis K Z).eval_injective
  refine LinearMap.ext fun l ↦ ?_
  change l (w (B x y)) = l (C (u x) (partner h k u y))
  rw [← ratio_spec k l,← hi,hs',partner_pair,hs y _]
  exact (ratio_spec h (w.dualMap l) x y).symm

end TerminalGeometry.Congruence

end

end RegularTransport

section SquareModulo

/-! A square root of X modulo any polynomial prime to X, including repeated factors. -/
open Polynomial
namespace TerminalGeometry.Congruence

variable {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

theorem correction {a s g h : K} (ha : a ≠ 0) (he : s^2 - a = g*h) :
    ∃ c : K, h + 2*c*s + c^2*g = 0 := by
  by_cases hg : g = 0
  · have hs : s ≠ 0 := by
      rintro rfl
      simp [hg,ha] at he
    refine ⟨-h/(2*s),?_⟩
    rw [hg,mul_zero,add_zero]
    field_simp
    ring
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  refine ⟨(b-s)/g,?_⟩
  field_simp
  linear_combination g^2 * hb - g^2 * he

theorem lift_root {a : K} (ha : a ≠ 0) {s g h : K[X]}
    (he : s^2 - X = g*h) : ∃ t : K[X], (X - C a)*g ∣ t^2 - X := by
  have hx := congrArg (eval a) he
  simp only [eval_sub,eval_pow,eval_X,eval_mul] at hx
  obtain ⟨c,hc⟩ := correction ha hx
  have hdiv : X - C a ∣ h + 2*C c*s + C c^2*g := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simpa using hc
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨s + C c*g,q,?_⟩
  calc
    _ = s^2 - X + g*(2*C c*s + C c^2*g) := by ring
    _ = g*(h + 2*C c*s + C c^2*g) := by rw [he]; ring
    _ = _ := by rw [hq]; ring

theorem square_mod (p : K[X]) (hp : p.eval 0 ≠ 0) :
    ∃ s : K[X], p ∣ s^2 - X := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hn,coeff_zero_eq_eval_zero]
      exact ⟨0,(IsUnit.map C (isUnit_iff_ne_zero.mpr hp)).dvd⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)).ne'
    have ha' : a ≠ 0 := by rintro rfl; exact hp ha
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr ha
    subst p
    have hg' : g.eval 0 ≠ 0 := fun hz ↦ hp (by rw [eval_mul,hz,mul_zero])
    have hne : g ≠ 0 := by rintro rfl; exact hg' eval_zero
    rw [natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at hd
    obtain ⟨s,h,he⟩ := ih g.natDegree (by omega) g hg' rfl
    exact lift_root ha' he

end TerminalGeometry.Congruence

end SquareModulo

section PolynomialRoot

/-! An invertible linear map has a polynomial square root. -/
open Polynomial Module
namespace TerminalGeometry.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]

theorem polynomial_root (T : V ≃ₗ[K] V) :
    ∃ p : K[X], aeval T.toLinearMap p ^ 2 = T.toLinearMap := by
  have h := T.isUnit_det'.ne_zero
  rw [LinearMap.det_eq_sign_charpoly_coeff,coeff_zero_eq_eval_zero] at h
  obtain ⟨p,q,hq⟩ := square_mod _ (right_ne_zero_of_mul h)
  have he := congrArg (aeval T.toLinearMap) hq
  rw [map_sub,map_pow,aeval_X,map_mul,LinearMap.aeval_self_charpoly,zero_mul,sub_eq_zero] at he
  exact ⟨p,he⟩

theorem auto_root (T : V ≃ₗ[K] V) :
    ∃ S : V ≃ₗ[K] V, (∀ x, S (S x) = T x) ∧ ∃ p : K[X], S.toLinearMap = aeval T.toLinearMap p := by
  obtain ⟨p,hp⟩ := polynomial_root T
  let S := aeval T.toLinearMap p
  have he : S ∘ S = T := by
    rw [sq] at hp
    exact congrArg (fun f : End K V ↦ ⇑f) hp
  have hb : Function.Bijective (S ∘ S) := he.symm ▸ T.bijective
  exact ⟨LinearEquiv.ofBijective S ⟨hb.1.of_comp,hb.2.of_comp⟩,congrFun he,p,rfl⟩

end TerminalGeometry.Congruence

end PolynomialRoot

section SimultaneousCongruence

/-! Independent input changes for a symmetric system can be made equal. -/
open Polynomial Module
namespace TerminalGeometry.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (B : V →ₗ[K] V →ₗ[K] W)

/-- Polynomial maps, including square roots, preserve simultaneous self-adjointness. -/
theorem move_poly {T : End K V} (h : ∀ x y, B (T x) y = B x (T y)) (p : K[X]) :
    ∀ x y, B (aeval T p x) y = B x (aeval T p y) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x y
    rw [aeval_C]
    change B (a • x) y = B x (a • y)
    simp
  | add p q hp hq =>
    intro x y
    simp only [map_add,LinearMap.add_apply,hp,hq]
  | monomial n a ih =>
    intro x y
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,End.mul_apply,ih,h]
    have hc := congrArg (aeval T) (mul_comm (X : K[X]) (C a * X^n))
    rw [map_mul,map_mul (aeval T) (C a * X^n),aeval_X] at hc
    rw [← End.mul_apply,hc]

variable [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]

theorem symmetrize (hs : ∀ x y, B x y = B y x) (u v : U ≃ₗ[K] V)
    (h : ∀ x y, B (u x) (v y) = B (u y) (v x)) :
    ∃ g : U ≃ₗ[K] V, ∀ x y, B (u x) (v y) = B (g x) (g y) := by
  let T := u.symm.trans v
  have ht (x y) : B (T.toLinearMap x) y = B x (T.toLinearMap y) := by
    obtain ⟨x,rfl⟩ := u.surjective x
    obtain ⟨y,rfl⟩ := u.surjective y
    simp only [T,LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact (hs _ _).trans (h _ _).symm
  obtain ⟨S,hS,p,hp⟩ := auto_root T
  refine ⟨u.trans S,fun x y ↦ ?_⟩
  have hm := move_poly B ht p (u x) (S (u y))
  rw [← hp,LinearEquiv.coe_coe,hS] at hm
  simpa only [T,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hm.symm

end TerminalGeometry.Congruence

end SimultaneousCongruence

section RegularSimilarity

/-! Simultaneous similarity for a prescribed change of outputs. -/
open Module
namespace TerminalGeometry.Congruence

variable {K U V W Z : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
  {B : U →ₗ[K] U →ₗ[K] W} {C : V →ₗ[K] V →ₗ[K] Z} {b : Dual K Z}

theorem simultaneous (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x)
    (w : W ≃ₗ[K] Z) (k : Regular C b) :
    (∃ g : U ≃ₗ[K] V, Transports w g g B C) ↔
    ∃ (h : Regular B (w.dualMap b)) (u : U ≃ₗ[K] V), Intertwines h k u := by
  constructor
  · rintro ⟨g,ht⟩
    exact ⟨ht.regular k,g,ht.similar k⟩
  rintro ⟨h,u,hi⟩
  have ht := hi.transports hs hs'
  obtain ⟨g,hg⟩ := symmetrize C hs' u (partner h k u)
    (fun x y ↦ by rw [← ht,← ht,hs])
  exact ⟨g,fun x y ↦ (ht x y).trans (hg x y)⟩

end TerminalGeometry.Congruence

end RegularSimilarity

section FiveRadicals

/-! Five radical vectors of distinct members force two covectors in the annihilator. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

structure Five (A B : V →ₗ[K] Dual K V) (t : Fin 5 → K) (z : Fin 5 → V) : Prop where
  left : ∀ x y, A x y = A y x
  right : ∀ x y, B x y = B y x
  distinct : Function.Injective t
  member : ∀ i, A (z i) = t i • B (z i)
  active : ∀ i, B (z i) ≠ 0

def support (K : Type*) [Field K] [Module K V] (z : Fin 5 → V) :=
  Submodule.span K (Set.range z)

variable (h : Five A B t z)
include h

theorem Five.ne_zero (i : Fin 5) : z i ≠ 0 := by
  intro he
  exact h.active i (by rw [he,map_zero])

theorem Five.orthogonal {i j : Fin 5} (hij : i ≠ j) :
    B (z i) (z j) = 0 := by
  apply (mul_eq_zero.mp (show (t i - t j) * B (z i) (z j) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (h.distinct.ne hij))
  rw [sub_mul,sub_eq_zero]
  have he := h.left (z i) (z j)
  rw [h.member,h.member,smul_apply,smul_apply,h.right (z j)] at he
  exact he

theorem Five.in_annihilator {c : Fin 5 → K} (hc : ∑ i, c i • z i = 0)
    {i : Fin 5} (hi : c i ≠ 0) : B (z i) ∈ (support K z).dualAnnihilator := by
  have he : ∑ j, c j * B (z i) (z j) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (B (z i)) hc
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦
    by rw [h.orthogonal (Ne.symm hj),mul_zero])] at he
  have hz := (mul_eq_zero.mp he).resolve_left hi
  rw [Submodule.mem_dualAnnihilator]
  suffices support K z ≤ ker (B (z i)) from fun w hw ↦ mem_ker.mp (this hw)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply mem_ker.mpr
  by_cases hj : i = j
  · exact hj ▸ hz
  exact h.orthogonal hj

theorem Five.two [FiniteDimensional K V] (hd : finrank K V ≤ 4) :
    ∃ i j, i ≠ j ∧ B (z i) ∈ (support K z).dualAnnihilator ∧
      B (z j) ∈ (support K z).dualAnnihilator := by
  have hn : ¬ LinearIndependent K z := by
    intro hl
    have he := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at he
    omega
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hj : ∃ j, i ≠ j ∧ c j ≠ 0 := by
    by_contra! hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦
      by rw [hx j (Ne.symm hj),zero_smul])] at hc
    exact h.ne_zero i ((smul_eq_zero.mp hc).resolve_left hi)
  obtain ⟨j,hij,hj⟩ := hj
  exact ⟨i,j,hij,h.in_annihilator hc hi,h.in_annihilator hc hj⟩

end TerminalGeometry.SingularPencil

end

end FiveRadicals

section FiveCovectors

/-! Why dimension four forces two of the radical covectors to be proportional. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

theorem within {n : ℕ} {u : Fin n → V} [FiniteDimensional K V]
    {W : Submodule K V} (hi : LinearIndependent K u) (hm : ∀ i, u i ∈ W) :
    n ≤ finrank K W := by
  have he : Submodule.span K (Set.range u) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono he

variable (h : Five A B t z)
include h

theorem Five.triple {i j k : Fin 5} (hik : i ≠ k) (hjk : j ≠ k)
    (hi : LinearIndependent K ![B (z i),B (z j)]) :
    LinearIndependent K ![z i,z j,z k] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • z i + c 1 • z j + c 2 • z k = 0 at hc
  let D := A - t k • B
  have hd (l : Fin 5) : D (z l) = (t l - t k) • B (z l) := by
    change A (z l) - t k • B (z l) = _
    rw [h.member]
    exact (sub_smul (t l) (t k) (B (z l))).symm
  have he := congrArg D hc
  simp only [map_add,map_smul,hd,sub_self,zero_smul,smul_zero,add_zero,
    map_zero,smul_smul] at he
  obtain ⟨h₀,h₁⟩ := hi.eq_zero_of_pair he
  have ha := (mul_eq_zero.mp h₀).resolve_right (sub_ne_zero.mpr (h.distinct.ne hik))
  have hb := (mul_eq_zero.mp h₁).resolve_right (sub_ne_zero.mpr (h.distinct.ne hjk))
  rw [ha,hb,zero_smul,zero_smul,zero_add,zero_add] at hc
  have hh := (smul_eq_zero.mp hc).resolve_right (h.ne_zero k)
  intro l
  fin_cases l
  exacts [ha,hb,hh]

theorem Five.proportional [FiniteDimensional K V] (hd : finrank K V ≤ 4) :
    ∃ i j, i ≠ j ∧ ∃ c : K, c • B (z j) = B (z i) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h.two hd
  refine ⟨i,j,hij,?_⟩
  by_contra! hn
  have hind : LinearIndependent K ![B (z i),B (z j)] :=
    linearIndependent_fin2.mpr ⟨h.active j,hn⟩
  obtain ⟨k,hik,hjk⟩ := (show ∀ i j : Fin 5, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  have hm (l : Fin 5) : z l ∈ support K z :=
    Submodule.subset_span (Set.mem_range_self l)
  have ht : 3 ≤ finrank K (support K z) := within (h.triple hik hjk hind)
    (by intro l; fin_cases l; exacts [hm i,hm j,hm k])
  have hp : 2 ≤ finrank K (support K z).dualAnnihilator := within hind
    (by intro l; fin_cases l; exacts [hi,hj])
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (support K z)
  omega

end TerminalGeometry.SingularPencil

end

end FiveCovectors

section PencilLink

/-! A degree-one vector in the radical of an entire pencil. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

structure Link (A B : V →ₗ[K] Dual K V) (x y : V) : Prop where
  left : A x = 0
  right : B y = 0
  shared : A y = B x
  active : B x ≠ 0

theorem Five.link [FiniteDimensional K V] (h : Five A B t z) (hd : finrank K V ≤ 4) :
    ∃ x y, Link A B x y := by
  obtain ⟨i,j,hij,c,hc⟩ := h.proportional hd
  let y := (t i - t j)⁻¹ • (z i - c • z j)
  have he : A y = B (z i) := by
    have ha : A (z i - c • z j) = (t i - t j) • B (z i) := by
      rw [map_sub,map_smul,h.member,h.member,smul_comm c (t j),hc]
      exact (sub_smul (t i) (t j) (B (z i))).symm
    unfold y
    rw [map_smul,ha]
    exact inv_smul_smul₀ (sub_ne_zero.mpr (h.distinct.ne hij)) _
  have hb : B y = 0 := by simp [y,hc]
  have hx : B (z i - t i • y) = B (z i) := by rw [map_sub,map_smul,hb,smul_zero,sub_zero]
  refine ⟨z i - t i • y,y,?_,hb,he.trans hx.symm,by rw [hx]; exact h.active i⟩
  rw [map_sub,map_smul,he,h.member,sub_self]

theorem Link.singular {x y : V} (h : Link A B x y) {r s : K} (h₀ : r ≠ 0 ∨ s ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ (r • A + s • B) v = 0 := by
  refine ⟨r • x - s • y,?_,?_⟩
  · intro he
    rcases h₀ with hr|hs
    · have hu := congrArg B he
      rw [map_sub,map_smul,map_smul,h.right,smul_zero,sub_zero,map_zero] at hu
      exact h.active ((smul_eq_zero.mp hu).resolve_left hr)
    have hu := congrArg A he
    rw [map_sub,map_smul,map_smul,h.left,h.shared,smul_zero,map_zero,zero_sub,neg_eq_zero] at hu
    exact h.active ((smul_eq_zero.mp hu).resolve_left hs)
  · simp only [add_apply,smul_apply,map_sub,map_smul,h.left,h.right,h.shared,smul_zero,
      zero_add,add_zero,sub_eq_zero]
    exact smul_comm r s (B x)

end TerminalGeometry.SingularPencil

end

end PencilLink

section SingularFrame

/-! Splitting off the common three-dimensional block of a singular pencil. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

structure Frame (A B : V →ₗ[K] Dual K V) (x y e : V) : Prop extends Link A B x y where
  symA : ∀ u v, A u v = A v u
  symB : ∀ u v, B u v = B v u
  unit : B x e = 1
  nullA : A e e = 0
  nullB : B e e = 0

theorem Link.vanish (h : Link A B x y) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) : B x x = 0 ∧ B x y = 0 := by
  constructor
  · rw [← h.shared,hs,h.left,zero_apply]
  rw [hs',h.right,zero_apply]

theorem Link.frame [NeZero (2 : K)] (h : Link A B x y) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) : ∃ e, Frame A B x y e := by
  have he : ∃ u, B x u ≠ 0 := by
    by_contra! hn
    exact h.active (LinearMap.ext hn)
  obtain ⟨u,hu⟩ := he
  let v := (B x u)⁻¹ • u
  have hv : B x v = 1 := by simp [v,hu]
  have ax : A v x = 0 := by rw [hs,h.left,zero_apply]
  have ay : A v y = 1 := by rw [hs,h.shared,hv]
  have bx : B v x = 1 := (hs' v x).trans hv
  have by' : B v y = 0 := by rw [hs',h.right,zero_apply]
  obtain ⟨hx,hy⟩ := h.vanish hs hs'
  refine ⟨v - (B v v / 2) • x - (A v v / 2) • y,h,hs,hs',?_,?_,?_⟩
  · simp [hv,hx,hy]
  · simp [h.left,h.shared,hx,hy,hv,ax,ay]
    field_simp
    ring
  · simp [h.right,hx,hy,hv,bx,by']
    field_simp
    ring

end TerminalGeometry.SingularPencil

end

end SingularFrame

section SingularBlock

/-! Coordinate forms and a simultaneous right inverse. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

abbrev Pair (K : Type*) := Fin 2 → K
abbrev Three (K : Type*) := K × Pair K
abbrev Four (K : Type*) := Three K × K

def coord (A B : V →ₗ[K] Dual K V) (x e : V) : V →ₗ[K] Three K :=
  (B x).prod (LinearMap.pi fun i ↦ ![A e,B e] i)

def block (K : Type*) [Field K] [Module K V] (x y e : V) : Three K →ₗ[K] V :=
  ((LinearMap.id : K →ₗ[K] K).smulRight e).coprod
    (((LinearMap.proj (φ := fun _ : Fin 2 ↦ K) (R := K) 0).smulRight y) +
     ((LinearMap.proj (φ := fun _ : Fin 2 ↦ K) (R := K) 1).smulRight x))

theorem block_apply (u : Three K) :
    block K x y e u = u.1 • e + (u.2 0 • y + u.2 1 • x) := rfl

theorem coord_eq (v : V) : coord A B x e v = (B x v,![A e v,B e v]) := by
  ext i
  · rfl
  fin_cases i <;> rfl

theorem dim_three : finrank K (Three K) = 3 := by simp [Three,Pair,finrank_prod]

theorem dim_four : finrank K (Four K) = 4 := by simp [Four,finrank_prod,dim_three]

variable (h : Frame A B x y e)
include h

theorem Frame.cross :
    A e x = 0 ∧ A e y = 1 ∧ B e x = 1 ∧ B e y = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.symA,h.left,zero_apply]
  · rw [h.symA,h.shared,h.unit]
  · rw [h.symB,h.unit]
  rw [h.symB,h.right,zero_apply]

theorem Frame.section_eq (u : Three K) :
    coord A B x e (block K x y e u) = u := by
  obtain ⟨hx,hy⟩ := h.vanish h.symA h.symB
  obtain ⟨ax,ay,bx,by'⟩ := h.cross
  rw [coord_eq,block_apply]
  apply Prod.ext
  · simp [h.unit,hx,hy]
  funext i
  fin_cases i <;> simp [ax,ay,bx,by',h.nullA,h.nullB]

theorem Frame.onto : Function.Surjective (coord A B x e) :=
  fun u ↦ ⟨_,h.section_eq u⟩

theorem Frame.kernel_dimension [FiniteDimensional K V] :
    3 + finrank K (ker (coord A B x e)) = finrank K V := by
  have hd := (coord A B x e).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h.onto,finrank_top,dim_three] at hd
  exact hd

end TerminalGeometry.SingularPencil

end

end SingularBlock

section SingularBasis

/-! Completions of the three-dimensional block in dimensions three and four. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

def assemble (K : Type*) [Field K] [Module K V] (x y e z : V) : Four K →ₗ[K] V :=
  (block K x y e).coprod ((LinearMap.id : K →ₗ[K] K).smulRight z)

theorem assemble_apply (u : Four K) :
    assemble K x y e z u = block K x y e u.1 + u.2 • z := rfl

variable (h : Frame A B x y e)
include h

theorem Frame.full_three [FiniteDimensional K V] (hd : finrank K V = 3) :
    Function.Bijective (block K x y e) := by
  have hi := Function.LeftInverse.injective (show Function.LeftInverse
    (coord A B x e) (block K x y e) from h.section_eq)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim_three.trans hd.symm)).mp hi⟩

theorem Frame.extra [FiniteDimensional K V] (hd : finrank K V = 4) :
    ∃ z, z ≠ 0 ∧ coord A B x e z = 0 := by
  have hf := h.kernel_dimension
  haveI : Nontrivial (ker (coord A B x e)) :=
    (finrank_pos_iff (R := K)).mp (by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : ker (coord A B x e))
  exact ⟨z,fun hh ↦ hz (Subtype.ext hh),mem_ker.mp z.property⟩

theorem Frame.full_four [FiniteDimensional K V] (hd : finrank K V = 4)
    (hz : z ≠ 0) (hk : coord A B x e z = 0) :
    Function.Bijective (assemble K x y e z) := by
  have hi : Function.Injective (assemble K x y e z) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [assemble_apply] at hu
    have he := congrArg (coord A B x e) hu
    rw [map_add,h.section_eq,map_smul,hk,smul_zero,add_zero,map_zero] at he
    rw [he,map_zero,zero_add] at hu
    exact Prod.ext he ((smul_eq_zero.mp hu).resolve_right hz)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim_four.trans hd.symm)).mp hi⟩

end TerminalGeometry.SingularPencil

end

end SingularBasis

section SingularTest

/-! Detecting a singular pencil by any five affine parameters in dimension at most four. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

def Essential (A B : V →ₗ[K] Dual K V) : Prop :=
  ∀ x, A x = 0 → B x = 0 → x = 0

def AllSingular (A B : V →ₗ[K] Dual K V) : Prop :=
  ∀ r s : K, r ≠ 0 ∨ s ≠ 0 → ∃ v : V, v ≠ 0 ∧ (r • A + s • B) v = 0

variable [FiniteDimensional K V]

theorem five_link (hs : ∀ x y, A x y = A y x) (hs' : ∀ x y, B x y = B y x)
    (hd : finrank K V ≤ 4) (he : Essential A B) (ht : Function.Injective t)
    (hz : ∀ i, ∃ v : V, v ≠ 0 ∧ A v = t i • B v) : ∃ x y, Link A B x y := by
  choose z hn hv using hz
  have ha (i) : B (z i) ≠ 0 := by
    intro h
    exact hn i (he _ (by rw [hv,h,smul_zero]) h)
  exact Five.link ⟨hs,hs',ht,hv,ha⟩ hd

theorem five_iff (hs : ∀ x y, A x y = A y x) (hs' : ∀ x y, B x y = B y x)
    (hd : finrank K V ≤ 4) (ht : Function.Injective t) :
    AllSingular A B ↔ ∀ i, ∃ v : V, v ≠ 0 ∧ A v = t i • B v := by
  constructor
  · intro h i
    obtain ⟨v,hv,he⟩ := h 1 (-t i) (Or.inl one_ne_zero)
    exact ⟨v,hv,by simpa only [add_apply,smul_apply,one_smul,neg_smul,
      ← sub_eq_add_neg,sub_eq_zero] using he⟩
  intro hz r s hn
  by_cases he : Essential A B
  · obtain ⟨x,y,h⟩ := five_link hs hs' hd he ht hz
    exact h.singular hn
  unfold Essential at he
  push_neg at he
  obtain ⟨v,hv,hv',hn⟩ := he
  exact ⟨v,hn,by rw [add_apply,smul_apply,smul_apply,hv,hv',smul_zero,smul_zero,zero_add]⟩

theorem AllSingular.link [Infinite K] (h : AllSingular A B) (hs : ∀ x y, A x y = A y x)
    (hs' : ∀ x y, B x y = B y x) (hd : finrank K V ≤ 4) (he : Essential A B) :
    ∃ x y, Link A B x y := by
  have ht : Function.Injective (fun i : Fin 5 ↦ Infinite.natEmbedding K i.val) :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  exact five_link hs hs' hd he ht ((five_iff hs hs' hd ht).mp h)

end TerminalGeometry.SingularPencil

end

end SingularTest

section SingularTable

/-! Reading the two forms on the block and its simultaneous orthogonal complement. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

def values (A B : V →ₗ[K] Dual K V) (u v : V) : Pair K := ![A u v,B u v]

def threeForm (u v : Three K) : Pair K := u.1 • v.2 + v.1 • u.2

def fourForm (d : Pair K) (u v : Four K) : Pair K :=
  threeForm u.1 v.1 + (u.2 * v.2) • d

theorem values_zero {u v : V} :
    values A B u v = 0 ↔ A u v = 0 ∧ B u v = 0 := by
  constructor
  · exact fun h ↦ ⟨congrFun h 0,congrFun h 1⟩
  rintro ⟨ha,hb⟩
  funext i
  fin_cases i <;> simp [values,ha,hb]

theorem values_sum (u v w : V) (a : K) :
    values A B (u + a • v) w = values A B u w + a • values A B v w := by
  funext i
  fin_cases i <;> simp [values]

variable (h : Frame A B x y e)
include h

theorem Frame.symm (u v : V) : values A B u v = values A B v u := by
  unfold values
  rw [h.symA u v,h.symB u v]

theorem Frame.read (p : Three K) (v : V) :
    values A B (block K x y e p) v = threeForm p (coord A B x e v) := by
  rw [coord_eq,block_apply]
  funext i
  fin_cases i <;> simp [values,threeForm,h.left,h.right,h.shared,mul_comm]

theorem Frame.table_three (p q : Three K) :
    values A B (block K x y e p) (block K x y e q) = threeForm p q := by
  rw [h.read,h.section_eq]

theorem Frame.transverse (hz : coord A B x e z = 0) (p : Four K) :
    values A B z (assemble K x y e z p) = p.2 • values A B z z := by
  rw [h.symm,assemble_apply,values_sum,h.read,hz]
  simp [threeForm]

theorem Frame.table_four (hz : coord A B x e z = 0) (p q : Four K) :
    values A B (assemble K x y e z p) (assemble K x y e z q) =
    fourForm (values A B z z) p q := by
  have he : coord A B x e (assemble K x y e z q) = q.1 := by
    rw [assemble_apply,map_add,h.section_eq,map_smul,hz,smul_zero,add_zero]
  rw [assemble_apply p,values_sum,h.read,he,h.transverse hz,smul_smul,fourForm]

theorem Frame.active_value [FiniteDimensional K V] (hd : finrank K V = 4)
    (he : Essential A B) (hn : z ≠ 0) (hz : coord A B x e z = 0) :
    values A B z z ≠ 0 := by
  intro hv
  have hzero (u : V) : A z u = 0 ∧ B z u = 0 := by
    obtain ⟨p,rfl⟩ := (h.full_four hd hn hz).2 u
    exact values_zero.mp ((h.transverse hz p).trans (by rw [hv,smul_zero]))
  exact hn (he z (LinearMap.ext fun u ↦ (hzero u).1) (LinearMap.ext fun u ↦ (hzero u).2))

end TerminalGeometry.SingularPencil

end

end SingularTable

section PencilCoefficients

/-! Two output coordinates, in the same order as the two rows of a matrix. -/
noncomputable section
open Module Matrix
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}

abbrev Rows (K : Type*) := Fin 2 → K

def first : Dual K (Rows K) := LinearMap.proj 0
def second : Dual K (Rows K) := LinearMap.proj 1

def Coeff (w : Rows K ≃ₗ[K] Rows K) (a b c d : K) : Prop :=
  (∀ z, w z 0 = a*z 0 + b*z 1) ∧ (∀ z, w z 1 = c*z 0 + d*z 1)

theorem coefficients (w : Rows K ≃ₗ[K] Rows K) :
    ∃ a b c d : K, a*d-b*c ≠ 0 ∧ Coeff w a b c d := by
  let M := LinearMap.toMatrix' w.toLinearMap
  refine ⟨M 0 0,M 0 1,M 1 0,M 1 1,?_,?_⟩
  · rw [← det_fin_two]
    unfold M
    rw [LinearMap.det_toMatrix']
    exact w.isUnit_det'.ne_zero
  have ha (z : Rows K) (i : Fin 2) :
      w z i = M i 0 * z 0 + M i 1 * z 1 := by
    have he : w z = M *ᵥ z := by
      unfold M
      rw [← toLin'_apply,toLin'_toMatrix']
      rfl
    rw [he,mulVec,dotProduct,Fin.sum_univ_two]
  exact ⟨fun z ↦ ha z 0,fun z ↦ ha z 1⟩

theorem from_coeff (h : a*d-b*c ≠ 0) : ∃ w : Rows K ≃ₗ[K] Rows K, Coeff w a b c d := by
  let M : Matrix (Fin 2) (Fin 2) K := !![a,b;c,d]
  have hu : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_two]
    exact h))
  obtain ⟨i⟩ := hu.nonempty_invertible
  let w := M.toLinearEquiv' i
  have he (z : Rows K) : w z = M *ᵥ z := by
    change w.toLinearMap z = _
    rw [show w.toLinearMap = _ from toLinearEquiv'_apply M i,toLin'_apply]
  refine ⟨w,fun z ↦ ?_,fun z ↦ ?_⟩ <;>
    rw [he,mulVec,dotProduct,Fin.sum_univ_two] <;> rfl

end TerminalGeometry.RegularPencil

end

end PencilCoefficients

section PencilOperator

/-! A regular ordered pencil is recorded by a single operator. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

abbrev op (h : Regular B first) := ratio h second

def line (T : End K U) (a b : K) : End K U := a • 1 + b • T

theorem line_apply (T : End K U) (x : U) :
    line T a b x = a • x + b • T x := rfl

theorem ratio_row (h : Regular B first) (l : Dual K (Rows K))
    (he : ∀ z, l z = a*z 0 + b*z 1) :
    ratio h l = line (op h) a b := by
  apply LinearMap.ext
  intro x
  apply h.ext
  intro y
  rw [ratio_spec,he,line_apply,map_add,map_smul,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,map_smul]
  unfold op
  rw [ratio_spec]
  rfl

theorem Coeff.rows (hw : Coeff w a b c d) (h : Regular B first) :
    ratio h (w.dualMap first) = line (op h) a b ∧
    ratio h (w.dualMap second) = line (op h) c d :=
  ⟨ratio_row h _ hw.1,ratio_row h _ hw.2⟩

theorem split_rows {x y : Rows K} (ha : first x = first y) (hb : second x = second y) :
    x = y := by
  funext i
  fin_cases i
  · exact ha
  exact hb

end TerminalGeometry.RegularPencil

end

end PencilOperator

section PencilShear

/-! Absorbing the final vector into a change of outputs and the same change of inputs. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

open RegularPencil

def move (w : Pair K ≃ₗ[K] Pair K) : Four K ≃ₗ[K] Four K :=
  ((LinearEquiv.refl K K).prodCongr w).prodCongr (LinearEquiv.refl K K)

theorem move_apply (w : Pair K ≃ₗ[K] Pair K) (p : Four K) :
    move w p = ((p.1.1,w p.1.2),p.2) := rfl

theorem move_table (w : Pair K ≃ₗ[K] Pair K) (d : Pair K) (p q : Four K) :
    w (fourForm d p q) = fourForm (w d) (move w p) (move w q) := by
  simp only [fourForm,threeForm,map_add,map_smul,move_apply]

def standard (K : Type*) [Field K] : Pair K := ![1,0]

theorem straighten (d : Pair K) (hd : d ≠ 0) :
    ∃ w : Pair K ≃ₗ[K] Pair K, w d = standard K := by
  by_cases h₀ : d 0 = 0
  · have h₁ : d 1 ≠ 0 := by
      intro h₁
      apply hd
      funext i
      fin_cases i
      exacts [h₀,h₁]
    obtain ⟨w,hw⟩ := from_coeff (show 0*(0 : K) - (d 1)⁻¹*1 ≠ 0 by simp [h₁])
    refine ⟨w,?_⟩
    apply split_rows
    · exact (hw.1 d).trans (by simp [h₁,first,standard])
    exact (hw.2 d).trans (by simp [h₀,second,standard])
  obtain ⟨w,hw⟩ := from_coeff (show (d 0)⁻¹ * d 0 - 0*(-d 1) ≠ 0 by simp [h₀])
  refine ⟨w,?_⟩
  apply split_rows
  · exact (hw.1 d).trans (by simp [h₀,first,standard])
  exact (hw.2 d).trans (by simp [mul_comm,second,standard])

/-- The apparent parameter f in the residual square is removable by a shear. -/
theorem shear (f : K) :
    ∃ w : Pair K ≃ₗ[K] Pair K, (∀ z, w z 0 = z 0) ∧ (∀ z, w z 1 = z 1 - f*z 0) ∧
      ∀ p q, w (fourForm ![1,f] p q) = fourForm (standard K) (move w p) (move w q) := by
  obtain ⟨w,hw⟩ := from_coeff (show (1 : K)*1 - 0*(-f) ≠ 0 by simp)
  have ha (z) : w z 0 = z 0 := by simp [hw.1]
  have hb (z) : w z 1 = z 1 - f*z 0 := by simp [hw.2,neg_add_eq_sub]
  have he : w ![1,f] = standard K := by
    funext i
    fin_cases i <;> simp [ha,hb,standard]
  exact ⟨w,ha,hb,fun p q ↦ by rw [move_table,he]⟩

end TerminalGeometry.SingularPencil

end

end PencilShear

section SingularNormal

/-! Uniqueness of the essential singular pencil on three or four variables. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V}

def Normal {U : Type*} [AddCommGroup U] [Module K U]
    (A B : V →ₗ[K] Dual K V) (F : U → U → Pair K) : Prop :=
  ∃ (w : Pair K ≃ₗ[K] Pair K) (g : V ≃ₗ[K] U),
    ∀ u v, w (values A B u v) = F (g u) (g v)

theorem Normal.compare {U V' : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V'] [Module K V'] {A' B' : V' →ₗ[K] Dual K V'} {F : U → U → Pair K}
    (h : Normal A B F) (k : Normal A' B' F) :
    ∃ (w : Pair K ≃ₗ[K] Pair K) (g : V ≃ₗ[K] V'),
      ∀ u v, w (values A B u v) = values A' B' (g u) (g v) := by
  obtain ⟨w,g,hg⟩ := h
  obtain ⟨r,f,hf⟩ := k
  refine ⟨w.trans r.symm,g.trans f.symm,fun u v ↦ ?_⟩
  apply r.injective
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,hg,hf]
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

variable [FiniteDimensional K V] [Infinite K] [NeZero (2 : K)]

theorem AllSingular.normal_three (h : AllSingular A B) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) (hd : finrank K V = 3) (he : Essential A B) :
    Normal A B threeForm := by
  obtain ⟨x,y,hl⟩ := h.link hs hs' (by omega) he
  obtain ⟨e,hf⟩ := hl.frame hs hs'
  let g := LinearEquiv.ofBijective _ (hf.full_three hd)
  refine ⟨LinearEquiv.refl _ _,g.symm,fun u v ↦ ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective u
  obtain ⟨q,rfl⟩ := g.surjective v
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact hf.table_three p q

theorem AllSingular.normal_four (h : AllSingular A B) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) (hd : finrank K V = 4) (he : Essential A B) :
    Normal A B (fourForm (standard K)) := by
  obtain ⟨x,y,hl⟩ := h.link hs hs' hd.le he
  obtain ⟨e,hf⟩ := hl.frame hs hs'
  obtain ⟨z,hn,hz⟩ := hf.extra hd
  let g := LinearEquiv.ofBijective _ (hf.full_four hd hn hz)
  obtain ⟨w,hw⟩ := straighten _ (hf.active_value hd he hn hz)
  refine ⟨w,g.symm.trans (move w),fun u v ↦ ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective u
  obtain ⟨q,rfl⟩ := g.surjective v
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rw [show values A B (g p) (g q) = _ from hf.table_four hz p q,move_table,hw]

end TerminalGeometry.SingularPencil

end

end SingularNormal
