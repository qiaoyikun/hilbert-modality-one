import HilbertModality.FiberCells
import HilbertModality.QuadraticRank
import HilbertModality.Terminal.Stabilizers
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Abel

section NormalizedParameters

/-!
# Dimension bounds from normalized parameters

Separate one nonzero coordinate by covering the normalized values with
coordinate hyperplanes. The parameter set need not be constructible.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {Ω ι : Type} {x : Ω → ι → ℂ}

theorem one_coordinate [Fintype ι] (i : ι) :
    affineDim {z : ι → ℂ | z i = 1} ≤ natDim (Fintype.card ι - 1) := by
  classical
  let S := {z : ι → ℂ // z i = 1}
  let y (z : S) (j : {k // k ≠ i}) := z.val j.val
  have hp (j : ι) : PolyOn y (fun z ↦ z.val j) := by
    by_cases h : j = i
    · subst j
      exact (PolyOn.const _ 1).congr fun z ↦ z.property.symm
    exact PolyOn.coord y ⟨j,h⟩
  have hr : {z : ι → ℂ | z i = 1} = Set.range (fun z : S ↦ z.val) :=
    by ext z; exact ⟨fun h ↦ ⟨⟨z,h⟩,rfl⟩,fun ⟨w,hw⟩ ↦ hw ▸ w.property⟩
  rw [hr]
  refine (affineDim_param_le (x := fun z : S ↦ z.val) hp).trans
    ((affineDim_mono (Set.subset_univ _)).trans ?_)
  rw [Extra.univ_dim]
  exact natDim_le_natDim.mpr (by
    have hl : Fintype.card {k // k ≠ i} < Fintype.card ι :=
      Fintype.card_subtype_lt (x := i) (fun h ↦ h rfl)
    omega)

theorem normalized_parameters [Fintype ι] (h : ∀ t, ∃ i, x t i = 1) :
    affineDim (Set.range x) ≤ natDim (Fintype.card ι - 1) := by
  have hs : Set.range x ⊆ ⋃ i, {z : ι → ℂ | z i = 1} := by
    rintro _ ⟨t,rfl⟩
    exact Set.mem_iUnion.mpr (h t)
  exact (affineDim_mono hs).trans (affineDim_iUnion_le one_coordinate)

end TerminalGeometry.Presentation

end

end NormalizedParameters

section PolynomialQuotients

/-!
# A parameter bound for families of quotients

The input is a polynomial family of linear maps with prescribed
kernels. On a normalized quotient chart one only needs to invert
the frame determinant.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {Ω ι : Type} {x : Ω → ι → ℂ} {H : HF} {u : Marks H}

theorem chart_parameters [Finite ι] (a : Ω → Entry u) (L : Ω → BottomMap H)
    (hk : ∀ t z, wide H (L t) z = 0 ↔ z ∈ (a t).point.J)
    (hp : ∀ z j, PolyOn x (fun t ↦ L t z j)) :
    affineDim (Set.range (fun t ↦ chartCoords (a t))) ≤ affineDim (Set.range x) := by
  let d (t : Ω) := (frame u (rows u (L t))).det
  have hn (t) : GoodFrame u (L t) := by
    refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp ?_))
    intro v w he
    obtain ⟨z,hz⟩ := normalized_surjective (a t).norm.1 (v-w)
    apply sub_eq_zero.mp
    rw [← hz,(a t).norm.2,← hk,wide_eq_frame (a t).norm.1 (a t).norm.2 (hk t),
      hz,Matrix.mulVec_sub,he,sub_self]
  have hd : PolyOn x d :=
    PolyOn.det (M := fun t ↦ frame u (rows u (L t)))
      (polyOn_frame u _ fun j ↦ hp (u j.1) j.2)
  have hl (z j) : PolyOn (invertCoord x d) (fun t ↦ L t z j) := by
    obtain ⟨p,he⟩ := hp z j
    exact (PolyOn.eval (y := x) (fun i ↦ PolyOn.coord (invertCoord x d) (.inl i)) p).congr
      fun t ↦ (he t).symm
  have hz := polyOn_chart (u := u) (J := fun t ↦ (a t).point.J) (q := fun t ↦ (a t).q)
    (L := L) (fun t ↦ (a t).norm.1) (fun t ↦ (a t).norm.2) hk hn
    (PolyOn.coord (invertCoord x d) (.inr ())) hl
  exact (affineDim_param_le (x := fun t ↦ chartCoords (a t))
    (y := invertCoord x d) (fun i ↦ hz i.1 i.2)).trans_eq
      (affineDim_invertCoord (mem_funcs.mpr hd) hn)

end TerminalGeometry.Presentation

end

end PolynomialQuotients

section SymmetricSquare

/-!
# Symmetric products and their quadratic forms

We take the unordered pairs used in the companion as a basis of the symmetric
square. The resulting covariant square of a change of basis pulls quadratic
forms back along its transpose.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.SymSq

abbrev Space (n : ℕ) := Sym2 (Fin n) → ℂ
abbrev Product (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] V

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def basis (n : ℕ) := Pi.basisFun ℂ (Sym2 (Fin n))

theorem dim (n : ℕ) : finrank ℂ (Space n) = monomialCount n 2 := by
  simp [Space, Quad.card_sym]

def mul (n : ℕ) : Product n (Space n) :=
  let B := Pi.basisFun ℂ (Fin n)
  B.constr ℂ (fun i ↦ B.constr ℂ (fun j ↦ basis n s(i,j)))

theorem bv (i : Fin n) : basisVector i = Pi.basisFun ℂ (Fin n) i :=
  (Pi.basisFun_apply _ _ _).symm

theorem mul_basis (i j : Fin n) :
    mul n (basisVector i) (basisVector j) = basis n s(i,j) := by
  rw [bv, bv]
  simp only [mul, Basis.constr_basis]

theorem product_ext {A B : Product n V}
    (h : ∀ i j, A (basisVector i) (basisVector j) = B (basisVector i) (basisVector j)) :
    A = B :=
  (Pi.basisFun ℂ (Fin n)).ext fun i ↦ (Pi.basisFun ℂ (Fin n)).ext fun j ↦ by
    simpa only [bv] using h i j

theorem mul_symm (u v : Vec n) : mul n u v = mul n v u := by
  have h : mul n = (mul n).flip := by
    apply product_ext
    intro i j
    rw [LinearMap.flip_apply, mul_basis, mul_basis, Sym2.eq_swap]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

/-- Factor a symmetric multiplication through the symmetric square. -/
def lift (A : Product n V) (h : ∀ x y, A x y = A y x) : Space n →ₗ[ℂ] V :=
  (basis n).constr ℂ (Sym2.lift ⟨fun i j ↦ A (basisVector i) (basisVector j),
    fun _ _ ↦ h _ _⟩)

theorem lift_mul (A : Product n V) (h : ∀ x y, A x y = A y x) (x y : Vec n) :
    lift A h (mul n x y) = A x y := by
  have he : (mul n).compr₂ (lift A h) = A := by
    apply product_ext
    intro i j
    rw [LinearMap.compr₂_apply, mul_basis, lift, Basis.constr_basis, Sym2.lift_mk]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

theorem hom_ext {A B : Space n →ₗ[ℂ] V}
    (h : ∀ x y, A (mul n x y) = B (mul n x y)) : A = B := by
  apply (basis n).ext
  intro a
  refine Sym2.inductionOn a fun i j ↦ ?_
  rw [← mul_basis]
  exact h _ _

def symMap (g : Vec n →ₗ[ℂ] Vec n) : Space n →ₗ[ℂ] Space n :=
  lift ((mul n).compl₁₂ g g) fun _ _ ↦ mul_symm _ _

theorem symMap_mul (g : Vec n →ₗ[ℂ] Vec n) (x y : Vec n) :
    symMap g (mul n x y) = mul n (g x) (g y) := lift_mul _ _ _ _

theorem symMap_inv (g : Vec n ≃ₗ[ℂ] Vec n) :
    (symMap g.symm.toLinearMap).comp (symMap g.toLinearMap) = LinearMap.id := by
  apply hom_ext
  intro x y
  simp only [LinearMap.comp_apply, symMap_mul, LinearEquiv.coe_coe, g.symm_apply_apply,
    LinearMap.id_apply]

def act (g : Vec n ≃ₗ[ℂ] Vec n) : Space n ≃ₗ[ℂ] Space n :=
  LinearEquiv.ofLinear (symMap g.toLinearMap) (symMap g.symm.toLinearMap)
    (symMap_inv g.symm) (symMap_inv g)

theorem act_mul (g : Vec n ≃ₗ[ℂ] Vec n) (x y : Vec n) :
    act g (mul n x y) = mul n (g x) (g y) := symMap_mul _ _ _

def dual (n : ℕ) := (Pi.basisFun ℂ (Fin n)).toDualEquiv

theorem dual_basis (i : Fin n) (x : Vec n) : dual n (basisVector i) x = x i := by
  rw [bv]
  simp only [dual, Basis.toDualEquiv_apply, Basis.toDual_apply_right, Pi.basisFun_repr]

theorem dual_symm (x y : Vec n) : dual n x y = dual n y x := by
  have h : (dual n).toLinearMap = (dual n).toLinearMap.flip := by
    apply product_ext
    intro i j
    simp only [LinearMap.flip_apply, LinearEquiv.coe_coe, dual_basis]
    simp [basisVector, Pi.single_apply, eq_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

def transpose (g : Vec n ≃ₗ[ℂ] Vec n) : Vec n ≃ₗ[ℂ] Vec n :=
  ((dual n).trans g.dualMap).trans (dual n).symm

theorem dual_transpose (g : Vec n ≃ₗ[ℂ] Vec n) (x y : Vec n) :
    dual n (transpose g x) y = dual n x (g y) := by
  simp only [transpose, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply]

theorem transpose_transpose (g : Vec n ≃ₗ[ℂ] Vec n) : transpose (transpose g) = g := by
  apply LinearEquiv.ext
  intro x
  apply (dual n).injective
  apply LinearMap.ext
  intro y
  rw [dual_transpose, dual_symm x, dual_transpose, dual_symm y]

end TerminalGeometry.SymSq

end

end SymmetricSquare

section TerminalEvaluation

/-!
# Evaluating a power of a linear form

The coordinate pairing and transpose are the ones used in degree two.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Terminal

variable {H K : HF} {m n : ℕ}

theorem eval_linear (x y : Vec n) :
    MvPolynomial.aeval y (linearForm x) = SymSq.dual n x y := by
  conv_rhs => rw [← expand x]
  simp only [linearForm,map_sum,map_smul,MvPolynomial.aeval_X,LinearMap.sum_apply,
    LinearMap.smul_apply,SymSq.dual_basis]

theorem sample_power (x y : Vec (embDim H)) :
    sample (H := H) y (purePower H x) = (SymSq.dual _ x y) ^ lastDegree H := by
  change MvPolynomial.aeval y (part (le_refl (lastDegree H))
    (lin H x ^ lastDegree H)) = _
  have hh : (linearForm x ^ lastDegree H).IsHomogeneous (lastDegree H) := by
    simpa only [one_mul] using (linearForm_homogeneous x).pow (lastDegree H)
  rw [← linearForm_proj,← map_pow,part_proj,
    MvPolynomial.homogeneousComponent_of_mem hh,if_pos rfl,map_pow,eval_linear]

def identifyVec (h : n = m) : Vec n ≃ₗ[ℂ] Vec m := by
  cases h
  exact LinearEquiv.refl _ _

theorem letters_symm (h : n = m) : (identifyVec h).symm = identifyVec h.symm := by
  cases h
  rfl

theorem letters_dual (h : n = m) (x : Vec n) (y : Vec m) :
    SymSq.dual m (identifyVec h x) y = SymSq.dual n x (identifyVec h.symm y) := by
  cases h
  rfl

namespace Paired
variable (h : Paired H K)

theorem eval_power (x : Vec (embDim H)) (y : Vec (embDim K)) :
    sample (identifyVec h.letters x) (purePower K y) =
      sample (identifyVec h.letters.symm y) (purePower H x) := by
  rw [sample_power,sample_power,SymSq.dual_symm,letters_dual,h.degree]

theorem row (z : W H) : ∃ φ : Dual ℂ (W K), ∀ y, φ (purePower K y) =
    sample (identifyVec h.letters.symm y) z := by
  have hz : z ∈ Submodule.span ℂ (Set.range (purePower H)) := by rw [power_span]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨sample (identifyVec h.letters x),h.eval_power x⟩
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun z ↦ by rw [map_add,LinearMap.add_apply,hf,hg]⟩
  | smul c x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨c • f,fun z ↦ by rw [map_smul,LinearMap.smul_apply,hf]⟩

end Paired

end TerminalGeometry.Terminal

end

end TerminalEvaluation

section TerminalChanges

/-!
# Only the linear part acts on the last power

Invertibility of this linear part can be read directly on pure powers.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Terminal

theorem power_difference {A : Type*} [CommRing A] {I : Ideal A}
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (he : x-y ∈ I^2) (d : ℕ) :
    x^d-y^d ∈ I^(d+1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    apply Ideal.add_mem
    · rw [pow_succ]
      exact Ideal.mul_mem_mul ih hx
    rw [show n+1+1 = n+2 by omega,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hy n) he

variable {H : HF}

abbrev Move (H : HF) := Trunc H ≃ₐ[ℂ] Trunc H
abbrev Change (H : HF) := Vec (embDim H) ≃ₗ[ℂ] Vec (embDim H)

def action (f : Move H) : W H ≃ₗ[ℂ] W H :=
  f.toLinearEquiv.ofSubmodules _ _ (carries_power f (lastDegree H))

theorem action_val (f : Move H) (z : W H) : (action f z).val = f z.val := rfl

def Acts (f : Move H) (g : Change H) : Prop :=
  ∀ x, action f (purePower H x) = purePower H (g x)

theorem realize (g : Change H) : ∃ f : Move H, Acts f g := by
  obtain ⟨f,_,hf⟩ := linear_move (H := H) g
  obtain ⟨b,_,hb⟩ := linear_move (H := H) g.symm
  have h₁ : f.comp b = AlgHom.id ℂ _ := by
    apply PlaneCubic.ext
    intro x
    rw [AlgHom.comp_apply,hb,hf,g.apply_symm_apply,AlgHom.id_apply]
  have h₂ : b.comp f = AlgHom.id ℂ _ := by
    apply PlaneCubic.ext
    intro x
    rw [AlgHom.comp_apply,hf,hb,g.symm_apply_apply,AlgHom.id_apply]
  refine ⟨AlgEquiv.ofAlgHom f b h₁ h₂,fun x ↦ Subtype.ext ?_⟩
  change f (lin H x ^ lastDegree H) = lin H (g x) ^ lastDegree H
  rw [map_pow,hf]

theorem power_zero {x : Vec (embDim H)} (hx : purePower H x = 0) : x = 0 := by
  funext i
  have h := sample_power (H := H) x (basisVector i)
  rw [hx,map_zero,SymSq.dual_symm,SymSq.dual_basis] at h
  exact by_contra fun hn ↦ pow_ne_zero (lastDegree H) hn h.symm

theorem first_order (f : Move H) : ∃ g : Vec (embDim H) →ₗ[ℂ] Vec (embDim H),
    ∀ x, f (lin H x) - lin H (g x) ∈ power H 2 := by
  have hv (i) : ∃ y, f (lin H (basisVector i)) - lin H y ∈ power H 2 := by
    obtain ⟨_,⟨y,rfl⟩,he⟩ := exists_linear_part (T := LinearMap.range (lin H))
      (fun j ↦ ⟨_,lin_basis j⟩) _ (carries_plus f (lin_mem (basisVector i)))
    exact ⟨y,he⟩
  choose y hy using hv
  let g := (Pi.basisFun ℂ _).constr ℂ y
  have hg (i) : g (basisVector i) = y i := by
    rw [show basisVector i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm]
    exact Basis.constr_basis _ _ _ _
  refine ⟨g,fun x ↦ ?_⟩
  rw [← expand x]
  simp only [map_sum,map_smul,hg,← Finset.sum_sub_distrib,← smul_sub]
  exact (power H 2).sum_mem fun i _ ↦ (power H 2).smul_mem _ (hy i)


theorem linear_part (hd : 0 < lastDegree H) (f : Move H) : ∃ g : Change H, Acts f g := by
  obtain ⟨g,hg⟩ := first_order f
  have hf (x) : action f (purePower H x) = purePower H (g x) := by
    apply Subtype.ext
    rw [action_val]
    change f (lin H x ^ lastDegree H) = lin H (g x) ^ lastDegree H
    rw [map_pow]
    have he := power_difference (carries_plus f (lin_mem x)) (lin_mem (g x)) (hg x)
      (lastDegree H)
    rwa [plusIdeal_nilpotent,Ideal.mem_bot,sub_eq_zero] at he
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply power_zero
    apply (action f).injective
    rw [hf,hx]
    apply Subtype.ext
    rw [action_val]
    change lin H 0 ^ lastDegree H = f 0
    rw [map_zero,map_zero,zero_pow hd.ne']
  exact ⟨LinearEquiv.ofInjectiveEndo g hi,hf⟩

end TerminalGeometry.Terminal

end

end TerminalChanges

section TerminalPairing

/-!
# A perfect apolar pairing of the two terminal layers
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def pairing : W H →ₗ[ℂ] Dual ℂ (W K) where
  toFun z := (h.row z).choose
  map_add' z w := by
    apply power_ext
    intro x
    rw [LinearMap.add_apply,(h.row _).choose_spec,(h.row _).choose_spec,
      (h.row _).choose_spec,map_add]
  map_smul' c z := by
    apply power_ext
    intro x
    rw [LinearMap.smul_apply,(h.row _).choose_spec,(h.row _).choose_spec,map_smul]
    rfl

theorem pairing_power (z : W H) (y : Vec (embDim K)) :
    h.pairing z (purePower K y) = sample (identifyVec h.letters.symm y) z :=
  (h.row z).choose_spec y

theorem pairing_injective : Function.Injective h.pairing := by
  intro z w he
  apply sample_separates
  intro x
  obtain ⟨y,rfl⟩ := (identifyVec h.letters.symm).surjective x
  rw [← h.pairing_power,← h.pairing_power,he]

def polar : W H ≃ₗ[ℂ] Dual ℂ (W K) := by
  have := finiteDimensional_trunc H
  have := finiteDimensional_trunc K
  have he : finrank ℂ (W H) = finrank ℂ (Dual ℂ (W K)) := by
    rw [Subspace.dual_finrank_eq,h.left.size,h.right.size,Nat.add_comm]
  exact LinearEquiv.ofBijective h.pairing ⟨h.pairing_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp h.pairing_injective⟩

theorem polar_power (z : W H) (y : Vec (embDim K)) :
    h.polar z (purePower K y) = sample (identifyVec h.letters.symm y) z :=
  h.pairing_power z y

theorem polar_powers (x : Vec (embDim H)) (y : Vec (embDim K)) :
    h.polar (purePower H x) (purePower K y) =
      (SymSq.dual _ x (identifyVec h.letters.symm y)) ^ lastDegree H := by
  rw [polar_power,sample_power]

theorem polar_symm (z : W H) (w : W K) : h.polar z w = h.flip.polar w z := by
  have he : h.polar.toLinearMap = h.flip.polar.toLinearMap.flip := by
    apply power_ext
    intro x
    apply power_ext
    intro y
    simp only [LinearMap.flip_apply,LinearEquiv.coe_coe,polar_power]
    exact (h.eval_power _ _).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun he z) w

end TerminalGeometry.Terminal.Paired

end

end TerminalPairing

section TerminalPerp

/-!
# Orthogonal complements as presentation spaces
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def perp (S : Submodule ℂ (W H)) : Submodule ℂ (W K) :=
  S.dualAnnihilator.comap h.flip.polar.toLinearMap

theorem mem_perp (S : Submodule ℂ (W H)) (w : W K) :
    w ∈ h.perp S ↔ ∀ z ∈ S, h.polar z w = 0 := by
  change h.flip.polar w ∈ S.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  simp_rw [h.polar_symm]

theorem dim_perp (S : Submodule ℂ (W H)) :
    finrank ℂ S + finrank ℂ (h.perp S) = lastSize H + lastSize K := by
  have := finiteDimensional_trunc H
  rw [perp,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,h.left.size]

@[simp] theorem perp_perp (S : Submodule ℂ (W H)) : h.flip.perp (h.perp S) = S := by
  have := finiteDimensional_trunc H
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact (h.flip.mem_perp _ z).mpr fun w hw ↦ (h.polar_symm z w).symm.trans
      ((h.mem_perp _ _).mp hw _ hz)
  have he := h.dim_perp S
  have hf := h.flip.dim_perp (h.perp S)
  omega

def opposite (a : Space H) : Space K :=
  h.right.present (h.perp (plane a)) (by
    have he := h.dim_perp (plane a)
    rw [h.left.plane_dim] at he
    omega)

@[simp] theorem plane_opposite (a : Space H) : plane (h.opposite a) = h.perp (plane a) :=
  h.right.plane_present _ _

@[simp] theorem opposite_opposite (a : Space H) : h.flip.opposite (h.opposite a) = a := by
  apply h.left.plane_injective
  rw [plane_opposite,plane_opposite,perp_perp]

def presentations : Space H ≃ Space K where
  toFun := h.opposite
  invFun := h.flip.opposite
  left_inv := h.opposite_opposite
  right_inv := h.flip.opposite_opposite

end TerminalGeometry.Terminal.Paired

end

end TerminalPerp

section TerminalAdjoint

/-!
# The transpose substitution

For every full change of generators there is a substitution on the
other truncation adjoint to it in the apolar pairing. Here the adjoint
acts backwards, so the comparison of the orbit maps uses its inverse.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def transposed (g : Change H) : Change K :=
  let e := identifyVec h.letters
  (e.symm.trans (SymSq.transpose g)).trans e

theorem transposed_pair (g : Change H) (x : Vec (embDim H)) (y : Vec (embDim K)) :
    SymSq.dual _ (g x) (identifyVec h.letters.symm y) =
    SymSq.dual _ x (identifyVec h.letters.symm (h.transposed g y)) := by
  rw [← letters_symm h.letters,SymSq.dual_symm,← SymSq.dual_transpose,SymSq.dual_symm]
  simp only [transposed,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem has_adjoint (f : Move H) :
    ∃ b : Move K, ∀ z w, h.polar (action f z) w = h.polar z (action b w) := by
  obtain ⟨g,hg⟩ := linear_part (by have := h.left.degree; omega) f
  obtain ⟨b,hb⟩ := realize (h.transposed g)
  refine ⟨b,?_⟩
  let L := h.polar.toLinearMap.comp (action f).toLinearMap
  let R := (action b).dualMap.toLinearMap.comp h.polar.toLinearMap
  have he : L = R := by
    apply power_ext
    intro x
    apply power_ext
    intro y
    change h.polar (action f (purePower H x)) (purePower K y) =
      h.polar (purePower H x) (action b (purePower K y))
    rw [hg,hb,polar_powers,polar_powers,h.transposed_pair]
  exact fun z w ↦ DFunLike.congr_fun (DFunLike.congr_fun he z) w

theorem move_perp {S T : Submodule ℂ (W H)} (f : Move H)
    (hf : ∀ z, z ∈ S ↔ action f z ∈ T) :
    ∃ b : Move K, ∀ w, w ∈ h.perp T ↔ action b w ∈ h.perp S := by
  obtain ⟨b,hb⟩ := h.has_adjoint f
  refine ⟨b,fun w ↦ ?_⟩
  rw [mem_perp,mem_perp]
  constructor
  · intro h₁ z hz
    rw [← hb]
    exact h₁ _ ((hf _).mp hz)
  intro h₁ z hz
  obtain ⟨x,rfl⟩ := (action f).surjective z
  rw [hb]
  exact h₁ _ ((hf _).mpr hz)

end TerminalGeometry.Terminal.Paired

end

end TerminalAdjoint

section TerminalOrbits

/-!
# Complementary terminal layers on unmarked algebras
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H K : HF} {r : ℕ}

theorem Shape.orbit_iff (h : Shape H r) (a b : Space H) :
    classOf a = classOf b ↔ ∃ f : Move H, ∀ z, z ∈ plane a ↔ action f z ∈ plane b := by
  rw [eq_comm]
  change b ∈ fiber (classOf a) ↔ _
  rw [mem_fiber_iff]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun z ↦ ?_⟩
    rw [plane_mem,plane_mem,hf,action_val,
      Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
    exact ⟨fun hz ↦ ⟨_,hz,rfl⟩,fun ⟨w,hw,he⟩ ↦ (f.injective he) ▸ hw⟩
  rintro ⟨f,hf⟩
  refine ⟨f,Ideal.ext fun y ↦ ?_⟩
  rw [Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
  constructor
  · intro hy
    let z : W H := ⟨y,(h.subspace b.mem).1 hy⟩
    obtain ⟨x,hx⟩ := (action f).surjective z
    refine ⟨x.val,(hf x).mpr ?_,congrArg Subtype.val hx⟩
    rw [hx]
    exact hy
  rintro ⟨x,hx,rfl⟩
  exact (hf ⟨x,(h.subspace a.mem).1 hx⟩).mp hx

end TerminalGeometry.Terminal

namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem opposite_congr {a b : Space H} (he : classOf a = classOf b) :
    classOf (h.opposite a) = classOf (h.opposite b) := by
  obtain ⟨f,hf⟩ := (h.left.orbit_iff _ _).mp he
  symm
  rw [h.right.orbit_iff,plane_opposite,plane_opposite]
  exact h.move_perp f hf

theorem opposite_iff (a b : Space H) :
    classOf (h.opposite a) = classOf (h.opposite b) ↔ classOf a = classOf b := by
  refine ⟨fun he ↦ ?_,h.opposite_congr⟩
  simpa only [opposite_opposite] using h.flip.opposite_congr he

def dual (a : Classes H) : Classes K :=
  classOf (h.opposite ((classOf_surjective H a).choose))

theorem dual_class (a : Space H) : h.dual (classOf a) = classOf (h.opposite a) :=
  h.opposite_congr (classOf_surjective H _).choose_spec

@[simp] theorem dual_dual (a : Classes H) : h.flip.dual (h.dual a) = a := by
  obtain ⟨b,rfl⟩ := classOf_surjective H a
  rw [dual_class,dual_class,opposite_opposite]

def dualEquiv : Classes H ≃ Classes K :=
  ⟨h.dual,h.flip.dual,h.dual_dual,h.flip.dual_dual⟩

theorem fiber_iff (a : Classes H) (b : Space H) :
    h.opposite b ∈ fiber (h.dual a) ↔ b ∈ fiber a := by
  change classOf (h.opposite b) = h.dual a ↔ classOf b = a
  rw [← dual_class]
  exact h.dualEquiv.injective.eq_iff

end TerminalGeometry.Terminal.Paired

end

end TerminalOrbits

section TerminalNumerics

/-!
# Recovering a full-growth profile from the ranks of powers
-/

open HilbertModality HilbertModality.PlaneCubic
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

include h

theorem letters_pos : 0 < embDim H := by
  have hw := h.well
  have hd := h.degree
  match H with
  | [] | [_] => simp [lastDegree] at hd
  | _ :: m :: H =>
    simp [wellFormed] at hw
    exact hw.2.1

theorem positive_last : 0 < lastSize H := by
  have hw := h.well
  have hd := h.degree
  rw [wellFormed,Bool.and_eq_true,List.all_eq_true] at hw
  have hl : lastDegree H < H.length := by unfold lastDegree at *; omega
  rw [lastSize,List.drop_eq_getElem_cons hl,List.sum_cons]
  have hm : H[lastDegree H] ∈ H.tail := by
    rw [← List.drop_one]
    exact List.mem_of_mem_drop (i := lastDegree H - 1) (by
      rw [List.drop_drop,show 1+(lastDegree H-1) = lastDegree H by omega,
        List.drop_eq_getElem_cons hl]
      exact List.mem_cons_self)
  have ht := of_decide_eq_true (hw.2 _ hm)
  omega

theorem slots : lastSize H + r = monomialCount (embDim H) (lastDegree H) := by
  have hn := h.letters_pos
  have hd := h.degree
  let n := embDim H
  let d := lastDegree H
  have ht := same_ranks (H := H) (K := profile n d (monomialCount n d))
    (emb _ _ hd).symm (Terminal.degree n d _).symm d
  rw [h.ranks d (by omega) le_rfl, rank_full (full hn hd) d,tail_sum _ _ le_rfl,
    List.drop_eq_nil_of_le (by simp : (lower n d).length ≤ d),List.sum_nil,zero_add] at ht
  exact ht

theorem profile_eq : H = profile (embDim H) (lastDegree H) (lastSize H) := by
  let K := profile (embDim H) (lastDegree H) (lastSize H)
  have hk : Shape K r := shape h.letters_pos h.degree h.positive_last h.slots
  have hn : embDim H = embDim K := (emb _ _ h.degree).symm
  have hd : lastDegree H = lastDegree K := (Terminal.degree _ _ _).symm
  have hl : H.length = K.length := by
    have hh := h.degree
    unfold lastDegree at hd hh
    omega
  have same (i : ℕ) (hi : 1 ≤ i) : (H.drop i).sum = (K.drop i).sum := by
    by_cases ht : i ≤ lastDegree H
    · have hr := same_ranks hn hd i
      rw [h.ranks _ hi ht,hk.ranks _ hi (ht.trans_eq hd)] at hr
      exact Nat.add_right_cancel hr
    have he : H.length ≤ i := by unfold lastDegree at ht; omega
    rw [List.drop_eq_nil_of_le he,List.drop_eq_nil_of_le (hl.ge.trans he)]
  change H = K
  apply List.ext_getElem hl
  intro i hi hj
  cases i with
  | zero =>
    have hh : H.head? = K.head? :=
      (show H.head? = some 1 by
        simpa [wellFormed] using (Bool.and_eq_true _ _).mp h.well |>.1).trans
        (head _ _ h.degree).symm
    simpa [List.head?_eq_getElem?,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using hh
  | succ i =>
    have hu := same (i+1) (by omega)
    rw [List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj,List.sum_cons,List.sum_cons,
      same _ (by omega)] at hu
    exact Nat.add_right_cancel hu

omit h in
theorem characterize (H : HF) (r : ℕ) :
    Shape H r ↔ ∃ n d q, 0 < n ∧ 2 ≤ d ∧ 0 < q ∧ q + r = monomialCount n d ∧
      H = profile n d q := by
  refine ⟨fun a ↦ ⟨_,_,_,a.letters_pos,a.degree,a.positive_last,a.slots,a.profile_eq⟩,?_⟩
  rintro ⟨n,d,q,hn,hd,hq,hs,rfl⟩
  exact shape hn hd hq hs

end TerminalGeometry.Terminal.Shape

end TerminalNumerics

section ProjectiveMoves

/-!
# Projective coordinates on terminal presentation orbits
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {r : ℕ}

abbrev MatrixIndex (H : HF) := Fin (embDim H) × Fin (embDim H)

def entries (g : Change H) (ij : MatrixIndex H) := g (basisVector ij.1) ij.2

theorem normalize_change (hn : 0 < embDim H) (g : Change H) :
    ∃ (k : Change H) (s : ℂ), s ≠ 0 ∧ (∃ i, entries k i = 1) ∧ ∀ x, k x = s • g x := by
  let i : Fin (embDim H) := ⟨0,hn⟩
  have h : ∃ j, g (basisVector i) j ≠ 0 := by
    by_contra! hh
    have he : g (basisVector i) = g 0 := by rw [map_zero]; exact funext hh
    have he' := congrFun (g.injective he) i
    simp [basisVector] at he'
  obtain ⟨j,hj⟩ := h
  let s := (g (basisVector i) j)⁻¹
  have hs := inv_ne_zero hj
  let k := g.trans (LinearEquiv.smulOfNeZero ℂ _ s hs)
  refine ⟨k,s,hs,⟨(i,j),?_⟩,fun _ ↦ rfl⟩
  exact inv_mul_cancel₀ hj

theorem action_scaled {f b : Move H} {g k : Change H} {s : ℂ}
    (hf : Acts f g) (hb : Acts b k) (he : ∀ x, k x = s • g x) (z : W H) :
    action b z = s ^ lastDegree H • action f z := by
  have hm : (action b).toLinearMap = s ^ lastDegree H • (action f).toLinearMap := by
    apply power_ext
    intro x
    change action b _ = s ^ lastDegree H • action f _
    rw [hb,hf,he]
    apply Subtype.ext
    change lin H (s • g x) ^ lastDegree H = s ^ lastDegree H • lin H (g x) ^ lastDegree H
    rw [map_smul,smul_pow]
  exact DFunLike.congr_fun hm z

theorem Shape.projective_move (h : Shape H r) {a b : Space H} (he : classOf b = classOf a) :
    ∃ (f : Move H) (g : Change H), Acts f g ∧ (∃ i, entries g i = 1) ∧
      ∀ z, z ∈ plane b ↔ action f z ∈ plane a := by
  obtain ⟨m,hm⟩ := (h.orbit_iff b a).mp he
  obtain ⟨G,hG⟩ := linear_part (by have := h.degree; omega) m
  obtain ⟨g,s,hs,hi,hg⟩ := normalize_change h.letters_pos G
  obtain ⟨f,hf⟩ := realize g
  refine ⟨f,g,hf,hi,fun z ↦ ?_⟩
  rw [hm,action_scaled hG hf hg,(plane a).smul_mem_iff (pow_ne_zero _ hs)]

end TerminalGeometry.Terminal

end

end ProjectiveMoves

section ProductForms

/-!
# Products of linear forms and arbitrary linear changes
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic
namespace TerminalGeometry.Terminal

variable {H : HF}

theorem sample_action {f : Move H} {g : Change H} (hg : Acts f g)
    (w : W H) (y : Vec (embDim H)) :
    sample y (action f w) = sample (SymSq.transpose g y) w := by
  have e : (sample y).comp (action f).toLinearMap = sample (SymSq.transpose g y) := by
    apply power_ext
    intro x
    change sample y (action f _) = _
    rw [hg,sample_power,sample_power,SymSq.dual_symm,
      SymSq.dual_symm x,SymSq.dual_transpose]
  exact DFunLike.congr_fun e w

abbrev Factors (H : HF) := Fin (lastDegree H) → Vec (embDim H)

def product (H : HF) (x : Factors H) : W H :=
  homogeneousEquiv H ⟨∏ i, linearForm (x i),by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i ↦ linearForm (x i)) (fun _ ↦ 1) (fun i _ ↦ linearForm_homogeneous (x i))⟩

theorem sample_product (x : Factors H) (v : Vec (embDim H)) :
    sample v (product H x) = ∏ i, SymSq.dual _ (x i) v := by
  simp [product,sample_form,map_prod,eval_linear]

theorem action_product {f : Move H} {g : Change H} (hg : Acts f g) (x : Factors H) :
    action f (product H x) = product H (g ∘ x) := by
  apply sample_separates
  intro v
  rw [sample_action hg,sample_product,sample_product]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [SymSq.dual_symm,SymSq.dual_transpose,SymSq.dual_symm]
  rfl

theorem product_perm (x : Factors H) (σ : Equiv.Perm (Fin (lastDegree H))) :
    product H (x ∘ σ) = product H x := by
  apply sample_separates
  intro v
  rw [sample_product,sample_product]
  exact Equiv.prod_comp σ (fun i ↦ SymSq.dual _ (x i) v)

theorem product_smul (x : Factors H) (c : Vec (lastDegree H)) :
    product H (fun i ↦ c i • x i) = (∏ i, c i) • product H x := by
  apply sample_separates
  intro v
  simp only [map_smul,sample_product,LinearMap.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

end TerminalGeometry.Terminal

end

end ProductForms

section ProductFamilies

/-!
# Polynomial families of products of linear forms
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal

variable {H : HF} {Ω ι : Type} {x : Ω → ι → ℂ}

theorem sample_span (H : HF) :
    Submodule.span ℂ (Set.range (sample (H := H))) = ⊤ := by
  have := finiteDimensional_trunc H
  let S := Submodule.span ℂ (Set.range (sample (H := H)))
  have he : S.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    change w = 0
    apply sample_separates
    intro v
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator _).mp hw _
      (Submodule.subset_span (Set.mem_range_self v))
  change S = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),he,
    Submodule.dualAnnihilator_bot]

theorem polynomial_of_sample {w : Ω → W H}
    (hp : ∀ v, PolyOn x (fun t ↦ sample v (w t))) (L : Dual ℂ (W H)) :
    PolyOn x (fun t ↦ L (w t)) := by
  have hm : L ∈ Submodule.span ℂ (Set.range (sample (H := H))) := by
    rw [sample_span]
    trivial
  induction hm using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨v,rfl⟩ := hl
    exact hp v
  | zero => exact PolyOn.const _ _
  | add l m _ _ hl hm => exact hl.add hm
  | smul c l _ hl => exact (PolyOn.const _ c).mul hl

theorem polynomial_factors {y : Ω → Factors H} (hy : ∀ i j, PolyOn x (fun t ↦ y t i j))
    (L : Dual ℂ (W H)) : PolyOn x (fun t ↦ L (product H (y t))) := by
  apply polynomial_of_sample (w := fun t ↦ product H (y t))
  intro v
  have h (i) : PolyOn x (fun t ↦ SymSq.dual _ (y t i) v) := by
    exact (polynomial_linear (y := fun t ↦ y t i) (hy i) (SymSq.dual _ v)).congr
      fun t ↦ SymSq.dual_symm _ _
  choose p hp using h
  refine ⟨∏ i, p i, fun t ↦ ?_⟩
  simp only [sample_product,map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ hp i t

end TerminalGeometry.Terminal

end

end ProductFamilies

section TerminalExtend

/-!
# Extending endomorphisms of the last layer by the identity

Fix one linear retraction for a subspace. Its kernel supplies the
complement on which all extended maps act as the identity.
-/

noncomputable section
open Module
namespace TerminalGeometry.Terminal

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E] {S : Submodule k E}

def retract (S : Submodule k E) : E →ₗ[k] S :=
  (LinearMap.exists_extend (LinearMap.id (M := S) (R := k))).choose

@[simp] theorem retract_val (x : S) : retract S x.val = x :=
  DFunLike.congr_fun (LinearMap.exists_extend (LinearMap.id (M := S) (R := k))).choose_spec x

def prolong (f : S →ₗ[k] S) : E →ₗ[k] E :=
  LinearMap.id + S.subtype.comp ((f - LinearMap.id).comp (retract S))

theorem prolong_apply (f : S →ₗ[k] S) (x) :
    prolong f x = x + (f (retract S x) - retract S x).val := rfl

theorem prolong_val (f : S →ₗ[k] S) (x : S) :
    prolong f x.val = (f x).val := by
  rw [prolong_apply,retract_val,Submodule.coe_sub]
  abel

theorem prolong_mul (f g : S →ₗ[k] S) (x) :
    prolong f (prolong g x) = prolong (f.comp g) x := by
  rw [prolong_apply g,map_add,prolong_val,map_sub,prolong_apply,prolong_apply,
    LinearMap.comp_apply,Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_sub]
  abel

theorem prolong_zero (f : S →ₗ[k] S) (x) :
    prolong f x = 0 ↔ ∃ z : S, z.val = x ∧ f z = 0 := by
  constructor
  · intro hx
    have he : f (retract S x) = 0 := by
      have h := congrArg (retract S) hx
      rw [prolong_apply,map_add,retract_val,map_zero] at h
      rwa [add_comm,sub_add_cancel] at h
    rw [prolong_apply,he,zero_sub,Submodule.coe_neg,← sub_eq_add_neg,sub_eq_zero] at hx
    exact ⟨_,hx.symm,he⟩
  rintro ⟨z,rfl,hz⟩
  rw [prolong_val,hz]
  rfl

end TerminalGeometry.Terminal

end

end TerminalExtend

section ProjectiveCoordinates

/-!
# Polynomial dependence on the linear part

The action on the last layer is polynomial in the matrix entries by
evaluation on pure powers. On a fixed complement use the identity.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {Ω : Type} {f : Ω → Move H} {g : Ω → Change H}

theorem polynomial_change (g : Ω → Change H) (v : Vec (embDim H)) (i) :
    PolyOn (entries ∘ g) (fun t ↦ g t v i) := by
  refine (PolyOn.sum (f := fun t j ↦ v j * entries (g t) (j,i))
    (fun j ↦ (PolyOn.const _ _).mul (.coord (entries ∘ g) (j,i)))).congr fun t ↦ ?_
  conv_rhs => rw [← expand v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entries]

theorem polynomial_action (hf : ∀ t, Acts (f t) (g t))
    (L : Dual ℂ (W H)) (z : W H) :
    PolyOn (entries ∘ g) (fun t ↦ L (action (f t) z)) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (purePower H)) := by rw [power_span]; trivial
  let A (t : Ω) : Dual ℂ (W H) := L.comp (action (f t)).toLinearMap
  change PolyOn _ (fun t ↦ A t z)
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,rfl⟩ := hw
    change PolyOn _ (fun t ↦ L (action (f t) (purePower H v)))
    apply polynomial_of_sample (w := fun t ↦ action (f t) (purePower H v))
    intro u
    refine ((polynomial_linear (y := fun t ↦ g t v) (polynomial_change g v)
      (SymSq.dual _ u)).pow (lastDegree H)).congr fun t ↦ ?_
    rw [hf t,sample_power,SymSq.dual_symm]
  | zero => exact (PolyOn.const _ (0 : ℂ)).congr fun t ↦ by rw [map_zero]
  | add a b _ _ ha hb => exact (ha.add hb).congr fun t ↦ by rw [map_add]
  | smul c a _ ha =>
    exact ((PolyOn.const _ c).mul ha).congr fun t ↦ by rw [map_smul,smul_eq_mul]

theorem polynomial_extension (hf : ∀ t, Acts (f t) (g t))
    (L : Dual ℂ (Trunc H)) (z : Trunc H) :
    PolyOn (entries ∘ g) (fun t ↦ L (prolong (action (f t)).toLinearMap z)) := by
  let w := retract (W H) z
  have hp := polynomial_action hf (L.comp (W H).subtype) w
  refine ((PolyOn.const _ (L z)).add (hp.sub (.const _ (L w.val)))).congr fun t ↦ ?_
  rw [prolong_apply,map_add,Submodule.coe_sub,map_sub]
  rfl

end TerminalGeometry.Terminal

end

end ProjectiveCoordinates
