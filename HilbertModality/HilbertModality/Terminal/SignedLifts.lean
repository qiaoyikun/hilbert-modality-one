import HilbertModality.Terminal.Charts
import HilbertModality.Terminal.Consequences
import HilbertModality.Terminal.Deficit
import HilbertModality.Terminal.Duality
import HilbertModality.Terminal.SignedFields

section ProperSubfield

noncomputable section
open HilbertModality TerminalGeometry.Moduli TerminalGeometry.Parameters
namespace TerminalGeometry.Descent

variable {H : HF} {a : Classes H} {L : Subfield ℂ} {S : Set (Classes H)}

variable {R : Type} [CommRing R] [Algebra R ℂ] {σ : ℂ ≃+* ℂ}

theorem HasForm.fixed (h : HasForm R a) (hs : ∀ r : R, σ (algebraMap R ℂ r) = algebraMap R ℂ r) :
    twistOrder σ H a = a := by
  obtain ⟨t,B,hB⟩ := h.record
  have he := orbit_of_fixed_table σ (rep_models a) B
    (fun i j l ↦ algebraMap R ℂ (t.2 i j l)) hB (fun _ _ _ ↦ hs _)
  exact ((ofLaw_eq_iff (rep a)
    ⟨conjugate σ (rep a).val,conjugate_locus σ (rep a).property⟩).mpr he).symm.trans (ofLaw_rep a)

end TerminalGeometry.Descent

end

end ProperSubfield

section SignedLifting

/-!
# Lifting a quartic over its field of definition
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

open Descent

theorem square_criterion (k : Subfield ℂ) (s : ℂ) (hs : s ≠ 0) :
    (∃ X, project X = TerminalQuartic.diagram (.regular (some s)) ∧ HasForm k X) ↔
      ∃ t ∈ k, t^2 = TerminalQuartic.special / s := by
  constructor
  · rintro ⟨X,h,hk⟩
    obtain ⟨v,rfl⟩ := diagram.surjective X
    rw [project_diagram,TerminalQuartic.diagram.injective.eq_iff] at h
    rw [hasForm_iff] at hk
    rcases v with _|_|_|_|(_|t) <;> simp [forget,forgetParameter,Ne.symm hs] at h
    have he := (div_eq_iff (pow_ne_zero 2 h.1)).mp h.2
    exact ⟨t,hk,(eq_div_iff hs).mpr (by rw [mul_comm,he])⟩
  rintro ⟨t,ht,he⟩
  have hn := div_ne_zero TerminalQuartic.special_ne hs
  have hz : t ≠ 0 := fun h ↦ hn (by rw [← he,h]; norm_num)
  have h : TerminalQuartic.special/t^2 = s := by
    rw [he,div_div_cancel₀ TerminalQuartic.special_ne]
  exact ⟨diagram (regular (some t)),by simp [project_diagram,forget,forgetParameter,hz,h],
    (hasForm_iff _ _).mpr ht⟩

theorem real_obstruction :
    let U := TerminalQuartic.diagram (.regular (some (27/64)))
    HasForm ℤ U ∧ ∀ X, project X = U → ¬ HasForm ℝ X := by
  intro U
  let v := regular (some Complex.I)
  have he : project (diagram v) = U := by
    norm_num [v,project_diagram,forget,forgetParameter,TerminalQuartic.special,Complex.I_sq,U]
  constructor
  · rw [integral_iff_rational,rational_iff_primeField,← he,project_form]
    simp only [v,Vertex.value,Complex.I_sq]
    exact Subfield.neg_mem _ (one_mem _)
  intro X hX hr
  have hf := hr.fixed (σ := Complex.conjAe.toRingEquiv) (fun r ↦ Complex.conj_ofReal r)
  have hn : Complex.I ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  rcases project_fiber.mp (hX.trans he.symm) with rfl|rfl
  · rw [fixed_iff] at hf
    exact hn (by simpa [v,Vertex.value] using hf.symm)
  rw [involution_diagram,fixed_iff] at hf
  exact hn (by simpa [v,Vertex.reverse,Vertex.value] using hf)

end TerminalGeometry.BinaryPencil

end

end SignedLifting

section SignedDimensions

open HilbertModality
namespace TerminalGeometry.BinaryPencil

theorem shape : Terminal.Shape H 2 :=
  Terminal.shape (n := 2) (d := 3) (q := 2) (r := 2) (by decide) (by decide) (by decide) rfl

end TerminalGeometry.BinaryPencil

end SignedDimensions

section BinaryPolynomial

/-!
# Dehomogenization of a binary form
-/

noncomputable section
open HilbertModality TerminalGeometry.Terminal
namespace TerminalGeometry.BinaryForms

open Polynomial

abbrev two (L : HF) : HF := 1 :: 2 :: L
abbrev deg (L : HF) := lastDegree (two L)
abbrev Form (L : HF) := ↥(W (two L))

variable {L : HF}

def dehom (L : HF) : Form L →ₗ[ℂ] ℂ[X] :=
  (MvPolynomial.aeval (R := ℂ) ![Polynomial.X,(1 : ℂ[X])]).toLinearMap.comp
    ((Forms (two L)).subtype.comp (homogeneousEquiv (two L)).symm.toLinearMap)

def coefficient (L : HF) (i : ℕ) : Module.Dual ℂ (Form L) :=
  (lcoeff ℂ i).comp (dehom L)

theorem dot_two (x y : Vec 2) : SymSq.dual _ x y = x 0 * y 0 + x 1 * y 1 := by
  simpa [linearForm,Fin.sum_univ_two] using (eval_linear x y).symm

theorem dehom_product (x : Fin (deg L) → Vec 2) :
    dehom L (Terminal.product (two L) x) = ∏ i, (C (x i 0) * Polynomial.X + C (x i 1)) := by
  change MvPolynomial.aeval (R := ℂ) ![Polynomial.X,(1 : ℂ[X])]
    ((homogeneousEquiv (two L)).symm (Terminal.product (two L) x)).val = _
  unfold Terminal.product
  rw [LinearEquiv.symm_apply_apply]
  change MvPolynomial.aeval (R := ℂ) ![Polynomial.X,(1 : ℂ[X])] (∏ i, linearForm (x i)) = _
  simp [map_prod,linearForm,Fin.sum_univ_two,Algebra.smul_def]

theorem dehom_pure (x : Vec 2) :
    dehom L (purePower (two L) x) = (C (x 0) * Polynomial.X + C (x 1)) ^ deg L := by
  have e : purePower (two L) x = Terminal.product (two L) (fun _ ↦ x) := by
    apply sample_separates
    intro y
    simp [sample_product,sample_power]
  rw [e,dehom_product]
  simp

theorem linear_le (x : Vec 2) : (C (x 0) * Polynomial.X + C (x 1)).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (by simp)) (by simp)


theorem dehom_le (w : Form L) : (dehom L w).natDegree ≤ deg L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e : coefficient L i = 0 := by
    apply power_ext
    intro x
    change (dehom L (purePower _ x)).coeff i = 0
    rw [dehom_pure]
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_pow_le.trans ?_) hi
    simpa only [mul_one] using Nat.mul_le_mul_left (deg L) (linear_le x)
  exact DFunLike.congr_fun e w

theorem highest (w : Form L) :
    coefficient L (deg L) w = sample (H := two L) ![1,0] w := by
  have e : coefficient L (deg L) = sample (H := two L) ![1,0] := by
    apply power_ext
    intro x
    change (dehom L (purePower _ x)).coeff _ = _
    rw [dehom_pure,sample_power]
    have h := coeff_pow_of_natDegree_le (m := deg L) (linear_le x)
    rw [mul_one] at h
    rw [h]
    change _ = SymSq.dual 2 x ![1,0] ^ deg L
    simp [dot_two,coeff_C_mul_X]
  exact DFunLike.congr_fun e w

theorem sample_scale (w : Form L) (c : ℂ) (x : Vec 2) :
    sample (H := two L) (c • x) w = c ^ deg L * sample (H := two L) x w := by
  have e : sample (H := two L) (c • x) = c ^ deg L • sample (H := two L) x := by
    apply power_ext
    intro y
    simp only [sample_power,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_pow,deg]
  exact DFunLike.congr_fun e w

theorem affine_eval (w : Form L) (a : ℂ) :
    Polynomial.aeval a (dehom L w) = sample (H := two L) ![a,1] w := by
  have e : (Polynomial.aeval a).toLinearMap.comp (dehom L) = sample (H := two L) ![a,1] := by
    apply power_ext
    intro x
    change Polynomial.aeval a (dehom L (purePower _ x)) = _
    rw [dehom_pure,sample_power]
    change _ = SymSq.dual 2 x ![a,1] ^ deg L
    simp [dot_two]
  exact DFunLike.congr_fun e w

theorem dehom_injective (L : HF) : Function.Injective (dehom L) := by
  intro w z he
  apply sample_separates
  intro x
  change Vec 2 at x
  by_cases h : x 1 = 0
  · have hx : x = x 0 • ![1,0] := by
      ext i
      fin_cases i <;> simp [h]
    have eq : coefficient L (deg L) w = coefficient L (deg L) z :=
      congrArg (lcoeff ℂ (deg L)) he
    rw [hx,sample_scale,sample_scale,← highest,← highest,eq]
  have hx : x = x 1 • ![x 0 / x 1,1] := by
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ h]
  rw [hx,sample_scale,sample_scale,← affine_eval,← affine_eval,he]

end TerminalGeometry.BinaryForms

end

end BinaryPolynomial

section BinaryMonomials

/-!
# The ordinary coefficients of a binary form

Index q denotes the exponent of Y, including q = 0.
-/

noncomputable section
open HilbertModality TerminalGeometry.Terminal
namespace TerminalGeometry.BinaryForms

variable {L M : HF} {d q : ℕ}

open MvPolynomial HilbertModality.PlaneCubic

def xy (L : HF) (q : ℕ) (hq : q ≤ deg L) : Form L :=
  homogeneousEquiv (two L) ⟨X (0 : Fin 2) ^ (deg L-q) * X (1 : Fin 2) ^ q,by
    have e := (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (deg L-q)).mul
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) q)
    rw [Nat.sub_add_cancel hq] at e
    exact e⟩

theorem sample_xy (hq : q ≤ deg L) (x : Vec 2) :
    sample (H := two L) x (xy L q hq) = x 0 ^ (deg L-q) * x 1 ^ q := by
  rw [xy,sample_form]
  change aeval x (X 0 ^ (deg L-q) * X 1 ^ q) = _
  simp

theorem project_xy {A : Type} [CommRing A] [Algebra ℂ A] (π : Trunc (two L) →ₐ[ℂ] A)
    (hq : q ≤ deg L) :
    π (xy L q hq).val = π (truncVar (two L) (0 : Fin 2)) ^ (deg L-q) *
      π (truncVar (two L) (1 : Fin 2)) ^ q := by
  change π (proj (two L) (X (0 : Fin 2) ^ (deg L-q) * X (1 : Fin 2) ^ q)) = _
  simp only [map_mul,map_pow]
  rfl

theorem dehom_xy (hq : q ≤ deg L) :
    dehom L (xy L q hq) = Polynomial.X ^ (deg L-q) := by
  change aeval (R := ℂ) ![Polynomial.X,(1 : Polynomial ℂ)]
    ((homogeneousEquiv (two L)).symm (xy L q hq)).val = _
  rw [xy,LinearEquiv.symm_apply_apply]
  change aeval (R := ℂ) ![Polynomial.X,(1 : Polynomial ℂ)]
    (X 0 ^ (deg L-q) * X 1 ^ q) = _
  simp

end TerminalGeometry.BinaryForms

end

end BinaryMonomials

section BinaryPolar

/-!
# The binomial coefficient in the last-layer pairing
-/

noncomputable section
open HilbertModality TerminalGeometry.Terminal
namespace TerminalGeometry.BinaryForms

variable {L M : HF} {d q : ℕ}

open Polynomial

theorem coeff_linear_power (a b : ℂ) (hq : q ≤ d) :
    ((C a * Polynomial.X + C b)^d).coeff (d-q) =
      (d.choose q : ℂ) * (a^(d-q) * b^q) := by
  rw [add_pow,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,mul_pow,← C_eq_natCast,← C_pow,coeff_mul_C,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (d-q)]
  · rw [if_pos rfl,Nat.sub_sub_self hq,Nat.choose_symm hq]
    ring
  · intro i _ hi
    simp [hi.symm]
  intro hn
  simp only [Finset.mem_range] at hn
  omega

theorem polar_xy (h : Paired (two L) (two M)) (z : Form L) (hq : q ≤ deg M) :
    (Nat.choose (deg L) q : ℂ) * h.polar z (xy M q hq) =
      coefficient L (deg L-q) z := by
  have hd : deg L = deg M := h.degree
  have he : (Nat.choose (deg L) q : ℂ) • h.flip.polar (xy M q hq) =
      coefficient L (deg L-q) := by
    apply power_ext
    intro x
    rw [LinearMap.smul_apply,h.flip.polar_power,sample_xy]
    change _ * ((x (0 : Fin 2))^(deg M-q) * x (1 : Fin 2)^q) =
      (dehom L (purePower _ x)).coeff (deg L-q)
    rw [dehom_pure,← hd,coeff_linear_power _ _ (by omega)]
  rw [h.polar_symm]
  exact DFunLike.congr_fun he z

end TerminalGeometry.BinaryForms

end

end BinaryPolar

section BinaryMonic

noncomputable section
open HilbertModality TerminalGeometry.Terminal
namespace TerminalGeometry.BinaryForms

variable {L M : HF} {d q : ℕ}

theorem xy_coeff {j} (hj : j ≤ deg L) (hq : q ≤ deg L) :
    coefficient L (deg L-q) (xy L j hj) = if q = j then 1 else 0 := by
  change (dehom L (xy L j hj)).coeff _ = _
  rw [dehom_xy,Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

end TerminalGeometry.BinaryForms

end

end BinaryMonic

section PencilPolar

/-!
# The relation plane in the binary cubic basis

The pairing of raw monomials is diagonal, with entries
1, 1/3, 1/3, 1. We retain the factors of three in the
equations of the perpendicular.
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Presentation Terminal Module
open HilbertModality.Binary (Gen)
open BinaryForms (xy)

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

variable {D : Space H}

theorem pair : Paired H H := ⟨rfl,rfl,shape,shape⟩

abbrev L : HF := [3,2]
abbrev term (j : ℕ) (hj : j ≤ 3) : W H := xy L j hj
abbrev x3 := term 0 (by decide)
abbrev x2y := term 1 (by decide)
abbrev xy2 := term 2 (by decide)
abbrev y3 := term 3 (by decide)

theorem polar_entry {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    pair.polar (term i hi) (term j hj) = (if j = i then 1 else 0)/((3 : ℕ).choose j : ℂ) := by
  apply (eq_div_iff (by exact_mod_cast Nat.choose_pos hj |>.ne')).mpr
  rw [mul_comm]
  exact (BinaryForms.polar_xy (L := L) (M := L) pair (term i hi) hj).trans
    (BinaryForms.xy_coeff hi hj)

def relation₁ (p : Point) : W H :=
  xy2 - (p.sign-p.form.c) • x3 - (2*p.form.b) • x2y

def relation₂ (p : Point) : W H :=
  y3 - (-2*p.form.d) • x3 - (3*(p.form.c+p.sign)) • x2y

def relations (p : Point) : Fin 2 → W H := ![relation₁ p,relation₂ p]

theorem independent (p : Point) : LinearIndependent ℂ (relations p) := by
  rw [linearIndependent_fin2]
  change relation₂ p ≠ 0 ∧ ∀ t : ℂ, t • relation₂ p ≠ relation₁ p
  constructor
  · intro he
    have h := congrArg (pair.polar y3) he
    simp only [relation₂,LinearMap.map_sub,LinearMap.map_smul,smul_eq_mul,x3,x2y,y3] at h
    norm_num [polar_entry,Nat.choose] at h
  intro t he
  have h := congrArg (pair.polar xy2) he
  simp only [relation₁,relation₂,LinearMap.map_sub,LinearMap.map_smul,smul_eq_mul,x3,x2y,y3,xy2] at h
  norm_num [polar_entry,Nat.choose] at h

theorem plane_eq (h₁ : relation₁ p ∈ plane D) (h₂ : relation₂ p ∈ plane D) :
    plane D = Submodule.span ℂ (Set.range (relations p)) := by
  have := finiteDimensional_trunc H
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h₁
    · exact h₂
  rw [finrank_span_eq_card (independent p),shape.plane_dim,Fintype.card_fin]

end TerminalGeometry.BinaryPencil

end

end PencilPolar

section PencilPerpendicular

/-!
# Equations of the perpendicular pencil
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Presentation Terminal Module
open HilbertModality.Binary (Gen)
open BinaryForms (xy)

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

variable {D : Space H}

def perpendicular₁ (p : Point) : W H :=
  x3 + (3*(p.sign-p.form.c)) • xy2 + (-2*p.form.d) • y3

def perpendicular₂ (p : Point) : W H :=
  x2y + (2*p.form.b) • xy2 + (p.form.c+p.sign) • y3

theorem perp_mem (z : W H) (hp : plane D = Submodule.span ℂ (Set.range (relations p)))
    (h₁ : pair.polar z (relation₁ p) = 0) (h₂ : pair.polar z (relation₂ p) = 0) :
    z ∈ plane (pair.opposite D) := by
  rw [pair.plane_opposite,hp]
  change pair.polar z ∈ Submodule.dualAnnihilator _
  rw [Submodule.mem_dualAnnihilator]
  suffices he : Submodule.span ℂ (Set.range (relations p)) ≤ LinearMap.ker (pair.polar z) from
    fun _ hx ↦ he hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h₁
  · exact h₂

theorem perp_equations (hp : plane D = Submodule.span ℂ (Set.range (relations p))) :
    perpendicular₁ p ∈ plane (pair.opposite D) ∧ perpendicular₂ p ∈ plane (pair.opposite D) := by
  constructor <;> apply perp_mem _ hp
  all_goals
    simp only [perpendicular₁,perpendicular₂,relation₁,relation₂,x3,x2y,xy2,y3,
      LinearMap.map_sub,LinearMap.map_smul,LinearEquiv.map_add,LinearEquiv.map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,polar_entry]
    norm_num [Nat.choose] <;> ring

end TerminalGeometry.BinaryPencil

end

end PencilPerpendicular

section PencilPlane

/-!
# Reading a point of the presentation space in the monomial chart
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Presentation Terminal Module
open HilbertModality.Binary (Gen)
open BinaryForms (xy)

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

variable {D : Space H}

variable {A : LocalModel} (π : HilbertModality.Trunc H →ₐ[ℂ] A.carrier)

theorem project_x3 : π (x3 : HilbertModality.Trunc H) = π (truncVar H (0 : Fin 2))^3 := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 0) (by decide))

theorem project_x2y :
    π (x2y : HilbertModality.Trunc H) = π (truncVar H (0 : Fin 2))^2 * π (truncVar H (1 : Fin 2)) := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 1) (by decide))

theorem project_xy2 :
    π (xy2 : HilbertModality.Trunc H) = π (truncVar H (0 : Fin 2)) * π (truncVar H (1 : Fin 2))^2 := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 2) (by decide))

theorem project_y3 : π (y3 : HilbertModality.Trunc H) = π (truncVar H (1 : Fin 2))^3 := by
  simpa [show BinaryForms.deg L = 3 from rfl] using
    (BinaryForms.project_xy (L := L) π (q := 3) (by decide))

theorem Presented.presentation {x y : X.out.val.carrier}
    (h : Presented X.out.val x y p) :
    ∃ D : Space H, classOf D = X ∧ plane D = Submodule.span ℂ (Set.range (relations p)) := by
  obtain ⟨D,π,hk,he,hx,hy⟩ := binary_projection (L := L) (a := X) h.gen
  refine ⟨D,he,plane_eq ?_ ?_⟩
  · rw [plane_mem,hk,RingHom.mem_ker]
    simp only [relation₁,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
      project_x3,project_x2y,project_xy2,hx,hy,h.xy2]
    abel
  rw [plane_mem,hk,RingHom.mem_ker]
  simp only [relation₂,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
    project_x3,project_x2y,project_y3,hx,hy,h.y3]
  abel

end TerminalGeometry.BinaryPencil

end

end PencilPlane

section PencilDuality

/-!
# Complementary duality is sign reversal
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Presentation Terminal Module
open HilbertModality.Binary (Gen)
open BinaryForms (xy)

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

variable {D : Space H}

theorem perpendicular_presentation (hp : plane D = Submodule.span ℂ (Set.range (relations p)))
    (ha : classOf (pair.opposite D) = X) :
    ∃ x y, Presented X.out.val x y p.reverse := by
  obtain ⟨π,_,hm,hk⟩ := projection_of_point ha
  let x := π (truncVar H (0 : Fin 2))
  let y := π (truncVar H (1 : Fin 2))
  have hg : Gen X.out.val x y := binary_generators (L := L) (a := X) hm
  have hg' : Gen X.out.val y (-x) := by
    simpa using hg.swap.scale (show IsUnit (-1 : X.out.val.carrier) from isUnit_one.neg)
  obtain ⟨h₁,h₂⟩ := perp_equations hp
  have hu := (hk _).mpr ((plane_mem _ _).mp h₁)
  have hv := (hk _).mpr ((plane_mem _ _).mp h₂)
  simp only [perpendicular₁,perpendicular₂,Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul,project_x3,project_x2y,project_xy2,project_y3] at hu hv
  change x^3 + (3*(p.sign-p.form.c)) • (x*y^2) + (-2*p.form.d) • y^3 = 0 at hu
  change x^2*y + (2*p.form.b) • (x*y^2) + (p.form.c+p.sign) • y^3 = 0 at hv
  refine ⟨y,-x,hg',?_,?_⟩
  · simp only [Point.reverse,Algebra.smul_def,map_sub,map_neg,map_add] at hv ⊢
    linear_combination hv
  simp only [Point.reverse,Algebra.smul_def,map_sub,map_neg,map_add,map_mul] at hu ⊢
  linear_combination -hu

theorem dual_chart (h : Has X.out.val p) (ha : p.form.a = 1) :
    Has (pair.dual X).out.val p.reverse := by
  obtain ⟨x,y,hxy⟩ := h.presented ha
  obtain ⟨D,he,hp⟩ := Presented.presentation (X := X) hxy
  have hd : classOf (pair.opposite D) = pair.dual X := by rw [← pair.dual_class,he]
  obtain ⟨u,v,huv⟩ := perpendicular_presentation hp hd
  have hv : p.reverse.valid := by
    simpa [Point.valid,Point.reverse] using h.valid X.out.property
  exact inverse (pair.dual X).out.property hv ha (huv.models (pair.dual X).out.property)

theorem dual_eq (X : Classes H) : pair.dual X = involution X := by
  obtain ⟨p,hp,hv⟩ := exists_point X.out.property
  obtain ⟨t,ht⟩ := TerminalQuartic.nonzero_chart hv.1
  have hm := (Moves.shear p t).trans (.unit ht)
  have h := hp.moves hm
  have hd := dual_chart h rfl
  exact (exists_unique (hd.valid (pair.dual X).out.property)).unique hd (involution_has h)

theorem dual_diagram (v : Vertex) : pair.dual (diagram v) = diagram v.reverse := by
  rw [dual_eq,involution_diagram]

end TerminalGeometry.BinaryPencil

end

end PencilDuality
