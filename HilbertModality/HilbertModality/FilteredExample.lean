import HilbertModality.CubicSyzygy
import HilbertModality.JetBinary

/-!
# Same initial ideal, different filtered algebras

For the quotients in Section 6.1, comparing arbitrary relations controls cancellation
in the initial ideal. We compute the ranks using the powers of the actual maximal
ideal. The cube-zero elements distinguish the zero and nonzero parameters.
-/
noncomputable section
namespace HilbertModality.Examples

/-- The two ideals of Section 6.1 are the cases c = 0 and c = 1. -/
def testIdeal (c : ℂ) : Ideal (Poly 2) :=
  let x : Poly 2 := MvPolynomial.X 0
  let y : Poly 2 := MvPolynomial.X 1
  variableIdeal 2 ^ 5 ⊔ Ideal.span {x * y^2, y^3 - MvPolynomial.C c * x^4, x^3 * y}

/-- Initial ideal for the filtration by total degree. Take the lowest nonzero
homogeneous part of every element of I, not only of the displayed generators. -/
def initialIdeal {n : ℕ} (I : Ideal (Poly n)) : Ideal (Poly n) :=
  Ideal.span {q | q ≠ 0 ∧ ∃ p ∈ I, ∃ i : ℕ,
    (∀ j < i, MvPolynomial.homogeneousComponent j p = 0) ∧
    q = MvPolynomial.homogeneousComponent i p}

def quotientHasHilbert {n : ℕ} (I : Ideal (Poly n)) (H : HF) : Prop :=
  ∃ A : LocalModel, Nonempty ((Poly n ⧸ I) ≃ₐ[ℂ] A.carrier) ∧ HasHilbert A H

/-- Equal leading ideals in these coordinates, yet distinct filtered isomorphism
classes. This explicitly tests the equivalence relation used in the project. -/
def FilteredExample : Prop :=
  quotientHasHilbert (testIdeal 0) [1,2,3,2,1] ∧
  quotientHasHilbert (testIdeal 1) [1,2,3,2,1] ∧
  initialIdeal (testIdeal 0) = initialIdeal (testIdeal 1) ∧
  ¬ Nonempty ((Poly 2 ⧸ testIdeal 0) ≃ₐ[ℂ] (Poly 2 ⧸ testIdeal 1))

namespace Filtered

open MvPolynomial Module
open Hypersurface (Xb Yb B)
open Ternary.Syzygy (Forms kernel rank_ker)

variable {c : ℂ} {p : Poly 2} {i : ℕ}
variable {A : LocalModel} {f : Poly 2 →ₐ[ℂ] A.carrier}

/-! ## Comparing the ideals before passing to quotients -/

theorem cutoff (c : ℂ) : B 5 ≤ testIdeal c := le_sup_left

theorem xy_sq (c : ℂ) : Xb * Yb^2 ∈ testIdeal c := by
  apply Submodule.mem_sup_right
  exact Ideal.subset_span (by simp [Xb, Yb, Hypersurface.var])

theorem cube (c : ℂ) : Yb^3 - C c * Xb^4 ∈ testIdeal c := by
  apply Submodule.mem_sup_right
  exact Ideal.subset_span (by simp [Xb, Yb, Hypersurface.var])

theorem xcube_y (c : ℂ) : Xb^3 * Yb ∈ testIdeal c := by
  apply Submodule.mem_sup_right
  exact Ideal.subset_span (by simp [Xb, Yb, Hypersurface.var])

theorem split (hp : p ∈ testIdeal c) :
    ∃ r ∈ B 5, ∃ u v w : Poly 2,
      p = r + (u * (Xb * Yb^2) + (v * (Yb^3 - C c * Xb^4) + w * (Xb^3 * Yb))) := by
  change p ∈ B 5 ⊔ Ideal.span {Xb * Yb^2, Yb^3 - C c * Xb^4, Xb^3 * Yb} at hp
  obtain ⟨r, hr, z, hz, hpz⟩ := Submodule.mem_sup.mp hp
  obtain ⟨u, t, ht, hzt⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨v, w, hvw⟩ := Ideal.mem_span_pair.mp ht
  exact ⟨r, hr, u, v, w, by rw [← hpz, hzt, ← hvw]⟩

theorem xmem (i : ℕ) : Xb^i ∈ B i := Ideal.pow_mem_pow (Hypersurface.mem 0) _
theorem ymem (i : ℕ) : Yb^i ∈ B i := Ideal.pow_mem_pow (Hypersurface.mem 1) _

theorem xhom : Xb.IsHomogeneous 1 := isHomogeneous_X ℂ _
theorem yhom : Yb.IsHomogeneous 1 := isHomogeneous_X ℂ _

theorem homogeneous_part {m : ℕ} (h : p.IsHomogeneous m) :
    homogeneousComponent m p = p :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h)).trans (if_pos rfl)

theorem in_three (c : ℂ) : testIdeal c ≤ B 3 := by
  refine sup_le (Ideal.pow_le_pow_right (by decide : 3 ≤ 5)) (Ideal.span_le.mpr ?_)
  rintro _ (rfl | rfl | rfl)
  · exact Hypersurface.times Hypersurface.bx (ymem 2)
  · exact (B 3).sub_mem (ymem 3) (Ideal.mul_mem_left _ _
      (Hypersurface.lower (xmem 4) (by decide)))
  exact Hypersurface.lower (Hypersurface.times (xmem 3) Hypersurface.by') (by decide)

/-- The constant coefficient of the multiplier of the second cubic controls the
entire change in degree four. The other terms of that multiplier give degree at least five. -/
theorem compare (hp : p ∈ testIdeal c) (d : ℂ) :
    ∃ a b : ℂ, homogeneousComponent 3 p = C a * (Xb * Yb^2) + C b * Yb^3 ∧
      p + C (b * (c - d)) * Xb^4 ∈ testIdeal d := by
  obtain ⟨r, hr, u, v, w, he⟩ := split hp
  obtain ⟨a, ha⟩ := Hypersurface.coeff0 u
  obtain ⟨b, hb⟩ := Hypersurface.coeff0 v
  refine ⟨a, b, ?_, ?_⟩
  · have h : p - (C a * (Xb * Yb^2) + C b * Yb^3) ∈ B 4 := by
      rw [he, show r + (u * (Xb * Yb^2) + (v * (Yb^3 - C c * Xb^4) + w * (Xb^3 * Yb))) -
          (C a * (Xb * Yb^2) + C b * Yb^3) =
        r + (u - C a) * (Xb * Yb^2) + (v - C b) * Yb^3 - (v * C c) * Xb^4 + w * (Xb^3 * Yb) by ring]
      apply (B 4).add_mem
      · apply (B 4).sub_mem
        · exact (B 4).add_mem ((B 4).add_mem (Hypersurface.lower hr (by decide))
            (Hypersurface.times ha (Hypersurface.times Hypersurface.bx (ymem 2))))
            (Hypersurface.times hb (ymem 3))
        exact Ideal.mul_mem_left _ _ (xmem 4)
      exact Ideal.mul_mem_left _ _ (Hypersurface.times (xmem 3) Hypersurface.by')
    have hz := component_zero_of_mem_variable_power h (by decide : 3 < 4)
    rw [map_sub, map_add, homogeneousComponent_C_mul, homogeneousComponent_C_mul,
      homogeneous_part (show (Xb * Yb^2).IsHomogeneous 3 from xhom.mul (yhom.pow 2)),
      homogeneous_part (show (Yb^3).IsHomogeneous 3 from yhom.pow 3)] at hz
    exact sub_eq_zero.mp hz
  have hx := Hypersurface.times hb (xmem 4)
  rw [he, map_mul, map_sub]
  convert (testIdeal d).sub_mem
    ((testIdeal d).add_mem (cutoff d hr) ((testIdeal d).add_mem
      (Ideal.mul_mem_left _ u (xy_sq d)) ((testIdeal d).add_mem
        (Ideal.mul_mem_left _ v (cube d)) (Ideal.mul_mem_left _ w (xcube_y d)))))
    (Ideal.mul_mem_left _ (C c - C d) (cutoff d hx)) using 1
  ring

theorem cubic_coefficients_zero {a b : ℂ}
    (h : C a * (Xb * Yb^2) + C b * Yb^3 = 0) : a = 0 ∧ b = 0 := by
  have hb := congrArg (eval ![(0:ℂ), 1]) h
  simp [Xb, Yb, Hypersurface.var] at hb
  have ha := congrArg (eval ![(1:ℂ), 1]) h
  simp [Xb, Yb, Hypersurface.var, hb] at ha
  exact ⟨ha, hb⟩

/-- Once the cubic terms cancel, the relation belongs to every member of the family. -/
theorem common_of_cubic_zero (hp : p ∈ testIdeal c) (hz : homogeneousComponent 3 p = 0)
    (d : ℂ) : p ∈ testIdeal d := by
  obtain ⟨a, b, he, hd⟩ := compare hp d
  have hb := (cubic_coefficients_zero (he.symm.trans hz)).2
  simpa [hb] using hd

theorem initial_le (c d : ℂ) : initialIdeal (testIdeal c) ≤ initialIdeal (testIdeal d) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨hne, p, hp, i, hlo, rfl⟩
  apply Ideal.subset_span
  refine ⟨hne, ?_⟩
  by_cases hi : 3 < i
  · exact ⟨p, common_of_cubic_zero hp (hlo 3 hi) d, i, hlo, rfl⟩
  obtain ⟨a, b, _, hd⟩ := compare hp d
  have he (j : ℕ) (hj : j ≤ i) :
      homogeneousComponent j (p + C (b * (c - d)) * Xb^4) = homogeneousComponent j p := by
    rw [map_add, homogeneousComponent_C_mul,
      component_zero_of_mem_variable_power (xmem 4) (by omega : j < 4), mul_zero, add_zero]
  exact ⟨_, hd, i, fun j hj ↦ (he j hj.le).trans (hlo j hj), (he i le_rfl).symm⟩

/-- Equality holds for the ideal of all lowest nonzero homogeneous parts. -/
theorem same_initial (c d : ℂ) :
    initialIdeal (testIdeal c) = initialIdeal (testIdeal d) :=
  le_antisymm (initial_le c d) (initial_le d c)

/-- Setting y equal to zero detects the surviving quartic after the cubic
coefficients have vanished. -/
theorem quartic_survives (c : ℂ) : Xb^4 ∉ testIdeal c := by
  intro h
  have h₀ := common_of_cubic_zero h (component_zero_of_mem_variable_power (xmem 4) (by decide)) 0
  obtain ⟨r, hr, u, v, w, he⟩ := split h₀
  let f := Hypersurface.sub Xb 0
  have hm : Hypersurface.Pointed f := by
    intro i
    fin_cases i
    · change f Xb ∈ variableIdeal 2
      rw [Hypersurface.sub_X]
      exact Hypersurface.mem _
    change f Yb ∈ variableIdeal 2
    rw [Hypersurface.sub_Y]
    exact Ideal.zero_mem _
  have hx := congrArg f he
  simp only [f, map_zero, map_add, map_mul, map_sub, map_pow, Hypersurface.sub_X,
    Hypersurface.sub_Y, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    mul_zero, zero_mul, sub_zero, add_zero] at hx
  have ht : Xb^4 ∈ B 5 := hx.symm ▸ hm.map hr
  have hz := component_zero_of_mem_variable_power ht (by decide : 4 < 5)
  rw [homogeneous_part (show (Xb^4).IsHomogeneous 4 from xhom.pow 4)] at hz
  exact pow_ne_zero 4 (X_ne_zero _) hz

/-! ## Local presentations and their maximal ideals -/

/-- The presentation records the kernel and identifies the augmentation ideal. -/
structure Chart (c : ℂ) (A : LocalModel) (f : Poly 2 →ₐ[ℂ] A.carrier) : Prop where
  onto : Function.Surjective f
  ker : ∀ p, f p = 0 ↔ p ∈ testIdeal c
  maximal_eq : Ideal.map f (variableIdeal 2) = maximal A

open IsLocalRing in
theorem local_data {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R]
    (g : Poly 2 →ₐ[ℂ] R) (hs : Function.Surjective g)
    (hk : ∀ p, g p = 0 ↔ p ∈ testIdeal c) :
    ∃ A : LocalModel, Nonempty (R ≃ₐ[ℂ] A.carrier) ∧
      ∃ f : Poly 2 →ₐ[ℂ] A.carrier, Chart c A f := by
  let m := Ideal.map g (variableIdeal 2)
  have nil : m ^ 5 = ⊥ := by
    unfold m
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun p h ↦ (hk p).mpr (cutoff c h)
  have scalar := Augmentation.map g hs sub_scalar_mem_variableIdeal
  have hf : Algebra.FiniteType ℂ R := .of_surjective inferInstance g hs
  have hd : FiniteDimensional ℂ R := Augmentation.finite (e := 4) nil scalar
  obtain ⟨loc, hm, hr⟩ := Augmentation.local_of_pow nil scalar
  let A : LocalModel := { carrier := R, artinian := IsArtinianRing.of_finite ℂ R, residue := hr }
  exact ⟨A, ⟨AlgEquiv.refl⟩, g, hs, hk, hm.symm⟩

theorem model (c : ℂ) :
    ∃ A : LocalModel, Nonempty ((Poly 2 ⧸ testIdeal c) ≃ₐ[ℂ] A.carrier) ∧
      ∃ f : Poly 2 →ₐ[ℂ] A.carrier, Chart c A f := by
  have hn : Nontrivial (Poly 2 ⧸ testIdeal c) :=
    Ideal.Quotient.nontrivial (fun h ↦ quartic_survives c (by rw [h]; exact Submodule.mem_top))
  exact local_data (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
    (fun _ ↦ Ideal.Quotient.eq_zero_iff_mem)

namespace Chart

variable (h : Chart c A f)
include h

theorem mapped (i : ℕ) : maximal A ^ i = Ideal.map f (B i) := by
  rw [← h.maximal_eq]
  exact (Ideal.map_pow _ _ _).symm

theorem preimage (i : ℕ) (p : Poly 2) :
    f p ∈ maximal A ^ i ↔ p ∈ B i ⊔ testIdeal c := by
  have hk : Ideal.comap f ⊥ = testIdeal c := by
    ext q
    rw [Ideal.mem_comap, Ideal.mem_bot, h.ker]
  rw [h.mapped, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ h.onto, hk]

theorem low (hi : i ≤ 3) (p : Poly 2) : f p ∈ maximal A ^ i ↔ p ∈ B i := by
  rw [h.preimage, sup_eq_left.mpr ((in_three c).trans (Ideal.pow_le_pow_right hi))]

theorem nil : maximal A ^ 5 = ⊥ := by
  rw [h.mapped, Ideal.map_eq_bot_iff_le_ker]
  exact fun p hp ↦ (h.ker p).mpr (cutoff c hp)

theorem top_ne : f (Xb^4) ≠ 0 := mt (h.ker _).mp (quartic_survives c)

theorem y_linear : f Yb ∉ maximal A ^ 2 := by
  intro hy
  have hp := (h.low (by decide : 2 ≤ 3) Yb).mp hy
  have hz := component_zero_of_mem_variable_power hp (by decide : 1 < 2)
  rw [homogeneous_part yhom] at hz
  exact X_ne_zero _ hz

end Chart

/-! ## Ranks of the successive quotients -/

/-- The graded kernel in degree `i` consists of forms that map into the next
maximal-ideal power. This is the kernel used by `rank_ker`. -/
theorem Chart.relation (h : Chart c A f) (p : Forms 2 i) :
    p ∈ kernel (HilbertModality.initialIdeal f h.maximal_eq) i ↔
      f p.val ∈ maximal A ^ (i+1) := by
  rw [Ternary.Syzygy.mem]
  exact mem_initialIdeal_iff h.maximal_eq p.property

theorem Chart.low_rank (h : Chart c A f) (hi : i < 3) :
    layerRank A i = Nat.multichoose 2 i := by
  have he : kernel (HilbertModality.initialIdeal f h.maximal_eq) i = ⊥ := by
    apply bot_unique
    intro p hp
    have ht := (h.low hi p.val).mp ((h.relation p).mp hp)
    have hz := component_zero_of_mem_variable_power ht (Nat.lt_succ_self i)
    rw [homogeneousComponent_of_mem p.property, if_pos rfl] at hz
    rw [Submodule.mem_bot]
    exact Subtype.ext hz
  have hr := rank_ker h.onto h.maximal_eq i
  rwa [he, finrank_bot, add_zero] at hr

def firstCubic : Forms 2 3 :=
  ⟨Xb * Yb^2, (mem_homogeneousSubmodule _ _).mpr (xhom.mul (yhom.pow 2))⟩

def secondCubic : Forms 2 3 :=
  ⟨Yb^3, (mem_homogeneousSubmodule _ _).mpr (yhom.pow 3)⟩

theorem cubic_dim : finrank ℂ (Submodule.span ℂ {firstCubic, secondCubic}) = 2 := by
  have h : LinearIndependent ℂ ![firstCubic, secondCubic] := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro he
      have hz : Yb^3 = 0 := congrArg Subtype.val he
      exact pow_ne_zero 3 (X_ne_zero _) hz
    intro a he
    change a • secondCubic = firstCubic at he
    have hh : a • Yb^3 = Xb * Yb^2 := congrArg Subtype.val he
    have hz : C 1 * (Xb * Yb^2) + C (-a) * Yb^3 = 0 := by
      rw [map_one, map_neg, neg_mul, C_mul', hh, one_mul, add_neg_cancel]
    exact one_ne_zero (cubic_coefficients_zero hz).1
  have hr : Set.range ![firstCubic, secondCubic] = {firstCubic, secondCubic} :=
    Matrix.range_cons_cons_empty _ _ ![]
  rw [← hr, finrank_span_eq_card h, Fintype.card_fin]

/-- Only the two displayed cubic forms are needed to span the cubic kernel. -/
theorem Chart.cubic_kernel (h : Chart c A f) :
    kernel (HilbertModality.initialIdeal f h.maximal_eq) 3 =
      Submodule.span ℂ {firstCubic, secondCubic} := by
  apply le_antisymm
  · intro p hp
    rw [h.relation, h.preimage] at hp
    obtain ⟨r, hr, s, hs, he⟩ := Submodule.mem_sup.mp hp
    obtain ⟨a, b, hc, _⟩ := compare hs 0
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, b, Subtype.ext ?_⟩
    change a • (Xb * Yb^2) + b • Yb^3 = p.val
    have hh := congrArg (homogeneousComponent 3) he
    rw [map_add, component_zero_of_mem_variable_power hr (by decide),
      zero_add, hc, homogeneousComponent_of_mem p.property, if_pos rfl] at hh
    rwa [smul_eq_C_mul, smul_eq_C_mul]
  apply Submodule.span_le.mpr
  intro p hp
  change p ∈ kernel (HilbertModality.initialIdeal f h.maximal_eq) 3
  rw [h.relation, h.preimage]
  rcases hp with rfl | rfl
  · exact Submodule.mem_sup_right (xy_sq c)
  exact Submodule.mem_sup.mpr ⟨C c * Xb^4, Ideal.mul_mem_left _ _ (xmem 4), _,
    cube c, add_sub_cancel _ _⟩

theorem Chart.third_rank (h : Chart c A f) : layerRank A 3 = 2 := by
  have he := rank_ker h.onto h.maximal_eq 3
  rw [h.cubic_kernel, cubic_dim, Nat.multichoose_two] at he
  omega

namespace Chart

variable (h : Chart c A f)
include h

theorem xy2 : f Xb * (f Yb)^2 = 0 := by
  rw [← map_pow, ← map_mul]
  exact (h.ker _).mpr (xy_sq _)

theorem y3 : (f Yb)^3 = algebraMap ℂ A.carrier c * (f Xb)^4 := by
  have he := (h.ker _).mpr (cube c)
  rw [map_sub, map_pow, map_mul, map_pow, sub_eq_zero] at he
  exact he.trans (congrArg (· * f Xb ^ 4) (f.commutes c))

theorem x3y : (f Xb)^3 * f Yb = 0 := by
  rw [← map_pow, ← map_mul]
  exact (h.ker _).mpr (xcube_y _)

theorem y4 : (f Yb)^4 = 0 := by
  rw [pow_succ, h.y3]
  linear_combination algebraMap ℂ A.carrier c * f Xb * h.x3y

theorem on_four (a b d e g : ℂ) :
    f (Hypersurface.four a b d e g) = a • f (Xb^4) := by
  rw [← map_smul, smul_eq_C_mul]
  simp only [Hypersurface.four, map_add, map_mul, map_pow]
  linear_combination f (C b) * h.x3y +
    (f (C d) * f Xb + f (C e) * f Yb) * h.xy2 + f (C g) * h.y4

theorem last_power : powerSpace A 4 = Submodule.span ℂ {f (Xb^4)} := by
  apply le_antisymm
  · intro z hz
    change z ∈ maximal A ^ 4 at hz
    rw [h.mapped] at hz
    obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective f h.onto).mp hz
    obtain ⟨a, b, d, e, g, he⟩ := Hypersurface.degree4 hp
    have hh := (h.ker _).mpr (cutoff c he)
    rw [map_sub, h.on_four, sub_eq_zero] at hh
    exact Submodule.mem_span_singleton.mpr ⟨a, hh.symm⟩
  apply Submodule.span_le.mpr
  rintro _ rfl
  change f (Xb^4) ∈ maximal A ^ 4
  rw [h.mapped]
  exact Ideal.mem_map_of_mem f (xmem 4)

end Chart

/-- The four successive positive-degree layers have dimensions 2, 3, 2, 1. -/
theorem Chart.hilbert (h : Chart c A f) : HasHilbert A [1,2,3,2,1] := by
  have hd : finrank ℂ (powerSpace A 4) = 1 := by
    rw [h.last_power, finrank_span_singleton h.top_ne]
  have hz (k : ℕ) (hk : 5 ≤ k) : powerSpace A k = ⊥ := by
    apply (powerSpace_bot_iff A _).mpr
    exact pow_eq_zero_of_le hk h.nil
  refine ⟨rfl, ?_, h.nil, ?_⟩
  · change maximal A ^ 4 ≠ ⊥
    intro he
    rw [(powerSpace_bot_iff A 4).mpr he, finrank_bot] at hd
    contradiction
  intro i
  by_cases hl : i < 3
  · rw [h.low_rank hl, Nat.multichoose_two]
    interval_cases i <;> rfl
  rcases (show i = 3 ∨ i = 4 ∨ 5 ≤ i by omega) with rfl | rfl | hi
  · exact h.third_rank
  · have he := layerRank_add A 4
    rw [hz _ le_rfl, finrank_bot, add_zero, hd] at he
    exact he
  have he := layerRank_add A i
  rw [hz i hi, hz (i+1) (by omega), finrank_bot, add_zero] at he
  rw [he, HilbertModality.coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

theorem quotient (c : ℂ) : quotientHasHilbert (testIdeal c) [1,2,3,2,1] := by
  obtain ⟨A, e, f, h⟩ := model c
  exact ⟨A, e, h.hilbert⟩

/-! ## The cube-zero invariant -/

namespace Chart

variable (h : Chart c A f) {z : A.carrier}
include h

theorem x_mem : f Xb ∈ maximal A := by
  rw [← h.maximal_eq]
  exact Ideal.mem_map_of_mem f (Hypersurface.mem _)

theorem y_mem : f Yb ∈ maximal A := by
  rw [← h.maximal_eq]
  exact Ideal.mem_map_of_mem f (Hypersurface.mem _)

theorem linear (hz : z ∈ maximal A) :
    ∃ a b : ℂ, z - (a • f Xb + b • f Yb) ∈ maximal A ^ 2 := by
  obtain ⟨p, rfl⟩ := h.onto z
  have hp : p ∈ B 1 := (h.low (by decide : 1 ≤ 3) p).mp (by rwa [pow_one])
  obtain ⟨r, _, b, hb⟩ := Hypersurface.next hp
  obtain ⟨a, ha⟩ := Hypersurface.coeff0 r
  have he := Hypersurface.linked hb ha
  rw [pow_one, mul_comm Xb, ← smul_eq_C_mul, ← smul_eq_C_mul] at he
  refine ⟨a, b, ?_⟩
  rw [← map_smul, ← map_smul, ← map_add, ← map_sub, h.low (by decide : 2 ≤ 3)]
  exact he

theorem annihilate (hz : z ∈ maximal A ^ 2) : (f Yb)^2 * z = 0 := by
  obtain ⟨p, rfl⟩ := h.onto z
  have hp := (h.low (by decide : 2 ≤ 3) p).mp hz
  obtain ⟨r, _, a, he⟩ := Hypersurface.next hp
  have ht := (h.ker _).mpr (cutoff c (Hypersurface.times (ymem 2) he))
  simp only [map_mul, map_pow, map_sub, map_add] at ht
  linear_combination ht + f r * h.xy2 + f (C a) * h.y4

variable {l u v : A.carrier}

theorem mul_four (hu : u ∈ maximal A) (hv : v ∈ maximal A ^ 4) : u * v = 0 := by
  have ht : u * v ∈ maximal A ^ 5 := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hu hv
  rwa [h.nil, Ideal.mem_bot] at ht

theorem mul_cube_congr (hz : z ∈ maximal A) (hl : l ∈ maximal A)
    (hd : z - l ∈ maximal A ^ 2) : f Xb * z^3 = f Xb * l^3 := by
  have hzl : z * l ∈ maximal A ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul hz hl
  have hm : z^2 + z * l + l^2 ∈ maximal A ^ 2 :=
    Ideal.add_mem _ (Ideal.add_mem _ (Ideal.pow_mem_pow hz 2) hzl) (Ideal.pow_mem_pow hl 2)
  have hp : (z - l) * (z^2 + z * l + l^2) ∈ maximal A ^ 4 := by
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact Ideal.mul_mem_mul hd hm
  linear_combination h.mul_four h.x_mem hp

/-- Multiplication by x isolates the cube of the first linear coefficient. -/
theorem x_cubic (a b : ℂ) :
    f Xb * (a • f Xb + b • f Yb)^3 = a^3 • f (Xb^4) := by
  simp only [Algebra.smul_def, map_pow]
  let α := algebraMap ℂ A.carrier a
  let β := algebraMap ℂ A.carrier b
  linear_combination 3 * α^2 * β * h.x3y + (3 * α * β^2 * f Xb + β^3 * f Yb) * h.xy2

/-- Along the y direction no quadratic correction changes the cube. -/
theorem y_cubic (hz : z ∈ maximal A) {b : ℂ} (hd : z - b • f Yb ∈ maximal A ^ 2) :
    z^3 = (b^3 * c) • f (Xb^4) := by
  have hy := (maximal A).smul_of_tower_mem b h.y_mem
  have hs : (z - b • f Yb)^2 ∈ maximal A ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact Ideal.pow_mem_pow hd _
  have ht := h.mul_four (Ideal.add_mem _ (Ideal.add_mem _ hz hy) hy) hs
  have hh := h.annihilate hd
  have he : z^3 = (b • f Yb)^3 := by
    rw [Algebra.smul_def] at ht hh ⊢
    linear_combination ht + 3 * (algebraMap ℂ A.carrier b)^2 * hh
  rw [he, smul_pow, h.y3, ← Algebra.smul_def, smul_smul, map_pow]

/-- For a nonzero parameter every element with zero cube lies in the square
of the maximal ideal. -/
theorem cube_zero (hc : c ≠ 0) (hz : z^3 = 0) : z ∈ maximal A ^ 2 := by
  have hm : z ∈ maximal A := (show IsNilpotent z from ⟨3, hz⟩).not_isUnit
  obtain ⟨a, b, hd⟩ := h.linear hm
  have hl := Ideal.add_mem (maximal A) ((maximal A).smul_of_tower_mem a h.x_mem)
    ((maximal A).smul_of_tower_mem b h.y_mem)
  have he := h.mul_cube_congr hm hl hd
  rw [hz, mul_zero, h.x_cubic] at he
  have ha : a = 0 := by
    by_contra hn
    exact pow_ne_zero _ hn ((smul_eq_zero.mp he.symm).resolve_right h.top_ne)
  subst a
  rw [zero_smul, zero_add] at hd
  rw [h.y_cubic hm hd] at hz
  have hb : b = 0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero _ hn) hc ((smul_eq_zero.mp hz).resolve_right h.top_ne)
  simpa [hb] using hd

end Chart

/-- The class of y witnesses the difference with the zero parameter. -/
theorem distinct (hc : c ≠ 0) :
    ¬ Nonempty ((Poly 2 ⧸ testIdeal 0) ≃ₐ[ℂ] (Poly 2 ⧸ testIdeal c)) := by
  rintro ⟨j⟩
  obtain ⟨R, ⟨e₀⟩, f₀, h₀⟩ := model 0
  obtain ⟨S, ⟨e₁⟩, f₁, h₁⟩ := model c
  let e := e₀.symm.trans (j.trans e₁)
  have hy := h₀.y3
  rw [map_zero, zero_mul] at hy
  have hz : e (f₀ Yb) ∈ maximal S ^ 2 :=
    h₁.cube_zero hc (by rw [← map_pow, hy, map_zero])
  have hm : Ideal.map e.symm (maximal S) ≤ maximal R := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun z h ↦ mt (isUnit_map_iff e.symm z).mp h
  have ht := Ideal.mem_map_of_mem e.symm hz
  rw [Ideal.map_pow, e.symm_apply_apply] at ht
  exact h₀.y_linear ((pow_le_pow_left' hm 2) ht)

end Filtered

/-- The two quotients of Section 6.1 have the same Hilbert function and the same
initial ideal, but are not isomorphic as complex algebras. -/
theorem filteredExample : FilteredExample :=
  ⟨Filtered.quotient 0, Filtered.quotient 1, Filtered.same_initial 0 1,
    Filtered.distinct one_ne_zero⟩

end HilbertModality.Examples
