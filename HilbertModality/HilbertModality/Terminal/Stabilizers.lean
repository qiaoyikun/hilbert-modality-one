import HilbertModality.IdealToLaw
import HilbertModality.LiftingDerivations
import HilbertModality.Terminal.Profiles
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Operations

section TerminalIdeals

/-!
# The fixed-function presentation locus is a Grassmannian

No homogeneity is assumed. The dimensions in degrees one and d
force the entire ideal into the last power.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Terminal

variable {H : HF} {r : ℕ}

abbrev plain {H : HF} (I : Ideal (Trunc H)) := I.restrictScalars ℂ

theorem balance (I : Ideal (Trunc H)) (i : ℕ) :
    finrank ℂ (quotientPower H I i) +
    finrank ℂ (power H i ⊓ plain I : Submodule ℂ (Trunc H)) = finrank ℂ (power H i) := by
  have := finiteDimensional_trunc H
  let π := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hk : LinearMap.ker π = plain I := by
    ext
    exact Ideal.Quotient.eq_zero_iff_mem
  have he : (power H i).map π = quotientPower H I i := by
    ext x
    change (∃ z ∈ plusIdeal H ^ i, Ideal.Quotient.mk I z = x) ↔
      x ∈ Ideal.map (Ideal.Quotient.mk I) (plusIdeal H ^ i)
    rw [Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))]
  rw [← he,← hk]
  exact ranks π (power H i)

theorem Shape.subspace (h : Shape H r) {I : Ideal (Trunc H)} (hi : I ∈ Y H) :
    plain I ≤ W H ∧ finrank ℂ (plain I) = r := by
  have := finiteDimensional_trunc H
  have hd := h.degree
  have key (i) (hl : 1 ≤ i) (hu : i ≤ lastDegree H) :
      finrank ℂ (power H i ⊓ plain I : Submodule ℂ (Trunc H)) = r := by
    have he := balance I i
    rw [hi.2.2 i hl (by omega),h.ranks i hl hu] at he
    exact Nat.add_left_cancel he
  have h₁ : plain I ≤ power H 1 := fun _ hz ↦ Ideal.pow_le_pow_right
    (by decide : 1 ≤ 2) (hi.2.1 hz)
  have hr := key 1 le_rfl (by omega)
  rw [inf_eq_right.mpr h₁] at hr
  refine ⟨inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right ?_),hr⟩
  exact (key _ (by omega) le_rfl).trans hr.symm

theorem Shape.mem (h : Shape H r) {I : Ideal (Trunc H)}
    (hi : plain I ≤ W H) (hr : finrank ℂ (plain I) = r) : I ∈ Y H := by
  have hl (i : ℕ) (he : i ≤ lastDegree H) : plain I ≤ power H i :=
    fun _ hz ↦ Ideal.pow_le_pow_right he (hi hz)
  refine ⟨h.well,fun _ hz ↦ hl 2 h.degree hz,fun i hi₁ hi₂ ↦ ?_⟩
  have he := balance I i
  by_cases hi' : i ≤ lastDegree H
  · rw [inf_eq_right.mpr (hl _ hi'),hr,h.ranks _ hi₁ hi'] at he
    exact Nat.add_right_cancel he
  obtain rfl : i = lastDegree H+1 := by omega
  have h₀ : power H (lastDegree H+1) = ⊥ := by
    ext x
    change x ∈ plusIdeal H ^ (lastDegree H+1) ↔ x = 0
    rw [plusIdeal_nilpotent,Ideal.mem_bot]
  rw [h₀,bot_inf_eq,finrank_bot,add_zero] at he
  rw [he,List.drop_eq_nil_of_le (by unfold lastDegree; omega)]
  rfl

theorem Shape.mem_iff (h : Shape H r) (I : Ideal (Trunc H)) :
    I ∈ Y H ↔ plain I ≤ W H ∧ finrank ℂ (plain I) = r :=
  ⟨h.subspace,fun hi ↦ h.mem hi.1 hi.2⟩

end TerminalGeometry.Terminal

end

end TerminalIdeals

section TerminalPlanes

/-!
# From an arbitrary terminal plane to its presentation and back
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {r : ℕ}

set_option synthInstance.maxHeartbeats 80000 in
theorem kill {x y : Trunc H} (hx : x ∈ plusIdeal H) (hy : y ∈ W H) : x*y = 0 := by
  have h : x*y ∈ plusIdeal H ^ (lastDegree H + 1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx hy
  rwa [plusIdeal_nilpotent,Ideal.mem_bot] at h

def ofPlane (S : Submodule ℂ (W H)) : Ideal (Trunc H) where
  __ := (S.map (W H).subtype).toAddSubmonoid
  smul_mem' := by
    intro x y hy
    change x*y ∈ S.map (W H).subtype
    obtain ⟨z,hz,rfl⟩ := (show y ∈ S.map (W H).subtype from hy)
    obtain ⟨c,hc⟩ := sub_scalar_mem_plusIdeal H x
    have he := kill hc z.property
    rw [sub_mul,sub_eq_zero,← Algebra.smul_def] at he
    exact ⟨c • z,S.smul_mem _ hz,he.symm⟩

def plane (a : Space H) : Submodule ℂ (W H) := (plain a.J).comap (W H).subtype

theorem plane_mem (a : Space H) (x : W H) : x ∈ plane a ↔ x.val ∈ a.J := Iff.rfl

theorem Shape.map_plane (h : Shape H r) (a : Space H) :
    (plane a).map (W H).subtype = plain a.J := by
  rw [plane,Submodule.map_comap_subtype,inf_eq_right.mpr (h.subspace a.mem).1]

theorem Shape.plane_dim (h : Shape H r) (a : Space H) :
    finrank ℂ (plane a) = r := by
  rw [(Submodule.equivMapOfInjective _ (W H).subtype_injective (plane a)).finrank_eq,
    h.map_plane]
  exact (h.subspace a.mem).2

theorem Shape.plane_injective (h : Shape H r) : Function.Injective (plane (H := H)) := by
  intro a b he
  have hj : plain a.J = plain b.J := by rw [← h.map_plane,← h.map_plane,he]
  exact Space.ext (Ideal.ext fun x ↦ SetLike.ext_iff.mp hj x)

def Shape.present (h : Shape H r) (S : Submodule ℂ (W H)) (hs : finrank ℂ S = r) :
    Space H := by
  refine ⟨ofPlane S,h.mem ?_ ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  change finrank ℂ (S.map (W H).subtype) = r
  rw [← (Submodule.equivMapOfInjective _ (W H).subtype_injective S).finrank_eq,hs]

@[simp] theorem Shape.plane_present (h : Shape H r) (S : Submodule ℂ (W H))
    (hs : finrank ℂ S = r) : plane (h.present S hs) = S :=
  Submodule.comap_map_eq_of_injective (W H).subtype_injective _

def Shape.planes (h : Shape H r) : Space H ≃ {S : Submodule ℂ (W H) // finrank ℂ S = r} :=
  ⟨fun a ↦ ⟨plane a,h.plane_dim a⟩,fun S ↦ h.present S.val S.property,
    fun a ↦ h.plane_injective (h.plane_present (plane a) _),
    fun S ↦ Subtype.ext (h.plane_present S.val _)⟩

end TerminalGeometry.Terminal

end

end TerminalPlanes

section PowerPolarization

/-!
# Polarization one factor at a time

In a commutative algebra over a field of characteristic zero, the
d-th power of the ideal generated by a linear subspace is generated
by the d-th powers of the elements of that subspace.
-/

noncomputable section
open Module Polynomial
namespace TerminalGeometry.Terminal

variable {k V A : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [CommRing A] [Algebra k A]

theorem polar_step (φ : A →ₗ[k] k) (x y : A) (d : ℕ)
    (h : ∀ t : k, φ ((t • x + y)^(d+1)) = 0) : φ (x*y^d) = 0 := by
  let c (i : ℕ) := ((d+1).choose i : k) * φ (x^i * y^(d+1-i))
  have he : (∑ i ∈ Finset.range (d+2), monomial i (c i)) = (0 : Polynomial k) := by
    apply Polynomial.funext
    intro t
    rw [eval_finset_sum,eval_zero,← h t,add_pow,map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_monomial,smul_pow,smul_mul_assoc,mul_comm _ (↑((d+1).choose i) : A),
      ← nsmul_eq_mul,map_nsmul,map_smul,smul_eq_mul,nsmul_eq_mul]
    dsimp [c]
    ring
  have hc := congrArg (fun p : Polynomial k ↦ p.coeff 1) he
  have hm : 1 ∈ Finset.range (d+2) := Finset.mem_range.mpr (by omega)
  simp only [finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq',hm,if_true,coeff_zero] at hc
  simp only [c,Nat.choose_one_right,pow_one,Nat.add_sub_cancel] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

theorem product_span (L : V →ₗ[k] A) (x y : V) (d : ℕ) :
    L x * L y ^ d ∈ Submodule.span k (Set.range fun v ↦ L v ^ (d+1)) := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := Submodule.span k (Set.range fun v ↦ L v ^ (d+1))),Submodule.mem_dualCoannihilator]
  intro φ hφ
  apply polar_step φ _ _ _
  intro t
  rw [← map_smul,← map_add]
  exact (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span
    (Set.mem_range_self _))

theorem span_power (L : V →ₗ[k] A) (d : ℕ) :
    Ideal.span (Set.range L) ^ d = Ideal.span (Set.range fun v ↦ L v ^ d) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · induction d with
    | zero =>
      rw [pow_zero,Ideal.one_eq_top,← eq_top_iff,Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0,pow_zero _⟩
    | succ d ih =>
      rw [pow_succ']
      refine (mul_le_mul_left' ih _).trans ?_
      rw [Ideal.span_mul_span']
      apply Ideal.span_le.mpr
      rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
      exact (Submodule.span_le (R := k) (p :=
        (Ideal.span (Set.range fun v ↦ L v ^ (d+1))).restrictScalars k)).mpr
        (fun _ h ↦ Ideal.subset_span h) (product_span L x y d)
  rintro _ ⟨x,rfl⟩
  exact Ideal.pow_mem_pow (I := Ideal.span (Set.range L))
    (Ideal.subset_span (Set.mem_range_self x)) d

end TerminalGeometry.Terminal

end

end PowerPolarization

section TerminalPowers

/-!
# Powers of linear forms span the entire top layer
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace TerminalGeometry.Terminal

variable {H : HF}

def purePower (H : HF) (x : Vec (embDim H)) : W H :=
  ⟨lin H x ^ lastDegree H, Ideal.pow_mem_pow (lin_mem _) _⟩

theorem linear_generators (H : HF) : Ideal.span (Set.range (lin H)) = plusIdeal H := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact lin_mem _
  rw [plusIdeal_eq_span]
  refine Ideal.span_mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨_,lin_basis i⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem power_span (H : HF) : Submodule.span ℂ (Set.range (purePower H)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (purePower H))
  have h : plusIdeal H ^ lastDegree H ≤ ofPlane S := by
    rw [← linear_generators,span_power]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨purePower H x,Submodule.subset_span (Set.mem_range_self _),rfl⟩
  apply top_unique
  intro z _
  obtain ⟨v,hv,he⟩ := (show z.val ∈ S.map (W H).subtype from h z.property)
  exact (Subtype.ext he : v = z) ▸ hv

theorem power_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : W H →ₗ[ℂ] V} (h : ∀ x, f (purePower H x) = g (purePower H x)) : f = g := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span ℂ (Set.range (purePower H)) := by rw [power_span]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact h y
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

end TerminalGeometry.Terminal

end

end TerminalPowers

section TerminalHomogeneous

/-!
# The canonical top form of an element in the last power

This identification uses the truncated polynomial coordinates. It
does not require choosing a splitting of the quotient ideal.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic MvPolynomial
namespace TerminalGeometry.Terminal

variable {H : HF}

abbrev Forms (H : HF) := homogeneousSubmodule (Fin (embDim H)) ℂ (lastDegree H)

def homogeneousEquiv (H : HF) : Forms H ≃ₗ[ℂ] W H where
  toFun p := ⟨proj H p.val,by
    change proj H p.val ∈ plusIdeal H ^ lastDegree H
    rw [plusIdeal,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (homogeneous_mem_variable_power p.property)⟩
  map_add' x y := Subtype.ext (map_add (proj H) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (proj H) c x.val)
  invFun z := ⟨part (le_refl (lastDegree H)) z.val,by
    obtain ⟨p,hp,he⟩ := PlaneCubic.top (H := H) rfl z.property
    rw [← he,part_proj]
    exact homogeneousComponent_mem _ _⟩
  left_inv p := Subtype.ext (by
    change part _ (proj H p.val) = p.val
    rw [part_proj,homogeneousComponent_of_mem p.property,if_pos rfl])
  right_inv z := Subtype.ext (last_recover z)

theorem sample_form (p : Forms H) (v : Vec (embDim H)) :
    sample v (homogeneousEquiv H p) = aeval v p.val := by
  change aeval v ((homogeneousEquiv H).symm (homogeneousEquiv H p)).val = _
  rw [LinearEquiv.symm_apply_apply]

end TerminalGeometry.Terminal

end

end TerminalHomogeneous

section FlowPowers

/-!
# The action of a linear vector field on the last layer

Pull back the existing pure power spanning lemma to the polynomial ring.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

theorem forms_span {f : Poly (embDim H)} (hf : f ∈ Terminal.Forms H) :
    f ∈ Submodule.span ℂ (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) := by
  let L := (part (le_refl (lastDegree H))).comp (W H).subtype
  have he (x : Vec (embDim H)) : L (purePower H x) = linearForm x ^ lastDegree H := by
    change part (le_refl (lastDegree H)) (lin H x ^ lastDegree H) = _
    have hp : (linearForm x ^ lastDegree H).IsHomogeneous (lastDegree H) := by
      simpa only [one_mul] using (linearForm_homogeneous x).pow (lastDegree H)
    rw [← linearForm_proj,← map_pow,part_proj,homogeneousComponent_of_mem hp,if_pos rfl]
  have hm : f ∈ Submodule.map L (Submodule.span ℂ (Set.range (purePower H))) := by
    refine ⟨homogeneousEquiv H ⟨f,hf⟩,by rw [power_span]; trivial,?_⟩
    change part (le_refl (lastDegree H)) (proj H f) = _
    rw [part_proj,homogeneousComponent_of_mem hf,if_pos rfl]
  rw [Submodule.map_span,← Set.range_comp,show L ∘ purePower H = _ from funext he] at hm
  exact hm

theorem field_linear {n : ℕ} (T : Square n) (x : Vec n) :
    fieldMap n T (linearForm x) = ∑ i, x i • linearForm (T i) := by
  unfold linearForm
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Derivation.map_smul,field_X]; rfl

theorem field_form (hd : 2 ≤ lastDegree H) (T : Square (embDim H)) {f : Poly (embDim H)}
    (hf : f ∈ Terminal.Forms H) : fieldMap _ T f ∈ Terminal.Forms H := by
  have hs : Submodule.span ℂ (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      (Terminal.Forms H).comap (fieldMap _ T).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change fieldMap _ T (linearForm x ^ lastDegree H) ∈ Terminal.Forms H
    rw [Derivation.leibniz_pow,smul_eq_mul,field_linear]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    apply Submodule.smul_mem
    have he : (∑ i, x i • linearForm (T i)).IsHomogeneous 1 :=
      (homogeneousSubmodule (Fin (embDim H)) ℂ 1).sum_mem
        fun i _ ↦ Submodule.smul_mem _ _ (linearForm_homogeneous _)
    have h := ((linearForm_homogeneous x).pow (lastDegree H-1)).mul he
    rw [one_mul,Nat.sub_add_cancel (by omega : 1 ≤ lastDegree H)] at h
    exact h
  exact hs (forms_span hf)

end TerminalGeometry.Terminal.Flow

end

end FlowPowers

section LocalDerivations

/-!
# Derivations of the unital algebra

A complex derivation gives a dual-number section. By the companion's
stability lemma its second coordinate preserves the radical. Hence the
extension from radical coordinates is surjective as well as injective.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

variable {A : LocalModel} {d : ℕ} {b : Law d} {H : HF}

namespace RadicalFrame
open HilbertModality.Infinitesimal TrivSqZeroExt
variable (F : RadicalFrame A b)

def sectionHom (D : Derivation ℂ A.carrier A.carrier) : A.carrier →+* Thick A where
  toFun a := tau A a (D a)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    simp only [tau_snd,snd_mul,tau_fst,D.leibniz,smul_eq_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,mul_comm y (D x)]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp

theorem preserves (D : Derivation ℂ A.carrier A.carrier) {a : A.carrier}
    (ha : a ∈ maximal A) : D a ∈ maximal A := by
  have hn : IsNilpotent (maximal A) := by
    rw [maximal,← IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨k,hk⟩ := hn
  have h : maximal A ^ (k+1) = ⊥ := by rw [pow_succ,hk,zero_mul,Ideal.zero_eq_bot]
  exact Lifts.stable (g := sectionHom D) (fun _ ↦ rfl) h a ha

theorem extension_surjective : Function.Surjective F.extension := by
  intro D
  let T := F.coord.comp (D.toLinearMap.comp F.f)
  have ht (u : Vec d) : F.f (T u) = D (F.f u) := by
    have h := preserves D ((F.mem _).mp ⟨u,rfl⟩)
    obtain ⟨v,hv⟩ := (F.mem _).mpr h
    change F.f (F.coord (D (F.f u))) = _
    rw [← hv,F.coord_f]
  have hm : T ∈ lawDerivations b := by
    refine (mem_lawDerivations b _).mpr fun u v ↦ F.inj ?_
    rw [ht,F.mul,D.leibniz,map_add,F.mul,F.mul,ht,ht,smul_eq_mul,smul_eq_mul]
    ring
  refine ⟨⟨T,hm⟩,Derivation.ext fun a ↦ ?_⟩
  obtain ⟨c,u,rfl⟩ := F.decompose a
  rw [map_add,map_add,Derivation.map_algebraMap,D.map_algebraMap,F.extension_f,ht]

def equivalence : lawDerivations b ≃ₗ[ℂ] Derivation ℂ A.carrier A.carrier :=
  LinearEquiv.ofBijective F.extension ⟨F.extension_injective,F.extension_surjective⟩

theorem restriction (D : Derivation ℂ A.carrier A.carrier) (v : Vec d) :
    F.f ((F.equivalence.symm D).val v) = D (F.f v) := by
  rw [← F.extension_f]
  exact congrArg (fun δ : Derivation ℂ A.carrier A.carrier ↦ δ (F.f v))
    (F.equivalence.apply_symm_apply D)

end RadicalFrame

theorem local_derivations (h : ModelsLaw A b) :
    derivationDim b = finrank ℂ (Derivation ℂ A.carrier A.carrier) := by
  obtain ⟨F⟩ := RadicalFrame.nonempty h
  exact F.equivalence.finrank_eq

theorem intrinsic_dimensions (h : HasHilbert A H) :
    let a : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,h⟩
    let r := finrank ℂ (Derivation ℂ A.carrier A.carrier)
    orbitDimension a + r = (radicalDim H)^2 ∧
      Presentation.fiberDimension a + r = embDim H * radicalDim H := by
  let a : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,h⟩
  obtain ⟨β,hβ,ha⟩ := h.exists_law
  have he : β ∈ orbit a := by
    apply (isomorphic_iff_lawOrbit (rep_models a) ha).mp
    exact Quotient.exact (Quotient.out_eq a)
  have hd := class_dimensions a β he
  rw [local_derivations ha] at hd
  exact hd

end TerminalGeometry

end

end LocalDerivations

section LinearDerivations

/-!
# A lower bound from the linear action of derivations

A derivation is determined on the generators. If each derivation
is scalar on their classes modulo the square of the maximal ideal,
the space of possible images has dimension at most 1+n(D-n).
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {r : ℕ}
variable {A : LocalModel} (π : Trunc H →ₐ[ℂ] A.carrier)


def generatorValues : Derivation ℂ A.carrier A.carrier →ₗ[ℂ] (Fin (embDim H) → A.carrier) where
  toFun D i := D (π (truncVar H i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem generatorValues_injective (hs : Function.Surjective π) :
    Function.Injective (generatorValues π) := by
  intro D E h
  apply Derivation.ext
  intro a
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨p,rfl⟩ := projects x
  induction p using MvPolynomial.induction_on with
  | C c =>
    change D (π (proj H (algebraMap ℂ _ c))) = E (π (proj H (algebraMap ℂ _ c)))
    rw [AlgHom.commutes,AlgHom.commutes,D.map_algebraMap,E.map_algebraMap]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    have hi : D (π (proj H (MvPolynomial.X i))) = E (π (proj H (MvPolynomial.X i))) :=
      congrFun h i
    rw [map_mul,map_mul,D.leibniz,E.leibniz,hp,hi]

def scalarValues :
    (ℂ × (Fin (embDim H) → powerSpace A 2)) →ₗ[ℂ] (Fin (embDim H) → A.carrier) where
  toFun x i := x.1 • π (truncVar H i) + (x.2 i).val
  map_add' u v := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,add_smul]
    abel
  map_smul' c u := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      RingHom.id_apply,smul_assoc,smul_add]

def ScalarLinear : Prop :=
  ∀ D : Derivation ℂ A.carrier A.carrier, ∃ c : ℂ,
    ∀ i, D (π (truncVar H i)) - c • π (truncVar H i) ∈ powerSpace A 2

theorem scalar_rank (ha : HasHilbert A H) (hs : Function.Surjective π) (h : ScalarLinear π) :
    finrank ℂ (Derivation ℂ A.carrier A.carrier) ≤ 1 + embDim H * (H.drop 2).sum := by
  have hr : LinearMap.range (generatorValues π) ≤ LinearMap.range (scalarValues π) := by
    rintro _ ⟨D,rfl⟩
    obtain ⟨c,hc⟩ := h D
    refine ⟨(c,fun i ↦ ⟨_,hc i⟩),?_⟩
    funext i
    exact add_sub_cancel _ _
  rw [← LinearMap.finrank_range_of_inj (generatorValues_injective π hs)]
  refine (Submodule.finrank_mono hr).trans ((scalarValues π).finrank_range_le.trans ?_)
  simp [Module.finrank_prod,Module.finrank_pi_fintype,ha.power_rank]

theorem scalar_orbit (ha : HasHilbert A H) (hs : Function.Surjective π) (h : ScalarLinear π) :
    ∃ x : Classes H, embDim H ^ 2 - 1 ≤ fiberDimension x := by
  let x : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,ha⟩
  refine ⟨x,?_⟩
  have hd : fiberDimension x + finrank ℂ (Derivation ℂ A.carrier A.carrier) =
      embDim H * radicalDim H := (intrinsic_dimensions ha).2
  have hr : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa only [radicalDim,embDim,List.drop_one] using drop_sum_eq H 1
  rw [hr,mul_add,← sq] at hd
  have := scalar_rank π ha hs h
  omega

end TerminalGeometry.Terminal

end

end LinearDerivations

section TerminalQuotient

/-!
# Linear parts of derivations on a presented algebra
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal

variable {H : HF} {r : ℕ}
variable {A : LocalModel} {a : Space H}

/-- Quotient coordinates compatible with the maximal ideal. -/
structure QuotientMap (a : Space H) (A : LocalModel) where
  π : Trunc H →ₐ[ℂ] A.carrier
  onto : Function.Surjective π
  kernel : ∀ x, π x = 0 ↔ x ∈ a.J
  radical : Ideal.map π (plusIdeal H) = maximal A

theorem exists_quotient (a : Space H) :
    ∃ A, HasHilbert A H ∧ Nonempty (QuotientMap a A) := by
  obtain ⟨A,ha,q,hq⟩ := exists_model_of_mem_Y a.mem
  let π := q.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ a.J)
  have hs : Function.Surjective π := q.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ a.J)
  refine ⟨A,ha,⟨π,hs,fun x ↦ ?_,?_⟩⟩
  · change q (Ideal.Quotient.mk a.J x) = 0 ↔ _
    rw [map_eq_zero_iff q q.injective,Ideal.Quotient.eq_zero_iff_mem]
  simp only [powerSpace,quotientPower,pow_one] at hq
  ext x
  rw [Ideal.mem_map_iff_of_surjective π hs]
  change _ ↔ x ∈ (maximal A).restrictScalars ℂ
  rw [← hq,Submodule.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,Ideal.mem_map_of_mem _ hz,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
  exact ⟨x,hx,rfl⟩

namespace QuotientMap

variable (Q : QuotientMap a A)

theorem in_radical (i : Fin (embDim H)) : Q.π (truncVar H i) ∈ maximal A := by
  rw [← Q.radical]
  exact Ideal.mem_map_of_mem _ ((lin_basis i) ▸ lin_mem (basisVector i))

theorem in_square {z : Trunc H} (hz : z ∈ plusIdeal H ^ 2) :
    Q.π z ∈ powerSpace A 2 := by
  change Q.π z ∈ maximal A ^ 2
  rw [← Q.radical,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hz

theorem linear_parts (D : Derivation ℂ A.carrier A.carrier) :
    ∃ T : Fin (embDim H) → Vec (embDim H), ∀ i, ∃ z ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z) := by
  have hx (i) : ∃ v, ∃ z ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = Q.π (lin H v + z) := by
    have he := RadicalFrame.preserves D (Q.in_radical i)
    rw [← Q.radical,Ideal.mem_map_iff_of_surjective Q.π Q.onto] at he
    obtain ⟨x,hx,h⟩ := he
    obtain ⟨_,⟨v,rfl⟩,hz⟩ := exists_linear_part (T := LinearMap.range (lin H))
      (fun j ↦ ⟨_,lin_basis j⟩) _ hx
    exact ⟨v,_,hz,by rw [add_sub_cancel,h]⟩
  exact Classical.axiomOfChoice hx

end QuotientMap

end TerminalGeometry.Terminal

end

end TerminalQuotient

section FlowLift

/-!
# Differentiating top-degree equations

On the last power, a derivation depends only on its linear part T on
the generators. The terms of order at least two disappear by truncation.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H} {A : LocalModel}
variable (Q : QuotientMap a A) (D : Derivation ℂ A.carrier A.carrier)
variable (T : Square (embDim H))
variable (hT : ∀ i, ∃ z ∈ plusIdeal H ^ 2,
    D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z))

include hT

theorem lift_linear (x : Vec (embDim H)) : ∃ z ∈ plusIdeal H ^ 2,
    D (Q.π (lin H x)) = Q.π (proj H (fieldMap _ T (linearForm x)) + z) := by
  choose z hz he using hT
  refine ⟨∑ i, x i • z i,?_,?_⟩
  · exact ((plusIdeal H ^ 2).restrictScalars ℂ).sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (hz i)
  rw [field_linear,map_sum,← linearForm_proj (H := H) x,linearForm,map_sum,map_sum,map_sum,
    ← Finset.sum_add_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,linearForm_proj,D.map_smul,← smul_add]
  change x i • D (Q.π (truncVar H i)) = _
  rw [he]

theorem lift_power (hd : 2 ≤ lastDegree H) (x : Vec (embDim H)) :
    D (Q.π (proj H (linearForm x ^ lastDegree H))) =
      Q.π (proj H (fieldMap _ T (linearForm x ^ lastDegree H))) := by
  obtain ⟨z,hz,he⟩ := lift_linear Q D T hT x
  have hk : lin H x ^ (lastDegree H-1) * z = 0 := by
    have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (lin_mem x) (lastDegree H-1)) hz
    rwa [← pow_add,show lastDegree H-1+2 = lastDegree H+1 by omega,plusIdeal_nilpotent,
      Ideal.mem_bot] at h
  rw [map_pow,linearForm_proj,map_pow,D.leibniz_pow,he,smul_eq_mul,← map_pow,← map_mul,
    mul_add,hk,add_zero,Derivation.leibniz_pow,smul_eq_mul,map_nsmul,map_nsmul,
    map_mul (proj H),map_pow,linearForm_proj]

theorem lift_form (hd : 2 ≤ lastDegree H) {f : Poly (embDim H)}
    (hf : f ∈ Terminal.Forms H) :
    D (Q.π (proj H f)) = Q.π (proj H (fieldMap _ T f)) := by
  have h := forms_span hf
  clear hf
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x,rfl⟩ := hg
    exact lift_power Q D T hT hd x
  | zero => simp
  | add f g _ _ hf hg => simp only [map_add,hf,hg]
  | smul c f _ hf => simp only [map_smul,Derivation.map_smul,hf]

end TerminalGeometry.Terminal.Flow

end

end FlowLift

section FlowStabilizer

/-!
# Linear stabilizer of a terminal plane of equations

The stabilizer is the space of matrices whose induced vector fields
preserve the relations. It contains the linear part of every derivation.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

def relations (a : Space H) : Submodule ℂ (Forms (embDim H) (lastDegree H)) :=
  (plane a).map (homogeneousEquiv H).symm.toLinearMap

theorem relation_mem (a : Space H) (f : Forms (embDim H) (lastDegree H)) :
    f ∈ relations a ↔ proj H f.val ∈ a.J :=
  (plane a).mem_map_equiv

theorem relations_dim (h : Shape H r) (a : Space H) :
    finrank ℂ (relations a) = r :=
  ((homogeneousEquiv H).symm.finrank_map_eq _).trans (h.plane_dim a)

def stabilizer (a : Space H) : Submodule ℂ (Square (embDim H)) where
  carrier := {T | ∀ f : relations a, proj H (fieldMap _ T f.val.val) ∈ a.J}
  zero_mem' := by
    intro f
    simp
  add_mem' := by
    intro T U ht hu f
    rw [map_add,Derivation.add_apply,map_add]
    exact a.J.add_mem (ht f) (hu f)
  smul_mem' := by
    intro c T ht f
    rw [map_smul,Derivation.smul_apply,map_smul]
    exact (a.J.restrictScalars ℂ).smul_mem c (ht f)

theorem invariant (h : Shape H r) {a : Space H} {T : Square (embDim H)}
    (ht : T ∈ stabilizer a) (f : relations a) :
    ∃ g : relations a, fieldMap _ T f.val.val = g.val.val := by
  let g : Forms (embDim H) (lastDegree H) :=
    ⟨_,field_form h.degree T f.val.property⟩
  exact ⟨⟨g,(relation_mem _ _).mpr (ht f)⟩,rfl⟩

theorem stabilizes (h : Shape H r) {a : Space H} {A : LocalModel}
    (Q : QuotientMap a A) (D : Derivation ℂ A.carrier A.carrier) (T : Square (embDim H))
    (hT : ∀ i, ∃ z ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z)) : T ∈ stabilizer a := by
  intro f
  rw [← Q.kernel,← lift_form Q D T hT h.degree f.val.property,
    (Q.kernel _).mpr ((relation_mem _ _).mp f.property),map_zero]

end TerminalGeometry.Terminal.Flow

end

end FlowStabilizer
