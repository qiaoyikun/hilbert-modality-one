import HilbertModality.Incidence
import HilbertModality.IdealGeometry

/-!
# Compatibility and presentation kernels

A compatible map is determined by its values on the generators and its
independent value on 1. Fixing any one presentation lets us construct such
maps by substitution. In the surjective case a substitution lifts to an
automorphism, so its kernel lies in the presentation locus.
-/

noncomputable section
namespace HilbertModality

variable {H : HF} {β : Law (radicalDim H)} {L M : BottomMap H}
  {J : Ideal (Trunc H)}

theorem Compatible.mul_right (hc : Compatible H β L) (x y : Trunc H)
    (hy : y ∈ plusIdeal H) :
    L (x*y) = β (L x - aug H x • L 1) (L y) + aug H x • L y := by
  have ht : x - aug H x • (1 : Trunc H) ∈ plusIdeal H := by
    rw [← aug_zero_iff, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
  have he := hc _ ht y hy
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, map_sub, map_smul] at he
  exact sub_eq_iff_eq_add.mp he

theorem Compatible.ext (hL : Compatible H β L) (hM : Compatible H β M)
    (hv : ∀ i, L (varT H i) = M (varT H i)) (h1 : L 1 = M 1) : L = M := by
  apply LinearMap.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) x
  let q := Ideal.Quotient.mkₐ ℂ (cutoff H)
  change L (q p) = M (q p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    change L (q (algebraMap ℂ (Poly _) c)) = M (q (algebraMap ℂ (Poly _) c))
    rw [q.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul]
    change L (q p * varT H i) = M (q p * varT H i)
    rw [hL.mul_right _ _ (varT_mem H i), hM.mul_right _ _ (varT_mem H i), hp, hv, h1]

theorem wide_eq_zero_iff (H : HF) (L : BottomMap H) (x : Trunc H) :
    wide H L x = 0 ↔ x ∈ plusIdeal H ∧ L x = 0 := by
  rw [← aug_zero_iff]
  constructor
  · exact fun h ↦ ⟨congrFun h 0, funext (fun i ↦ (wide_succ H L x i).symm.trans
      (congrFun h i.succ))⟩
  · rintro ⟨ha,hl⟩
    funext i
    cases i using Fin.cases <;> simp [ha,hl]

theorem wide_surjective_iff (H : HF) (L : BottomMap H) :
    Function.Surjective (wide H L) ↔ ∀ v, ∃ x ∈ plusIdeal H, L x = v := by
  constructor
  · intro hs v
    obtain ⟨x,hx⟩ := hs (Fin.cons 0 v)
    refine ⟨x, (aug_zero_iff _ _).mp ?_, ?_⟩
    · exact congrFun hx 0
    · funext i
      simpa only [wide_succ, Fin.cons_succ] using congrFun hx i.succ
  · intro hs v
    let u : Vec (radicalDim H) := fun i ↦ v i.succ
    obtain ⟨x,hx,he⟩ := hs (u - v 0 • L 1)
    refine ⟨x + v 0 • (1 : Trunc H), ?_⟩
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [wide_zero, map_add, (aug_zero_iff _ _).mpr hx, zero_add, map_smul, map_one,
        smul_eq_mul, mul_one]
    | succ i => rw [wide_succ, map_add, map_smul, he, sub_add_cancel]

private theorem mem_quotientIdeal_iff {f : Vec (radicalDim H) →ₗ[ℂ] (Trunc H ⧸ J)}
    (hr : LinearMap.range f = quotientPower H J 1) (z : Trunc H ⧸ J) :
    z ∈ quotientIdeal H J ↔ ∃ v, f v = z := by
  change _ ↔ z ∈ LinearMap.range f
  rw [hr, quotientPower, pow_one]
  rfl

private theorem exists_compatible_of_substitution
    (f : Vec (radicalDim H) →ₗ[ℂ] (Trunc H ⧸ J)) (hi : Function.Injective f)
    (hr : LinearMap.range f = quotientPower H J 1)
    (hm : ∀ u v, f (β u v) = f u * f v)
    (F : Trunc H →ₐ[ℂ] (Trunc H ⧸ J)) (hf : Ideal.map F (plusIdeal H) ≤ quotientIdeal H J)
    (c : Vec (radicalDim H)) :
    ∃ L : BottomMap H, Compatible H β L ∧ L 1 = c ∧
      ∀ x ∈ plusIdeal H, f (L x) = F x := by
  obtain ⟨r,hrf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L : BottomMap H :=
    r.comp F.toLinearMap + (aug H).toLinearMap.smulRight (c - r 1)
  have he (x : Trunc H) : L x = r (F x) + aug H x • (c - r 1) := rfl
  have hx (x : Trunc H) (h : x ∈ plusIdeal H) : f (L x) = F x := by
    obtain ⟨u,hu⟩ := (mem_quotientIdeal_iff hr _).mp (hf (Ideal.mem_map_of_mem F h))
    rw [he, (aug_zero_iff _ _).mpr h, zero_smul, add_zero, ← hu,
      ← LinearMap.comp_apply r f, hrf, LinearMap.id_apply]
  refine ⟨L, ?_, ?_, hx⟩
  · intro x h y k
    apply hi
    rw [hm, hx _ h, hx _ k, hx _ (Ideal.mul_mem_left _ _ k), map_mul]
  · rw [he, map_one F, map_one (aug H), one_smul, add_comm, sub_add_cancel]

theorem exists_compatible (hβ : β ∈ X H) (v : Fin (embDim H) → Vec (radicalDim H))
    (c : Vec (radicalDim H)) :
    ∃ L : BottomMap H, Compatible H β L ∧ (∀ i, L (varT H i) = v i) ∧ L 1 = c := by
  obtain ⟨J, _, _, f, hi, hr, hm⟩ := exists_presents_of_mem_X hβ
  obtain ⟨F,hf,hv⟩ := exists_trunc_hom (H := H) (quotientIdeal H J)
    (quotientIdeal_nilpotent H J) (fun i ↦ f (v i))
    (fun i ↦ (mem_quotientIdeal_iff hr _).mpr ⟨v i,rfl⟩)
  obtain ⟨L,hL,h1,he⟩ := exists_compatible_of_substitution f hi hr hm F hf c
  exact ⟨L,hL,fun i ↦ hi ((he _ (varT_mem H i)).trans (hv i)),h1⟩

theorem exists_compatible_surj (hβ : β ∈ X H) :
    ∃ L : BottomMap H, Compatible H β L ∧ Function.Surjective (wide H L) := by
  obtain ⟨J, _, _, f, hi, hr, hm⟩ := exists_presents_of_mem_X hβ
  obtain ⟨L,hL,_,he⟩ := exists_compatible_of_substitution f hi hr hm
    (Ideal.Quotient.mkₐ ℂ J) le_rfl 0
  refine ⟨L,hL,(wide_surjective_iff H L).mpr (fun v ↦ ?_)⟩
  have hv := (mem_quotientIdeal_iff hr _).mpr ⟨v,rfl⟩
  obtain ⟨x,hx,hx'⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hv
  exact ⟨x,hx,hi ((he x hx).trans hx')⟩

private theorem exists_lift_of_compatible (hβ : β ∈ X H) (hc : Compatible H β L)
    (hs : Function.Surjective (wide H L)) :
    ∃ J, Presents H β J ∧ ∃ σ : Trunc H ≃ₐ[ℂ] Trunc H,
      ∀ x, wide H L x = 0 ↔ σ x ∈ J := by
  obtain ⟨J, hJ⟩ := exists_presents_of_mem_X hβ
  obtain ⟨f, hi, hr, hm⟩ := hJ.2.2
  obtain ⟨F,hf,hv⟩ := exists_trunc_hom (H := H) (quotientIdeal H J)
    (quotientIdeal_nilpotent H J) (fun i ↦ f (L (varT H i)))
    (fun i ↦ (mem_quotientIdeal_iff hr _).mpr ⟨_,rfl⟩)
  obtain ⟨M,hM,h1,he⟩ := exists_compatible_of_substitution f hi hr hm F hf (L 1)
  have hML : M = L := hM.ext hc (fun i ↦ hi ((he _ (varT_mem H i)).trans (hv i))) h1
  subst M
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨c,hy⟩ := sub_scalar_mem_quotientIdeal J y
    obtain ⟨v,hv⟩ := (mem_quotientIdeal_iff hr _).mp hy
    obtain ⟨x,hx,hx'⟩ := (wide_surjective_iff H L).mp hs v
    refine ⟨x + algebraMap ℂ (Trunc H) c, ?_⟩
    rw [map_add, ← he x hx, hx', hv, F.commutes, sub_add_cancel]
  obtain ⟨σ,hσ⟩ := lift_quotient_surjection hJ.2.1 F hsurj
  refine ⟨J,hJ,σ,fun x ↦ ?_⟩
  rw [wide_eq_zero_iff]
  constructor
  · rintro ⟨hx,hx'⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, hσ, ← he x hx, hx', map_zero]
  · intro hx
    have hm : σ x ∈ plusIdeal H := by
      apply (show plusIdeal H ^ 2 ≤ plusIdeal H from by
        simpa only [pow_one] using Ideal.pow_le_pow_right (I := plusIdeal H)
          (show 1 ≤ 2 by decide))
      exact hJ.2.1.2.1 hx
    have hx' : x ∈ plusIdeal H := by
      rw [← map_plusIdeal σ.symm]
      exact (Ideal.mem_map_iff_of_surjective _ σ.symm.surjective).mpr
        ⟨σ x,hm,σ.symm_apply_apply x⟩
    refine ⟨hx',hi ?_⟩
    rw [he x hx', ← hσ, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hx

theorem compatible_presents (hβ : β ∈ X H) (hc : Compatible H β L)
    (hs : Function.Surjective (wide H L)) :
    ∃ J, Presents H β J ∧ ∀ x, wide H L x = 0 ↔ x ∈ J := by
  obtain ⟨J,hJ,σ,hσ⟩ := exists_lift_of_compatible hβ hc hs
  let K := Ideal.map σ.symm.toRingEquiv.toRingHom J
  have hK : K ∈ Y H := idealOrbit_subset_Y hJ.2.1 ⟨σ.symm,rfl⟩
  refine ⟨K,?_,?_⟩
  · let e := Ideal.quotientEquivAlg J K σ.symm rfl
    obtain ⟨f,hi,hr,hm⟩ := hJ.2.2
    refine ⟨hβ,hK,e.toLinearMap.comp f,e.injective.comp hi,?_,?_⟩
    · rw [LinearMap.range_comp, hr]
      exact map_quotientPower_substitution σ.symm rfl 1
    · exact fun u v ↦ (congrArg e (hm u v)).trans (map_mul e _ _)
  · intro x
    unfold K
    rw [hσ, Ideal.mem_map_iff_of_surjective σ.symm.toRingEquiv.toRingHom σ.symm.surjective]
    constructor
    · exact fun hx ↦ ⟨σ x,hx,σ.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change σ (σ.symm y) ∈ J
      rwa [σ.apply_symm_apply]

end HilbertModality
