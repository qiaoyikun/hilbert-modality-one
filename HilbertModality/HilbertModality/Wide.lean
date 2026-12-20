import HilbertModality.Incidence
import HilbertModality.Words
import HilbertModality.IdealToLaw

/-! Word bases and transport of multiplication along an augmented quotient map. -/

noncomputable section
namespace HilbertModality
open Module

variable {H : HF}

theorem exists_word_basis_of_surjective {q : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)}
    (hs : Function.Surjective q) :
    ∃ w : QuotIndex H → Word H, Function.Bijective
      ((Pi.basisFun ℂ (QuotIndex H)).constr ℂ (fun i ↦ q (wordValue H (w i)))) := by
  classical
  obtain ⟨κ, a, ha, hsp, hi⟩ := exists_linearIndependent' ℂ (q ∘ wordValue H)
  rw [Set.range_comp q, ← Submodule.map_span, wordValue_span, Submodule.map_top,
    LinearMap.range_eq_top.mpr hs] at hsp
  let B := Basis.mk hi hsp.ge
  haveI : Finite κ := Finite.of_injective _ ha
  letI := Fintype.ofFinite κ
  have hc : Fintype.card κ = radicalDim H + 1 := by
    rw [← finrank_eq_card_basis B]
    simp [Vec]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let b := Pi.basisFun ℂ (QuotIndex H)
  let f := b.equiv B e
  refine ⟨a ∘ e, ?_⟩
  have he : b.constr ℂ (fun i ↦ q (wordValue H ((a ∘ e) i))) = f.toLinearMap := by
    apply b.ext
    intro i
    rw [b.constr_basis, LinearEquiv.coe_coe, Basis.equiv_apply]
    exact (Basis.mk_apply hi hsp.ge _).symm
  rw [he]
  exact f.bijective

theorem exists_word_basis (L : BottomMap H) (hs : Function.Surjective (wide H L)) :
    ∃ w : QuotIndex H → Word H, Function.Bijective
      ((Pi.basisFun ℂ (QuotIndex H)).constr ℂ (fun i ↦ wide H L (wordValue H (w i)))) :=
  exists_word_basis_of_surjective hs

theorem exists_radical_section {L : BottomMap H} (hs : Function.Surjective (wide H L)) :
    ∃ R : Vec (radicalDim H) →ₗ[ℂ] Trunc H, (∀ u, R u ∈ plusIdeal H) ∧ ∀ u, L (R u) = u := by
  obtain ⟨s, hs'⟩ := (wide H L).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let c : Vec (radicalDim H) →ₗ[ℂ] Vec (radicalDim H + 1) :=
    { toFun := fun x ↦ Fin.cons 0 x
      map_add' := by intros; funext i; cases i using Fin.cases <;> simp
      map_smul' := by intros; funext i; cases i using Fin.cases <;> simp }
  let R := s.comp c
  have h (u) : wide H L (R u) = c u := DFunLike.congr_fun hs' (c u)
  refine ⟨R, fun u ↦ (aug_zero_iff _ _).mp (congrFun (h u) 0), fun u ↦ ?_⟩
  funext i
  simpa [c] using congrFun (h u) i.succ

theorem wide_eq_iff {J : Ideal (Trunc H)} {L : BottomMap H}
    (hk : ∀ x, wide H L x = 0 ↔ x ∈ J) (x y : Trunc H) :
    wide H L x = wide H L y ↔ Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := by
  rw [← sub_eq_zero, ← map_sub, hk, Ideal.Quotient.eq]

theorem exists_law_of_wide {J : Ideal (Trunc H)} {L : BottomMap H} (hj : J ∈ Y H)
    (hs : Function.Surjective (wide H L)) (hk : ∀ x, wide H L x = 0 ↔ x ∈ J) :
    ∃ β, Presents H β J ∧ Compatible H β L := by
  obtain ⟨R, hr, hl⟩ := exists_radical_section hs
  let π := Ideal.Quotient.mkₐ ℂ J
  let f := π.toLinearMap.comp R
  have hf (x : Trunc H) (hx : x ∈ plusIdeal H) : f (L x) = π x := by
    apply (wide_eq_iff hk (R (L x)) x).mp
    funext i
    cases i using Fin.cases with
    | zero => rw [wide_zero, wide_zero, (aug_zero_iff _ _).mpr (hr _), (aug_zero_iff _ _).mpr hx]
    | succ i => rw [wide_succ, wide_succ, hl]
  have hi : Function.Injective f := by
    intro u v he
    have h := (wide_eq_iff hk (R u) (R v)).mpr he
    funext i
    simpa only [wide_succ, hl] using congrFun h i.succ
  have hfr : LinearMap.range f = quotientPower H J 1 := by
    rw [quotientPower, pow_one]
    ext y
    change (∃ u, f u = y) ↔ y ∈ Ideal.map (Ideal.Quotient.mk J) (plusIdeal H)
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    exact ⟨fun ⟨u, h⟩ ↦ ⟨R u, hr u, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨L x, (hf x hx).trans h⟩⟩
  let μ := fun u v ↦ L (R u * R v)
  have hμ (u v) : f (μ u v) = f u * f v :=
    (hf _ (Ideal.mul_mem_left _ _ (hr v))).trans (map_mul π _ _)
  let β : Law (radicalDim H) := LinearMap.mk₂ ℂ μ
    (by intros; apply hi; simp only [hμ, map_add, add_mul])
    (by intros; apply hi; simp only [hμ, map_smul, smul_mul_assoc])
    (by intros; apply hi; simp only [hμ, map_add, mul_add])
    (by intros; apply hi; simp only [hμ, map_smul, mul_smul_comm])
  have hb (u v) : f (β u v) = f u * f v := hμ u v
  obtain ⟨A, ha, e, he⟩ := exists_model_of_mem_Y hj
  have hm : ModelsLaw A β := by
    refine ⟨e.toLinearMap.comp f, e.injective.comp hi, ?_, ?_⟩
    · rw [LinearMap.range_comp, hfr, he]
    · exact fun u v ↦ (congrArg e (hb u v)).trans (map_mul e _ _)
  refine ⟨β, ⟨hm.mem_X ha, hj, f, hi, hfr, hb⟩, ?_⟩
  intro x hx y hy
  apply hi
  rw [hb, hf _ hx, hf _ hy, hf _ (Ideal.mul_mem_left _ x hy), map_mul]

end HilbertModality
