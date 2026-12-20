import HilbertModality.Truncation

/-! Affine coordinates on a marked quotient with a free choice of the image of 1. -/
noncomputable section
namespace HilbertModality

def aug (H : HF) : Trunc H →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (cutoff H) (MvPolynomial.aeval fun _ ↦ (0 : ℂ)) (by
    intro x hx
    have hle : variableIdeal (embDim H) ≤
        RingHom.ker (MvPolynomial.aeval (fun _ : Fin (embDim H) ↦ (0 : ℂ))) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact MvPolynomial.aeval_X _ _
    exact hle ((show cutoff H ≤ variableIdeal (embDim H) by
      simpa only [pow_one] using Ideal.pow_le_pow_right
        (I := variableIdeal (embDim H)) (Nat.succ_pos (lastDegree H))) hx))

theorem aug_zero_iff (H : HF) (x : Trunc H) : aug H x = 0 ↔ x ∈ plusIdeal H := by
  have hz (y : Trunc H) (hy : y ∈ plusIdeal H) : aug H y = 0 := by
    have ha := Ideal.pow_mem_pow hy (lastDegree H + 1)
    rw [plusIdeal_nilpotent, Ideal.mem_bot] at ha
    by_contra h
    exact pow_ne_zero (lastDegree H + 1) h (by rw [← map_pow, ha, map_zero])
  refine ⟨fun h ↦ ?_,hz x⟩
  obtain ⟨c,hc⟩ := sub_scalar_mem_plusIdeal H x
  have he := hz _ hc
  rw [map_sub, h, AlgHom.commutes, show algebraMap ℂ ℂ c = c by rfl, zero_sub, neg_eq_zero] at he
  simpa [he] using hc

def varT (H : HF) (i : Fin (embDim H)) : Trunc H :=
  Ideal.Quotient.mk (cutoff H) (MvPolynomial.X i)

theorem varT_mem (H : HF) (i : Fin (embDim H)) : varT H i ∈ plusIdeal H :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i,rfl⟩)

abbrev BottomMap (H : HF) := Trunc H →ₗ[ℂ] Vec (radicalDim H)

def wide (H : HF) (L : BottomMap H) : Trunc H →ₗ[ℂ] Vec (radicalDim H+1) where
  toFun x := Fin.cons (aug H x) (L x)
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.cases <;> simp

@[simp] theorem wide_zero (H : HF) (L : BottomMap H) (x) :
    wide H L x 0 = aug H x := rfl

@[simp] theorem wide_succ (H : HF) (L : BottomMap H) (x) (i : Fin (radicalDim H)) :
    wide H L x i.succ = L x i := by simp [wide]

def Compatible (H : HF) (β : Law (radicalDim H)) (L : BottomMap H) : Prop :=
  ∀ x ∈ plusIdeal H, ∀ y ∈ plusIdeal H, L (x*y) = β (L x) (L y)

end HilbertModality
