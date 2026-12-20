import HilbertModality.Wide

/-! Matrices of marked vectors link a normalized quotient chart and a free
choice of coordinates on the augmented quotient. -/

noncomputable section
namespace HilbertModality
open Matrix

variable {H : HF} {J : Ideal (Trunc H)} {u : Marks H}
  {q : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1)} {L : BottomMap H}
  {M : Matrix (QuotIndex H) (QuotIndex H) ℂ}

theorem normalized_surjective (hu : ∀ i, q (u i) = basisVector i) : Function.Surjective q := by
  intro v
  refine ⟨∑ i, v i • u i, ?_⟩
  rw [map_sum]
  simp only [map_smul, hu]
  exact funext fun i ↦ by simp [Finset.sum_apply, basisVector, Pi.single_apply]

theorem normalized_aug (hj : J ∈ Y H) (hu : ∀ i, q (u i) = basisVector i)
    (hk : ∀ x, q x = 0 ↔ x ∈ J) (x : Trunc H) :
    ∑ i, aug H (u i) * q x i = aug H x := by
  have h : x - ∑ i, q x i • u i ∈ J := by
    rw [← hk, map_sub, map_sum, sub_eq_zero]
    funext i
    simp [hu, Finset.sum_apply, basisVector, Pi.single_apply]
  have hi : plusIdeal H ^ 2 ≤ plusIdeal H := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (I := plusIdeal H) (show 1 ≤ 2 by decide)
  have he := (aug_zero_iff H _).mpr (hi (hj.2.1 h))
  rw [map_sub, map_sum, sub_eq_zero] at he
  simpa only [map_smul, smul_eq_mul, mul_comm] using he.symm

theorem exists_bottom_of_frame (hj : J ∈ Y H) (hu : ∀ i, q (u i) = basisVector i)
    (hk : ∀ x, q x = 0 ↔ x ∈ J) (hM : ∀ j, M 0 j = aug H (u j)) (hd : M.det ≠ 0) :
    ∃ L : BottomMap H, Function.Surjective (wide H L) ∧
      (∀ x, wide H L x = 0 ↔ x ∈ J) ∧ ∀ x, wide H L x = M.mulVec (q x) := by
  let B := Matrix.of fun i : Fin (radicalDim H) ↦ fun j ↦ M i.succ j
  let L := B.toLin'.comp q
  have hw (x) : wide H L x = M.mulVec (q x) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [wide_zero, Matrix.mulVec, dotProduct]
      simp only [hM]
      exact (normalized_aug hj hu hk x).symm
    | succ i => rw [wide_succ]; rfl
  have hm := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hd)
  refine ⟨L, ?_, ?_, hw⟩
  · intro y
    obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hm y
    obtain ⟨x, rfl⟩ := normalized_surjective hu v
    exact ⟨x, hw x⟩
  · intro x
    rw [hw, ← hk, ← Matrix.mulVec_zero M, (Matrix.mulVec_injective_iff_isUnit.mpr hm).eq_iff, Matrix.mulVec_zero]

theorem exists_normalized_of_frame (hk : ∀ x, wide H L x = 0 ↔ x ∈ J)
    (hM : ∀ i j, M i j = wide H L (u j) i) (hd : M.det ≠ 0) :
    ∃ q : Trunc H →ₗ[ℂ] Vec (radicalDim H + 1), (∀ i, q (u i) = basisVector i) ∧
      (∀ x, q x = 0 ↔ x ∈ J) ∧ ∀ x, q x = M⁻¹.mulVec (wide H L x) := by
  let q := M⁻¹.toLin'.comp (wide H L)
  have hw (x) : q x = M⁻¹.mulVec (wide H L x) := rfl
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr hd
  refine ⟨q, ?_, ?_, hw⟩
  · intro i
    have hc : wide H L (u i) = M.mulVec (basisVector i) := by
      rw [basisVector, Matrix.mulVec_single_one]
      exact funext fun j ↦ (hM j i).symm
    rw [hw, hc, Matrix.mulVec_mulVec, M.nonsing_inv_mul hm, Matrix.one_mulVec]
  · intro x
    rw [hw, ← hk]
    constructor
    · intro h
      have he := congrArg M.mulVec h
      rwa [Matrix.mulVec_mulVec, M.mul_nonsing_inv hm, Matrix.one_mulVec, Matrix.mulVec_zero] at he
    · intro h
      rw [h, Matrix.mulVec_zero]

abbrev FrameIndex (H : HF) := QuotIndex H × Fin (radicalDim H)

def frame (u : Marks H) (r : FrameIndex H → ℂ) : Matrix (QuotIndex H) (QuotIndex H) ℂ :=
  Matrix.of (fun i j ↦ Fin.cons (α := fun _ ↦ ℂ) (aug H (u j)) (fun k ↦ r (j,k)) i)

def rows (u : Marks H) (L : BottomMap H) (i : FrameIndex H) := L (u i.1) i.2

def GoodFrame (u : Marks H) (L : BottomMap H) := (frame u (rows u L)).det ≠ 0

@[simp] theorem frame_zero (u : Marks H) (r : FrameIndex H → ℂ) (j : QuotIndex H) :
    frame u r 0 j = aug H (u j) := rfl

@[simp] theorem frame_succ (u : Marks H) (r : FrameIndex H → ℂ) (i : Fin (radicalDim H))
    (j : QuotIndex H) : frame u r i.succ j = r (j,i) := by simp [frame]

theorem frame_rows (u : Marks H) (L : BottomMap H) (i j : QuotIndex H) :
    frame u (rows u L) i j = wide H L (u j) i := rfl

theorem frame_mulVec (u : Marks H) (L : BottomMap H) (v : Vec (radicalDim H + 1)) :
    (frame u (rows u L)).mulVec v = wide H L (∑ i, v i • u i) := by
  funext i
  rw [Matrix.mulVec, dotProduct, map_sum]
  simp only [frame_rows, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem goodFrame_surjective (h : GoodFrame u L) : Function.Surjective (wide H L) := by
  have hu : IsUnit (frame u (rows u L)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  intro v
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
  exact ⟨_, (frame_mulVec u L x).symm.trans hx⟩

theorem exists_goodFrame (h : Function.Surjective (wide H L)) :
    ∃ w : QuotIndex H → Word H, GoodFrame (wordValue H ∘ w) L := by
  obtain ⟨w, hw⟩ := exists_word_basis L h
  let u := wordValue H ∘ w
  let M := frame u (rows u L)
  have he : (Pi.basisFun ℂ (QuotIndex H)).constr ℂ (fun i ↦ wide H L (wordValue H (w i))) =
      M.toLin' := by
    apply (Pi.basisFun ℂ (QuotIndex H)).ext
    intro i
    rw [Basis.constr_basis, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  rw [he] at hw
  have hu : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp hw.surjective
  exact ⟨w, isUnit_iff_ne_zero.mp ((M.isUnit_iff_isUnit_det).mp hu)⟩

theorem exists_frame_chart (hg : GoodFrame u L) (hk : ∀ x, wide H L x = 0 ↔ x ∈ J) :
    ∃ q : Trunc H →ₗ[ℂ] Vec (radicalDim H+1), (∀ i, q (u i) = basisVector i) ∧
      (∀ a, q a = 0 ↔ a ∈ J) := by
  obtain ⟨q, hq, hk, _⟩ := exists_normalized_of_frame hk (frame_rows u L) hg
  exact ⟨q, hq, hk⟩

theorem exists_chart_frame (hj : J ∈ Y H) (hq : ∀ i, q (u i) = basisVector i)
    (hk : ∀ a, q a = 0 ↔ a ∈ J) (r : FrameIndex H → ℂ) (hr : (frame u r).det ≠ 0) :
    ∃ L : BottomMap H, rows u L = r ∧ ∀ x, wide H L x = 0 ↔ x ∈ J := by
  obtain ⟨L, _, hl, hw⟩ := exists_bottom_of_frame hj hq hk (frame_zero u r) hr
  refine ⟨L, ?_, hl⟩
  funext ⟨j, i⟩
  change L (u j) i = r (j,i)
  rw [← wide_succ, hw, hq, basisVector, Matrix.mulVec_single_one]
  exact frame_succ u r i j

theorem exists_frame (hj : J ∈ Y H) (hq : ∀ i, q (u i) = basisVector i)
    (hk : ∀ a, q a = 0 ↔ a ∈ J) : ∃ r, (frame u r).det ≠ 0 := by
  obtain ⟨k, hk'⟩ : ∃ i, aug H (u i) ≠ 0 := by
    by_contra! h
    have he := normalized_aug hj hq hk 1
    simp [h] at he
  let r : FrameIndex H → ℂ := fun p ↦ if p.1 = k.succAbove p.2 then 1 else 0
  refine ⟨r, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp ?_))⟩
  intro v w hv
  have he (i : QuotIndex H) (hi : i ≠ k) : v i = w i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa [Matrix.mulVec, dotProduct, r] using congrFun hv j.succ
  funext i
  by_cases hi : i = k
  · subst i
    have h0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, frame_zero] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun i ↦ aug H (u i) * w i) (Finset.mem_univ k)] at h0
    have hs : (∑ i ∈ Finset.univ.erase k, aug H (u i) * v i) =
        ∑ i ∈ Finset.univ.erase k, aug H (u i) * w i :=
      Finset.sum_congr rfl fun j hj ↦ by rw [he j (Finset.mem_erase.mp hj).1]
    rw [hs] at h0
    exact mul_left_cancel₀ hk' (add_right_cancel h0)
  · exact he _ hi

theorem wide_eq_frame (hq : ∀ i, q (u i) = basisVector i) (hk : ∀ a, q a = 0 ↔ a ∈ J)
    (hl : ∀ x, wide H L x = 0 ↔ x ∈ J) (x : Trunc H) :
    wide H L x = (frame u (rows u L)).mulVec (q x) := by
  rw [frame_mulVec, ← sub_eq_zero, ← map_sub, hl, ← hk, map_sub, sub_eq_zero, map_sum]
  funext i
  simp [hq, Finset.sum_apply, basisVector, Pi.single_apply]

theorem chart_eq_frame (hq : ∀ i, q (u i) = basisVector i) (hk : ∀ a, q a = 0 ↔ a ∈ J)
    (hl : ∀ x, wide H L x = 0 ↔ x ∈ J) (hg : GoodFrame u L) (x : Trunc H) :
    q x = ((frame u (rows u L))⁻¹).mulVec (wide H L x) := by
  rw [wide_eq_frame hq hk hl, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), Matrix.one_mulVec]

theorem law_eq_frame {β : Law (radicalDim H)} (hg : GoodFrame u L) (hc : Compatible H β L)
    (i j k : Fin (radicalDim H)) :
    lawCoordinates β (i,j,k) = ∑ l, ∑ m,
      ((frame u (rows u L))⁻¹ l i.succ * (frame u (rows u L))⁻¹ m j.succ) * L (u l * u m) k := by
  let M := frame u (rows u L)
  let R := fun t : Fin (radicalDim H) ↦ ∑ l, M⁻¹ l t.succ • u l
  have hw (t) : wide H L (R t) = basisVector t.succ := by
    refine (frame_mulVec u L ((M⁻¹).col t.succ)).symm.trans ?_
    change M.mulVec ((M⁻¹).col t.succ) = _
    rw [← Matrix.mulVec_single_one]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      Matrix.one_mulVec]
    rfl
  have hr (t) : R t ∈ plusIdeal H := by
    rw [← aug_zero_iff, ← wide_zero H L, hw]
    simp [basisVector, Pi.single_apply]
  have hl (t) : L (R t) = basisVector t := by
    funext l
    rw [← wide_succ, hw]
    simp [basisVector, Pi.single_apply]
  change β (basisVector i) (basisVector j) k = _
  rw [← hl i, ← hl j, ← hc _ (hr _) _ (hr _)]
  simp only [R, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

end HilbertModality
