import HilbertModality.Statements

/-! Comparing ordinary powers, quotient layers and the ranks of iterated products. -/
noncomputable section

namespace HilbertModality

open Module

theorem drop_sum_eq (H : HF) (i : ℕ) :
    (H.drop i).sum = coeff H i + (H.drop (i + 1)).sum := by
  by_cases hi : i < H.length
  · rw [List.drop_eq_getElem_cons hi, List.sum_cons]
    simp [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · have hi' := Nat.le_of_not_lt hi
    simp [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi',
      List.drop_eq_nil_of_le hi', List.drop_eq_nil_of_le (hi'.trans (Nat.le_succ i))]

theorem powerSpace_bot_iff (A : LocalModel) (i : ℕ) :
    powerSpace A i = ⊥ ↔ maximal A ^ i = ⊥ := by
  simp only [eq_bot_iff, SetLike.le_def]
  rfl

theorem layerRank_add (A : LocalModel) (i : ℕ) :
    layerRank A i + finrank ℂ (powerSpace A (i + 1)) = finrank ℂ (powerSpace A i) := by
  have h : powerSpace A (i + 1) ≤ powerSpace A i :=
    fun _ hx ↦ Ideal.pow_le_pow_right (Nat.le_succ i) hx
  unfold layerRank
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem HasHilbert.power_rank {A : LocalModel} {H : HF} (ha : HasHilbert A H) (i : ℕ) :
    finrank ℂ (powerSpace A i) = (H.drop i).sum := by
  by_cases hi : lastDegree H + 1 ≤ i
  · have hz : maximal A ^ i = ⊥ :=
      eq_bot_iff.mpr ((Ideal.pow_le_pow_right hi).trans ha.2.2.1.le)
    have hl : H.length ≤ i := by unfold lastDegree at hi; omega
    rw [(powerSpace_bot_iff A i).mpr hz, List.drop_eq_nil_of_le hl]
    simp
  · rw [← layerRank_add, ha.2.2.2 i, ha.power_rank (i + 1), ← drop_sum_eq]
termination_by lastDegree H + 1 - i
decreasing_by omega

theorem layerRank_zero (A : LocalModel) : layerRank A 0 = 1 := by
  let m := maximal A
  let f := (Ideal.Quotient.mkₐ ℂ m).toLinearMap
  have hf : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ m)
  have hk : LinearMap.ker f = powerSpace A 1 := by
    ext a
    rw [LinearMap.mem_ker, powerSpace, pow_one]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hr : finrank ℂ (A.carrier ⧸ m) = 1 := by
    let g := Algebra.linearMap ℂ (A.carrier ⧸ m)
    have hg : Function.Bijective g := A.residue
    exact (LinearEquiv.ofBijective g hg).finrank_eq.symm.trans (finrank_self ℂ)
  have he := f.finrank_range_add_finrank_ker
  rw [hf, finrank_top, hr, hk] at he
  have ht : powerSpace A 0 = ⊤ := by simp [powerSpace, Ideal.one_eq_top]
  exact Nat.add_right_cancel ((layerRank_add A 0).trans
    ((congrArg (fun U : Submodule ℂ A.carrier ↦ finrank ℂ U) ht).trans
      ((finrank_top ℂ A.carrier).trans he.symm)))

theorem map_powerFromOne {d : ℕ} {β : Law d} {A : LocalModel}
    (f : Vec d →ₗ[ℂ] A.carrier) (hr : LinearMap.range f = powerSpace A 1)
    (hm : ∀ u v, f (β u v) = f u * f v) (t : ℕ) :
    (powerFromOne β t).map f = powerSpace A (t + 1) := by
  induction t with
  | zero => simpa [powerFromOne] using hr
  | succ t ih =>
    have hr' : LinearMap.range f = Submodule.restrictScalars ℂ (maximal A) := by
      simpa [powerSpace] using hr
    rw [powerFromOne, Submodule.map_span]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨x, y, hy, rfl⟩, rfl⟩
      rw [hm]
      have hx : f x ∈ Submodule.restrictScalars ℂ (maximal A) :=
        hr' ▸ LinearMap.mem_range_self f x
      have hy' : f y ∈ powerSpace A (t + 1) :=
        ih ▸ Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      change f x * f y ∈ maximal A ^ (t + 1 + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hx hy'
    · intro z hz
      change z ∈ maximal A ^ (t + 1 + 1) at hz
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on hz ?_ (fun _ _ ↦ Submodule.add_mem _)
      intro x hx y hy
      obtain ⟨u, rfl⟩ := show x ∈ LinearMap.range f by rw [hr']; exact hx
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp
        (show y ∈ (powerFromOne β t).map f by rw [ih]; exact hy)
      exact Submodule.subset_span ⟨β u v, ⟨u, v, hv, rfl⟩, hm u v⟩

theorem ModelsLaw.power_rank {d : ℕ} {β : Law d} {A : LocalModel}
    (hm : ModelsLaw A β) (t : ℕ) :
    finrank ℂ (powerFromOne β t) = finrank ℂ (powerSpace A (t + 1)) := by
  obtain ⟨f, hi, hr, hp⟩ := hm
  rw [← map_powerFromOne f hr hp t]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq

end HilbertModality
