import HilbertModality.LawComparison

/-! Realizations and finiteness for the field and the square-zero families. -/

noncomputable section
namespace HilbertModality

private theorem singleton_law {H : HF} (h : X H = {0}) :
    Realizable H ∧ FinitelyManyClasses H := by
  rw [realizable_iff_nonempty_X, finitelyManyClasses_iff_finiteLawOrbits]
  have h0 : 0 ∈ X H := by simp [h]
  refine ⟨⟨0, h0⟩, {0}, Set.finite_singleton _, h.ge, ?_⟩
  intro β hβ
  exact ⟨β, h.le hβ, lawOrbit_refl β⟩

theorem X_field : X [1] = {0} := by
  apply Set.Subset.antisymm
  · intro β _
    apply Set.mem_singleton_iff.mpr
    exact LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ Fin.elim0 i
  · apply Set.singleton_subset_iff.mpr
    refine ⟨rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, ?_⟩
    · change (⊤ : Submodule ℂ (Vec 0)) = ⊥
      rw [← Submodule.finrank_eq_zero]
      simp [Vec]
    · intro t ht
      have ht' : t = 0 := Nat.eq_zero_of_le_zero ht
      subst t
      simp [powerFromOne, Vec, radicalDim]

theorem field_realizable_finite : Realizable [1] ∧ FinitelyManyClasses [1] :=
  singleton_law X_field

theorem X_squareZero {n : ℕ} (hn : 1 ≤ n) : X [1,n] = {0} := by
  apply Set.Subset.antisymm
  · intro β hβ
    have hz : powerFromOne β 1 = ⊥ := hβ.2.2.2.1
    apply Set.mem_singleton_iff.mpr
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have hx : β x y ∈ powerFromOne β 1 := by
      rw [powerFromOne]
      exact Submodule.subset_span ⟨x, y, Submodule.mem_top, rfl⟩
    rw [hz] at hx
    exact hx
  · apply Set.singleton_subset_iff.mpr
    have hz : powerFromOne (0 : Law (radicalDim [1,n])) 1 = ⊥ := by
      rw [powerFromOne, eq_bot_iff]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, _, _, rfl⟩
      exact Submodule.zero_mem _
    refine ⟨by simpa [wellFormed] using hn, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hz, ?_⟩
    intro t ht
    change t ≤ 1 at ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · simp [powerFromOne, Vec, radicalDim]
    · rw [hz]
      simp

theorem squareZero_realizable_finite {n : ℕ} (hn : 1 ≤ n) :
    Realizable [1,n] ∧ FinitelyManyClasses [1,n] :=
  singleton_law (X_squareZero hn)

/-- A single square can generate the entire last layer. -/
theorem oneOutput_realizable {n : ℕ} (hn : 1 ≤ n) : Realizable [1,n,1] := by
  let z : Vec (n + 1) := basisVector (Fin.last n)
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.ne_of_val_ne (by
    simp only [Fin.val_zero, Fin.val_last]
    omega)
  have hz : z 0 = 0 := by simp [z, basisVector, Pi.single_apply, hne]
  have hzn : z ≠ 0 := by
    intro h
    have h' := congrFun h (Fin.last n)
    simp [z, basisVector] at h'
  let β : Law (n + 1) := LinearMap.mk₂ ℂ (fun u v ↦ (u 0 * v 0) • z)
    (by intros; simp [add_mul, add_smul])
    (by intros; simp [mul_assoc, mul_smul])
    (by intros; simp [mul_add, add_smul])
    (by intros; simp [mul_smul, mul_left_comm])
  have hb (u v : Vec (n + 1)) : β u v = (u 0 * v 0) • z := rfl
  have h1 : powerFromOne β 1 = Submodule.span ℂ {z} := by
    rw [powerFromOne]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, _, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨x 0 * y 0, rfl⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply Submodule.subset_span
      refine ⟨basisVector 0, basisVector 0, Submodule.mem_top, ?_⟩
      simp [hb, basisVector]
  have h2 : powerFromOne β 2 = ⊥ := by
    rw [powerFromOne, h1, eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [hb, hz]
  rw [realizable_iff_nonempty_X]
  refine ⟨β, by simpa [wellFormed] using hn, ?_, ?_, h2, ?_⟩
  · change ∀ u v : Vec (n + 1), β u v = β v u
    intro u v
    rw [hb, hb, mul_comm]
  · change ∀ u v w : Vec (n + 1), β (β u v) w = β u (β v w)
    intro u v w
    simp [hb, hz]
  · intro t ht
    change t ≤ 2 at ht
    change Module.finrank ℂ (powerFromOne β t) = _
    have hs : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hs with rfl | rfl | rfl
    · simp [powerFromOne, Vec]
    · rw [h1, finrank_span_singleton hzn]
      rfl
    · rw [h2]
      simp

end HilbertModality

