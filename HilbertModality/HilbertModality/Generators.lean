import HilbertModality.Truncation

/-! Lifting generators through the nilpotent augmentation ideal. -/
noncomputable section
namespace HilbertModality

/-- Surjectivity onto the cotangent space suffices by successive approximation. -/
theorem surjective_of_range_mod_sq {T A : Type} [CommRing T] [Algebra ℂ T]
    [CommRing A] [Algebra ℂ A] (f : T →ₐ[ℂ] A) (M : Ideal A) {N : ℕ} (hn : M ^ N = ⊥)
    (hs : ∀ a : A, ∃ c : ℂ, a - algebraMap ℂ A c ∈ M)
    (hr : ∀ a ∈ M, ∃ b ∈ f.range, b ∈ M ∧ a - b ∈ M ^ 2) : Function.Surjective f := by
  have layer (i : ℕ) : ∀ a ∈ M ^ (i + 1), ∃ b ∈ f.range, b ∈ M ^ (i + 1) ∧
      a - b ∈ M ^ (i + 1 + 1) := by
    induction i with
    | zero => simpa only [Nat.zero_add, pow_one] using hr
    | succ i ih =>
      intro a ha
      rw [pow_succ'] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        obtain ⟨b, hb, hb', hxb⟩ := hr x hx
        obtain ⟨c, hc, hc', hyc⟩ := ih y hy
        refine ⟨b * c, f.range.mul_mem hb hc, ?_, ?_⟩
        · rw [pow_succ']
          exact Ideal.mul_mem_mul hb' hc'
        · rw [show x * y - b * c = x * (y - c) + (x - b) * c by
            rw [mul_sub, sub_mul, sub_add_sub_cancel]]
          apply Ideal.add_mem
          · rw [pow_succ']
            exact Ideal.mul_mem_mul hx hyc
          · rw [show i.succ + 1 + 1 = 2 + (i + 1) by omega, pow_add]
            exact Ideal.mul_mem_mul hxb hc'
      · rintro x y ⟨b, hb, hb', hxb⟩ ⟨c, hc, hc', hyc⟩
        refine ⟨b + c, f.range.add_mem hb hc, Ideal.add_mem _ hb' hc', ?_⟩
        rw [add_sub_add_comm]
        exact Ideal.add_mem _ hxb hyc
  intro a
  have approx (i : ℕ) : ∃ b ∈ f.range, a - b ∈ M ^ (i + 1) := by
    induction i with
    | zero =>
      obtain ⟨c, hc⟩ := hs a
      exact ⟨_, f.range.algebraMap_mem c, by simpa only [Nat.zero_add, pow_one] using hc⟩
    | succ i ih =>
      obtain ⟨b, hb, hd⟩ := ih
      obtain ⟨c, hc, _, hdc⟩ := layer i _ hd
      exact ⟨b + c, f.range.add_mem hb hc, by rw [← sub_sub]; exact hdc⟩
  obtain ⟨b, hb, hd⟩ := approx N
  have hz : a - b ∈ M ^ N := Ideal.pow_le_pow_right (Nat.le_succ N) hd
  rw [hn, Ideal.mem_bot, sub_eq_zero] at hz
  rw [hz]
  exact hb

/-- The images of the polynomial variables in the fixed truncation. -/
def truncVar (H : HF) (i : Fin (embDim H)) : Trunc H :=
  Ideal.Quotient.mk (cutoff H) (MvPolynomial.X i)

theorem truncVar_mem (H : HF) (i : Fin (embDim H)) : truncVar H i ∈ plusIdeal H :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)

theorem plusIdeal_eq_span (H : HF) : plusIdeal H = Ideal.span (Set.range (truncVar H)) := by
  rw [plusIdeal, variableIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

/-- Tuples in a nilpotent ideal define substitutions on the truncation. -/
theorem exists_trunc_hom {H : HF} {A : Type} [CommRing A] [Algebra ℂ A] (M : Ideal A)
    (hn : M ^ (lastDegree H + 1) = ⊥) (g : Fin (embDim H) → A) (hg : ∀ i, g i ∈ M) :
    ∃ f : Trunc H →ₐ[ℂ] A, Ideal.map f (plusIdeal H) ≤ M ∧
      ∀ i, f (truncVar H i) = g i := by
  let φ : Poly (embDim H) →ₐ[ℂ] A := MvPolynomial.aeval g
  have hφ (i : Fin (embDim H)) : φ (MvPolynomial.X i) = g i := MvPolynomial.aeval_X g i
  have hmap : Ideal.map φ (variableIdeal (embDim H)) ≤ M := by
    rw [variableIdeal, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hφ]
    exact hg i
  have hzero : Ideal.map φ (cutoff H) ≤ ⊥ := by
    rw [cutoff, Ideal.map_pow, ← hn]
    exact pow_le_pow_left' hmap _
  have hker (p) (hp : p ∈ cutoff H) : φ p = 0 :=
    hzero (Ideal.mem_map_of_mem φ hp)
  let f := Ideal.Quotient.liftₐ (cutoff H) φ hker
  have hv (i : Fin (embDim H)) : f (truncVar H i) = g i := hφ i
  refine ⟨f, ?_, hv⟩
  rw [plusIdeal_eq_span, Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [hv]
  exact hg i

end HilbertModality

