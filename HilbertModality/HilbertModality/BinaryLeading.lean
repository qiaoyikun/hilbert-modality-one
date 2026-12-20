import HilbertModality.BinaryPair

/-! Choose a direction x with m² = x m when both first layers have rank two. -/
noncomputable section
namespace HilbertModality.Binary
open Module
variable {A : LocalModel} {x y : A.carrier}

private theorem dependence (h : Gen A x y) (hd : layerRank A 2 = 2) :
    ∃ a b c : A.carrier, (IsUnit a ∨ IsUnit b ∨ IsUnit c) ∧
      a*x^2 + b*(x*y) + c*y^2 ∈ maximal A ^ 3 := by
  let U := powerSpace A 2
  let K := (powerSpace A 3).comap U.subtype
  let xx : U := ⟨x^2,by
    change x^2 ∈ maximal A ^ 2
    rw [pow_two,pow_two]; exact Ideal.mul_mem_mul h.left h.left⟩
  let xy : U := ⟨x*y,by
    change x*y ∈ maximal A ^ 2
    rw [pow_two]; exact Ideal.mul_mem_mul h.left h.right⟩
  let yy : U := ⟨y^2,by
    change y^2 ∈ maximal A ^ 2
    rw [pow_two,pow_two]; exact Ideal.mul_mem_mul h.right h.right⟩
  let f : Conics.V →ₗ[ℂ] U :=
    (LinearMap.fst ℂ ℂ Conics.W).smulRight xx +
    ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Conics.W)).smulRight xy +
    ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Conics.W)).smulRight yy
  have hn : ¬ ∀ v, K.mkQ (f v) = 0 → v = 0 := by
    intro hin
    have hi : Function.Injective (K.mkQ.comp f) :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hin)
    have hd' := LinearMap.finrank_le_finrank_of_injective hi
    rw [show finrank ℂ (U ⧸ K) = 2 from hd] at hd'
    simp [Conics.V,Conics.W,finrank_prod] at hd'
  push_neg at hn
  obtain ⟨⟨a,b,c⟩,he,hne⟩ := hn
  let φ := algebraMap ℂ A.carrier
  refine ⟨φ a,φ b,φ c,?_,?_⟩
  · have u (s : ℂ) (hs : s ≠ 0) := (isUnit_iff_ne_zero.mpr hs).map φ
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact .inr (.inr (u c (by intro hc;exact hne (by simp [ha,hb,hc,Prod.ext_iff]))))
      · exact .inr (.inl (u b hb))
    · exact .inl (u a ha)
  · have hz : f (a,b,c) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp he
    change a • (x^2) + b • (x*y) + c • (y^2) ∈ maximal A ^ 3 at hz
    simp only [Algebra.smul_def] at hz
    exact hz

private theorem cancel_unit {I : Ideal A.carrier} {a b : A.carrier}
    (ha : IsUnit a) (h : a*b ∈ I) : b ∈ I := by
  obtain ⟨t,ht⟩ := ha.exists_right_inv
  have he := Ideal.mul_mem_left I t h
  rwa [← mul_assoc,mul_comm t a,ht,one_mul] at he

def leading (A : LocalModel) (x : A.carrier) :=
  Ideal.span ({x} : Set A.carrier) * maximal A ⊔ maximal A ^ 3

private theorem mul_in (x : A.carrier) {z} (hz : z ∈ maximal A) :
    x*z ∈ leading A x :=
  (show Ideal.span {x} * maximal A ≤ leading A x from le_sup_left)
    (Ideal.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩)

private theorem leading_coeff (h : Gen A x y) {a b c : A.carrier} (hc : IsUnit c)
    (he : a*x^2+b*(x*y)+c*y^2 ∈ maximal A ^ 3) : y^2 ∈ leading A x := by
  have hr : a*x^2+b*(x*y)+c*y^2 ∈ leading A x :=
    (show maximal A ^ 3 ≤ leading A x from le_sup_right) he
  have ht : a*x^2+b*(x*y) ∈ leading A x := by
    rw [pow_two]
    exact (leading A x).add_mem (Ideal.mul_mem_left _ _ (mul_in x h.left))
      (Ideal.mul_mem_left _ _ (mul_in x h.right))
  exact cancel_unit (A := A) hc (by simpa using (leading A x).sub_mem hr ht)

private theorem orient (h : Gen A x y) (hd : layerRank A 2 = 2) :
    ∃ x y, Gen A x y ∧ y^2 ∈ leading A x := by
  obtain ⟨a,b,c,hu,he⟩ := dependence h hd
  by_cases hc : IsUnit c
  · exact ⟨x,y,h,leading_coeff h hc he⟩
  by_cases ha : IsUnit a
  · refine ⟨y,x,h.swap,leading_coeff h.swap (a := c) (b := b) ha ?_⟩
    rwa [show c*y^2 + b*(y*x) + a*x^2 = a*x^2 + b*(x*y) + c*y^2 by ring]
  have hb := (hu.resolve_left ha).resolve_right hc
  have hz : IsUnit (a+b+c) := by
    apply unit_of_close (A := A) hb
    rw [show b-(a+b+c) = -(a+c) by ring]
    exact (maximal A).neg_mem ((maximal A).add_mem ha hc)
  have hh : Gen A (x-y) y := by simpa using (h.swap.shear 1).swap
  refine ⟨_,_,hh,leading_coeff hh (a := a) (b := 2*a+b) hz ?_⟩
  rwa [show a*(x-y)^2+(2*a+b)*((x-y)*y)+(a+b+c)*y^2 =
    a*x^2+b*(x*y)+c*y^2 by ring]

private theorem lift_square (h : Gen A x y) (hy : y^2 ∈ leading A x)
    {e : ℕ} (hn : maximal A ^ (e+1) = ⊥) :
    ∃ p ∈ maximal A, x*p = y^2 := by
  let M := maximal A
  let J := Ideal.span {x} * M
  have h2 : M ^ 2 ≤ J ⊔ M ^ 3 := by
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro u hu v hv
    obtain ⟨a,b,rfl⟩ := h.write _ hu
    obtain ⟨c,d,rfl⟩ := h.write _ hv
    rw [show (a*x+b*y)*(c*x+d*y) = a*(x*(c*x+d*y)) + (b*c)*(x*y) + (b*d)*y^2 by ring]
    exact (leading A x).add_mem ((leading A x).add_mem
      (Ideal.mul_mem_left _ _ (mul_in x hv))
      (Ideal.mul_mem_left _ _ (mul_in x h.right))) (Ideal.mul_mem_left _ _ hy)
  have hi (i : ℕ) : M ^ 2 ≤ J ⊔ M ^ (i+2) := by
    induction i with
    | zero => exact le_sup_right
    | succ i ih =>
      refine h2.trans (sup_le le_sup_left ?_)
      rw [show M ^ 3 = M * M ^ 2 from pow_succ' M 2]
      refine (Ideal.mul_mono le_rfl ih).trans ?_
      rw [Ideal.mul_sup,← pow_succ']
      exact sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right
  have hl := hi e
  rw [show M ^ (e+2) = ⊥ from eq_bot_iff.mpr
    ((Ideal.pow_le_pow_right (Nat.le_succ (e+1))).trans hn.le),sup_bot_eq] at hl
  apply Ideal.mem_span_singleton_mul.mp (hl ?_)
  rw [pow_two,pow_two]
  exact Ideal.mul_mem_mul h.right h.right

theorem initial {L : HF} (ha : HasHilbert A (1::2::2::L)) :
    ∃ x y, Gen A x y ∧ ∃ p ∈ maximal A, x*p = y^2 := by
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨u,v,hg,hy⟩ := orient h (ha.2.2.2 2)
  exact ⟨_,_,hg,lift_square hg hy ha.2.2.1⟩

end HilbertModality.Binary
