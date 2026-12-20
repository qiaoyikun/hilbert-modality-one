import HilbertModality.Statements

/-!
# Isomorphisms and changes of radical coordinates

An algebra equivalence restricts to an equivalence of the maximal ideals.
Conversely a multiplicative change of radical coordinates extends linearly by
fixing the complex scalars, because the canonical map to the residue field is bijective.
-/

noncomputable section

namespace HilbertModality

variable {d : ℕ} {A B : LocalModel} {β γ : Law d}

private lemma mem_range_iff_maximal {f : Vec d →ₗ[ℂ] A.carrier}
    (hr : LinearMap.range f = powerSpace A 1) (x : A.carrier) :
    x ∈ LinearMap.range f ↔ x ∈ IsLocalRing.maximalIdeal A.carrier := by
  rw [hr, powerSpace, pow_one]
  rfl

private lemma map_range_of_algEquiv (e : A.carrier ≃ₐ[ℂ] B.carrier)
    {f : Vec d →ₗ[ℂ] A.carrier} {g : Vec d →ₗ[ℂ] B.carrier}
    (hf : LinearMap.range f = powerSpace A 1) (hg : LinearMap.range g = powerSpace B 1) :
    (LinearMap.range f).map e.toLinearEquiv.toLinearMap = LinearMap.range g := by
  ext y
  rw [Submodule.mem_map, mem_range_iff_maximal hg]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : ¬ IsUnit x := (mem_range_iff_maximal hf x).mp hx
    change ¬ IsUnit (e x)
    intro hx'
    exact h (by simpa using hx'.map e.symm)
  · intro hy
    refine ⟨e.symm y, (mem_range_iff_maximal hf _).mpr ?_, e.apply_symm_apply _⟩
    change ¬ IsUnit (e.symm y)
    change ¬ IsUnit y at hy
    intro hx
    exact hy (by simpa using hx.map e)

private lemma lawOrbit_of_isomorphic (ha : ModelsLaw A β) (hb : ModelsLaw B γ)
    (h : Isomorphic A B) : γ ∈ lawOrbit β := by
  obtain ⟨f, hfi, hfr, hfm⟩ := ha
  obtain ⟨g, hgi, hgr, hgm⟩ := hb
  obtain ⟨e⟩ := h
  let t := e.toLinearEquiv.ofSubmodules _ _ (map_range_of_algEquiv e hfr hgr)
  let l := (LinearEquiv.ofInjective f hfi).trans t
  let k := LinearEquiv.ofInjective g hgi
  let u := l.trans k.symm
  have hu (x : Vec d) : g (u x) = e (f x) := by
    exact congrArg Subtype.val (k.apply_symm_apply (l x))
  refine ⟨u, fun x y ↦ hgi ?_⟩
  rw [hu, hgm, hu, hu, hfm, map_mul]

private lemma split_bijective (f : Vec d →ₗ[ℂ] A.carrier) (hi : Function.Injective f)
    (hr : LinearMap.range f = powerSpace A 1) :
    Function.Bijective ((Algebra.linearMap ℂ A.carrier).coprod f) := by
  let π := IsLocalRing.residue A.carrier
  have hf (u : Vec d) : π (f u) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_range_iff_maximal hr _).mp ⟨u, rfl⟩)
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    change algebraMap ℂ A.carrier a + f x = algebraMap ℂ A.carrier b + f y at h
    have hab := congrArg π h
    rw [map_add, map_add, hf, hf, add_zero, add_zero] at hab
    have : a = b := A.residue.injective hab
    subst b
    exact Prod.ext rfl (hi (add_left_cancel h))
  · intro y
    obtain ⟨a, ha⟩ := A.residue.surjective (π y)
    change π (algebraMap ℂ A.carrier a) = π y at ha
    have hy : y - algebraMap ℂ A.carrier a ∈ LinearMap.range f := by
      rw [mem_range_iff_maximal hr, ← IsLocalRing.residue_eq_zero_iff]
      change π (y - algebraMap ℂ A.carrier a) = 0
      rw [map_sub, ha, sub_self]
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    refine ⟨(a, x), ?_⟩
    change algebraMap ℂ A.carrier a + f x = y
    rw [hx, add_sub_cancel]

private lemma split_mul {f : Vec d →ₗ[ℂ] A.carrier}
    (hm : ∀ x y, f (β x y) = f x * f y) (a b : ℂ) (x y : Vec d) :
    algebraMap ℂ A.carrier (a * b) + f (a • y + b • x + β x y) =
      (algebraMap ℂ A.carrier a + f x) * (algebraMap ℂ A.carrier b + f y) := by
  rw [map_add, map_add, map_smul, map_smul, hm, map_mul, Algebra.smul_def, Algebra.smul_def,
    add_mul, mul_add, mul_add, mul_comm (f x) (algebraMap ℂ A.carrier b)]
  simp only [add_assoc]

private lemma isomorphic_same_law (ha : ModelsLaw A β) (hb : ModelsLaw B β) :
    Isomorphic A B := by
  obtain ⟨f, hfi, hfr, hfm⟩ := ha
  obtain ⟨g, hgi, hgr, hgm⟩ := hb
  let l := LinearEquiv.ofBijective _ (split_bijective f hfi hfr)
  let k := LinearEquiv.ofBijective _ (split_bijective g hgi hgr)
  let e := l.symm.trans k
  have he (a : ℂ) (x : Vec d) :
      e (algebraMap ℂ A.carrier a + f x) = algebraMap ℂ B.carrier a + g x :=
    congrArg k (l.symm_apply_apply (a, x))
  refine ⟨AlgEquiv.ofLinearEquiv e ?_ ?_⟩
  · simpa using he 1 0
  · intro a b
    obtain ⟨⟨s, x⟩, rfl⟩ := l.surjective a
    obtain ⟨⟨t, y⟩, rfl⟩ := l.surjective b
    change e ((algebraMap ℂ A.carrier s + f x) * (algebraMap ℂ A.carrier t + f y)) =
      e (algebraMap ℂ A.carrier s + f x) * e (algebraMap ℂ A.carrier t + f y)
    rw [← split_mul hfm, he, he, he, split_mul hgm]

/-- Restriction to the radical detects and reflects unmarked algebra isomorphisms. -/
theorem isomorphic_iff_lawOrbit (ha : ModelsLaw A β) (hb : ModelsLaw B γ) :
    Isomorphic A B ↔ γ ∈ lawOrbit β := by
  refine ⟨lawOrbit_of_isomorphic ha hb, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨g, hi, hr, hm⟩ := hb
  apply isomorphic_same_law ha
  refine ⟨g.comp u.toLinearMap, hi.comp u.injective, ?_, ?_⟩
  · have hu' : LinearMap.range u.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr u.surjective
    rw [LinearMap.range_comp, hu', Submodule.map_top, hr]
  · intro x y
    change g (u (β x y)) = g (u x) * g (u y)
    rw [hu, hm]

end HilbertModality
