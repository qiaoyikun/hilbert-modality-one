import HilbertModality.TernaryPencil

/-! Changing the basis of a relation pencil preserves its ideal. -/
noncomputable section
namespace HilbertModality.Conics
open Module MvPolynomial

/-- The ideal determined by a pair of polynomial coordinates is independent
of the basis of the two-dimensional target. -/
theorem span_coordinates {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (proj : Poly n →ₐ[ℂ] R) (F : Vec n → W) (h : W ≃ₗ[ℂ] W) (p t : Poly n)
    (he : ∀ v, (MvPolynomial.eval v p, MvPolynomial.eval v t) = h (F v)) :
    Ideal.span ({proj p,proj t} : Set R) = Ideal.span {z | ∃ (s : Poly n) (l : W →ₗ[ℂ] ℂ),
      proj s = z ∧ ∀ v, MvPolynomial.eval v s = l (F v)} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl | hz)
    · exact Ideal.subset_span ⟨p,(LinearMap.fst ℂ ℂ ℂ).comp h.toLinearMap,rfl,
        fun v ↦ congrArg Prod.fst (he v)⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Ideal.subset_span ⟨t,(LinearMap.snd ℂ ℂ ℂ).comp h.toLinearMap,rfl,
        fun v ↦ congrArg Prod.snd (he v)⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨s,l,rfl,hs⟩
    let L := l.comp h.symm.toLinearMap
    have hh : C (L (1,0)) * p + C (L (0,1)) * t = s := by
      apply MvPolynomial.funext
      intro v
      have hd (x y : ℂ) : L (x,y) = x * L (1,0) + y * L (0,1) := by
        rw [show (x,y) = x • ((1,0) : W) + y • ((0,1) : W) by simp [Prod.ext_iff],
          map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rw [map_add,map_mul,map_mul,eval_C,eval_C,mul_comm (L (1,0)),mul_comm (L (0,1)),
        ← hd,he,hs]
      simp [L]
    rw [← hh,map_add,map_mul,map_mul]
    exact Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩

/-- When the lengths differ by two, the kernel has two generators
in any prescribed ideal containing it. -/
theorem kernel_pair {H : HF} {A : LocalModel} (h : HasHilbert A H)
    (hr : finrank ℂ (Trunc H) = H.sum + 2) (f : Trunc H →ₐ[ℂ] A.carrier)
    (hf : Function.Surjective f) {I : Ideal (Trunc H)} (hk : RingHom.ker f ≤ I) :
    ∃ x ∈ I, ∃ y ∈ I, RingHom.ker f = Ideal.span {x,y} := by
  have ht := finiteDimensional_trunc H
  let K := LinearMap.ker f.toLinearMap
  have hd : finrank ℂ K = 2 := by
    have h' := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from hf),
      finrank_top,h.finrank_sum,hr] at h'
    exact Nat.add_left_cancel h'
  let e : W ≃ₗ[ℂ] K := LinearEquiv.ofFinrankEq _ _ (by rw [hd]; simp [W,finrank_prod])
  let x := e (1,0)
  let y := e (0,1)
  have hx : x.val ∈ RingHom.ker f := x.property
  have hy : y.val ∈ RingHom.ker f := y.property
  refine ⟨x.val,hk hx,y.val,hk hy,le_antisymm ?_ (Ideal.span_le.mpr ?_)⟩
  · intro z hz
    let u : K := ⟨z,hz⟩
    obtain ⟨⟨a,b⟩,he⟩ := e.surjective u
    have hr : a • x.val + b • y.val = z := by
      change (a • e (1,0) + b • e (0,1)).val = u.val
      rw [← map_smul,← map_smul,← map_add,
        show a • ((1,0) : W) + b • ((0,1) : W) = (a,b) by simp [Prod.ext_iff],he]
    rw [Algebra.smul_def,Algebra.smul_def] at hr
    exact Ideal.mem_span_pair.mpr ⟨_,_,hr⟩
  · exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)

abbrev H4 : HF := [1,3,4]
abbrev T4 := Trunc H4
def proj : Poly 3 →ₐ[ℂ] T4 := Ideal.Quotient.mkₐ ℂ (cutoff H4)

/-- Take all linear combinations of the two scalar coordinates of the model. -/
def relations (i : Code) : Ideal T4 :=
  Ideal.span {z | ∃ (p : Poly 3) (l : W →ₗ[ℂ] ℂ), proj p = z ∧
    ∀ v : Vec 3, MvPolynomial.eval v p = l (model i (coords v))}

theorem span_model {i : Code} (h : W ≃ₗ[ℂ] W) (p t : Poly 3)
    (he : ∀ v : Vec 3, (MvPolynomial.eval v p, MvPolynomial.eval v t) =
      h (model i (coords v))) :
    Ideal.span ({proj p,proj t} : Set T4) = relations i := by
  exact span_coordinates proj (fun v ↦ model i (coords v)) h p t he

theorem two_generators {A : LocalModel} (h : HasHilbert A H4)
    (f : T4 →ₐ[ℂ] A.carrier) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ plusIdeal H4 ^ 2) :
    ∃ x ∈ plusIdeal H4 ^ 2, ∃ y ∈ plusIdeal H4 ^ 2,
      RingHom.ker f = Ideal.span {x,y} := by
  refine kernel_pair h ?_ f hf hk
  change finrank ℂ (Trunc [1,3,4]) = _
  rw [trunc_rank_three 3 4 (by decide)]
  rfl

end HilbertModality.Conics
