import HilbertModality.Statements

/-! A polynomial parametrization of each orbit, using pairs of inverse matrices. -/

noncomputable section
namespace HilbertModality
namespace OrbitCoordinates

open MvPolynomial

variable {d : ℕ}

private abbrev Entries (d : ℕ) := Bool × Fin d × Fin d

private def act (x : Entries d → ℂ) (b : Bool) : Vec d →ₗ[ℂ] Vec d where
  toFun u i := ∑ j, u j * x (b, j, i)
  map_add' u v := by
    funext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

private theorem act_apply (x : Entries d → ℂ) (b : Bool) (u : Vec d) (i : Fin d) :
    act x b u i = ∑ j, u j * x (b, j, i) := rfl

private theorem sum_basis (u : Vec d) : ∑ j, u j • basisVector j = u := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
    (Pi.basisFun ℂ (Fin d)).sum_repr u

private theorem linear_expand (g : Vec d →ₗ[ℂ] Vec d) (u : Vec d) (i : Fin d) :
    ∑ j, u j * g (basisVector j) i = g u i := by
  calc
    _ = g (∑ j, u j • basisVector j) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by rw [sum_basis]

private def applyPoly (b : Bool) (u : Fin d → MvPolynomial (Entries d) ℂ) (i : Fin d) :=
  ∑ j, u j * MvPolynomial.X (b, j, i)

private theorem eval_applyPoly (x : Entries d → ℂ) (b : Bool)
    (u : Fin d → MvPolynomial (Entries d) ℂ) (i : Fin d) :
    eval x (applyPoly b u i) = act x b (fun j ↦ eval x (u j)) i := by
  simp only [act_apply, applyPoly, eval_sum, map_mul, eval_X]

private def domain (d : ℕ) : Set (Entries d → ℂ) :=
  {x | ∀ b : Bool, ∀ u, act x b (act x (!b) u) = u}

private theorem domain_algebraic (d : ℕ) : AlgebraicSet (domain d) := by
  apply Set.Subset.antisymm
  · intro x hx
    exact mem_zeroLocus_iff.mpr fun _ hp ↦ mem_vanishingIdeal_iff.mp hp x hx
  · intro x hx b u
    funext i
    let p : MvPolynomial (Entries d) ℂ :=
      applyPoly b (applyPoly (!b) (fun j ↦ C (u j))) i - C (u i)
    have hp : p ∈ vanishingIdeal (domain d) := by
      apply mem_vanishingIdeal_iff.mpr
      intro y hy
      simp only [p, map_sub, eval_applyPoly, eval_C]
      exact sub_eq_zero.mpr (congrFun (hy b u) i)
    have h := mem_zeroLocus_iff.mp hx p hp
    simpa only [p, map_sub, eval_applyPoly, eval_C, sub_eq_zero] using h

private def lawPoly (β : Law d) (u v : Fin d → MvPolynomial (Entries d) ℂ) (i : Fin d) :=
  ∑ j, u j * ∑ k, v k * C (β (basisVector j) (basisVector k) i)

private theorem eval_lawPoly (x : Entries d → ℂ) (β : Law d)
    (u v : Fin d → MvPolynomial (Entries d) ℂ) (i : Fin d) :
    eval x (lawPoly β u v i) =
      β (fun j ↦ eval x (u j)) (fun k ↦ eval x (v k)) i := by
  simp only [lawPoly, eval_sum, map_mul, eval_C]
  let w : Vec d := fun k ↦ eval x (v k)
  calc
    _ = ∑ j, eval x (u j) * β (basisVector j) w i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [linear_expand (β (basisVector j)) w]
    _ = _ := linear_expand (LinearMap.flip β w) (fun j ↦ eval x (u j)) i

private def transportPoly (β : Law d) : LawIndex d → MvPolynomial (Entries d) ℂ :=
  fun (i, j, k) ↦ applyPoly true
    (lawPoly β (applyPoly false (fun a ↦ C (basisVector i a)))
      (applyPoly false (fun a ↦ C (basisVector j a)))) k

private theorem eval_transport (β : Law d) (x : Entries d → ℂ) (i j k : Fin d) :
    eval x (transportPoly β (i,j,k)) =
      act x true (β (act x false (basisVector i)) (act x false (basisVector j))) k := by
  simp only [transportPoly, eval_applyPoly, eval_lawPoly, eval_C]

private def entries (g : Vec d ≃ₗ[ℂ] Vec d) : Entries d → ℂ :=
  fun (b,j,i) ↦ if b then g (basisVector j) i else g.symm (basisVector j) i

private theorem act_true (g : Vec d ≃ₗ[ℂ] Vec d) (u : Vec d) : act (entries g) true u = g u := by
  funext i
  exact linear_expand g.toLinearMap u i

private theorem act_false (g : Vec d ≃ₗ[ℂ] Vec d) (u : Vec d) :
    act (entries g) false u = g.symm u := by
  funext i
  exact linear_expand g.symm.toLinearMap u i

private theorem mem_domain (g : Vec d ≃ₗ[ℂ] Vec d) : entries g ∈ domain d := by
  intro b u
  cases b <;> simp [act_true, act_false]

end OrbitCoordinates

open OrbitCoordinates in
theorem lawCoordinates_injective {d : ℕ} : Function.Injective (lawCoordinates (d := d)) := by
  intro β γ he
  have hb (i j : Fin d) : β (basisVector i) (basisVector j) = γ (basisVector i) (basisVector j) :=
    funext fun k ↦ congrFun he (i, j, k)
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [← sum_basis u, ← sum_basis v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb]

open OrbitCoordinates in
/-- Inverse matrices are auxiliary affine coordinates, so no division is needed. -/
theorem orbit_polynomial {d : ℕ} (β : Law d) :
    ∃ (ι : Type) (_ : Fintype ι) (D : Set (ι → ℂ)) (f : LawIndex d → MvPolynomial ι ℂ),
      AlgebraicSet D ∧ lawCoordinates '' lawOrbit β =
        (fun x i ↦ MvPolynomial.eval x (f i)) '' D := by
  refine ⟨Entries d, inferInstance, domain d, transportPoly β, domain_algebraic d, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, ⟨g, hg⟩, rfl⟩
    refine ⟨entries g, mem_domain g, ?_⟩
    funext ⟨i, j, k⟩
    simp only [eval_transport, act_true, act_false, hg, LinearEquiv.apply_symm_apply, lawCoordinates]
  · rintro _ ⟨x, hx, rfl⟩
    let g : Vec d ≃ₗ[ℂ] Vec d := LinearEquiv.ofLinear (act x true) (act x false)
      (LinearMap.ext (hx true)) (LinearMap.ext (hx false))
    let γ : Law d := (g.arrowCongr (g.arrowCongr g)) β
    refine ⟨γ, ⟨g, ?_⟩, ?_⟩
    · intro u v
      simp [γ, LinearEquiv.arrowCongr_apply]
    · funext ⟨i, j, k⟩
      exact (eval_transport β x i j k).symm

end HilbertModality
