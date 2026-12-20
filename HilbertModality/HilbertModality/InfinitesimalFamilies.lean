import HilbertModality.FieldVelocities

/-! A finite-fibre test using the Leibniz rule and constructibility. -/
noncomputable section
namespace HilbertModality.Infinitesimal
open Module Fibers Rows
variable {H : HF} {ι κ : Type} {r d : ℕ}

theorem generic {S : Set (Empty ⊕ Unit → ℂ)} (h : ConstructibleSet S) :
    ∃ F : Set ℂ, F.Finite ∧ ∀ x ∉ F, ∀ y ∉ F,
      ((fun _ ↦ x) ∈ S ↔ (fun _ ↦ y) ∈ S) := by
  apply h.induction_on (P := fun U ↦ ∃ F : Set ℂ, F.Finite ∧ ∀ x ∉ F, ∀ y ∉ F,
    ((fun _ ↦ x) ∈ U ↔ (fun _ ↦ y) ∈ U))
  · intro f
    obtain ⟨p,hp⟩ := Line.polynomial f
    let z : Empty → ℂ := 0
    have he (x : ℂ) : Line.join z x = fun _ ↦ x := by
      funext i
      rcases i with i|i
      · cases i
      rfl
    by_cases hu : Line.specialize p z = 0
    · refine ⟨∅,Set.finite_empty,?_⟩
      intro x _ y _
      simp only [Set.mem_setOf_eq,← he,hp,hu,Polynomial.eval_zero]
    refine ⟨_,Polynomial.finite_setOf_isRoot hu,?_⟩
    intro x hx y hy
    simp only [Set.mem_setOf_eq,Polynomial.IsRoot] at hx hy
    simp only [Set.mem_setOf_eq,← he,hp,hx,hy]
  · exact ⟨∅,Set.finite_empty,fun _ _ _ _ ↦ Iff.rfl⟩
  · rintro _ _ ⟨F,hF,h⟩ ⟨G,hG,k⟩
    exact ⟨_,hF.union hG,fun x hx y hy ↦
      and_congr (h x (fun a ↦ hx (.inl a)) y (fun a ↦ hy (.inl a)))
        (k x (fun a ↦ hx (.inr a)) y (fun a ↦ hy (.inr a)))⟩
  · rintro _ _ ⟨F,hF,h⟩ ⟨G,hG,k⟩
    exact ⟨_,hF.union hG,fun x hx y hy ↦
      or_congr (h x (fun a ↦ hx (.inl a)) y (fun a ↦ hy (.inl a)))
        (k x (fun a ↦ hx (.inr a)) y (fun a ↦ hy (.inr a)))⟩
  rintro _ ⟨F,hF,h⟩
  exact ⟨_,hF,fun x hx y hy ↦ not_congr (h x hx y hy)⟩

theorem finite [Fintype ι] {U : Set (ι → ℂ)} (hu : ConstructibleSet U)
    {N : Set ℂ} (hn : N.Countable) (h : ∀ x ∈ U, ∀ i, x i ∈ N) : U.Finite := by
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  suffices he : ∀ i : ι, ((fun x ↦ x i) '' U).Finite from
    (Set.Finite.pi' he).subset fun x hx i ↦ ⟨x,hx,rfl⟩
  intro i
  let f := fun x : ι → ℂ ↦ fun _ : Empty ⊕ Unit ↦ x i
  obtain ⟨F,hF,hf⟩ := generic (hu.image (f := f) (fun _ ↦ PolyOn.coord id i))
  apply hF.subset
  rintro _ ⟨x,hx,rfl⟩
  by_contra he
  apply Set.not_countable_univ (α := ℂ)
  refine (hF.countable.union hn).mono ?_
  intro y _
  by_cases hy : y ∈ F
  · exact .inl hy
  obtain ⟨z,hz,hz'⟩ := (hf _ he y hy).mp ⟨x,hx,rfl⟩
  exact Or.inr ((show z i = y from congrFun hz' (.inr ())) ▸ h _ hz i)

theorem finite_of_static [Fintype ι] [Countable κ] {U : Set (ι → ℂ)}
    (hu : ConstructibleSet U) (t : κ → ℂ)
    (h : ∀ x ∈ U, ∀ D : ℂ →+ ℂ, Leibniz D → (∀ i, D (t i) = 0) → ∀ i, D (x i) = 0) :
    U.Finite := by
  obtain ⟨N,hn,hs⟩ := separate t
  apply finite hu hn
  intro x hx i
  by_contra hne
  obtain ⟨D,hD,ht,hi⟩ := hs _ hne
  exact one_ne_zero (hi.symm.trans (h x hx D hD ht i))

section
variable {D : ℂ →+ ℂ} {β γ : Law d}

structure Velocity (β : Law d) (D : ℂ →+ ℂ) where
  op : Vec d →+ Vec d
  scalar : ∀ a x, op (a • x) = D a • x + a • op x
  product : ∀ x y, op (β x y) = β (op x) y + β x (op y)

def act (D : ℂ →+ ℂ) (d : ℕ) : Vec d →+ Vec d where
  toFun x i := D (x i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem expand (β : Law d) (x y : Vec d) (k : Fin d) :
    β x y k = ∑ i, x i * ∑ j, y j * lawCoordinates β (i,j,k) := by
  have he (w : Vec d) : ∑ j, w j • basisVector j = w := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr w
  conv_lhs => rw [← he x,← he y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lawCoordinates,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

def basic (hD : Leibniz D) (he : ∀ j, D (lawCoordinates β j) = 0) :
    Velocity β D where
  op := act D d
  scalar a x := funext fun i ↦ hD a (x i)
  product x y := by
    funext k
    change D (β x y k) = β (act D d x) y k + β x (act D d y) k
    unfold Leibniz at hD
    simp only [expand,map_sum,hD,he,mul_zero,add_zero,Finset.sum_add_distrib]
    rfl

def Velocity.pull (g : Vec d ≃ₗ[ℂ] Vec d) (h : ∀ x y, g (β x y) = γ (g x) (g y))
    (v : Velocity γ D) : Velocity β D where
  op := g.symm.toAddMonoidHom.comp (v.op.comp g.toAddMonoidHom)
  scalar a x := by
    change g.symm (v.op (g (a • x))) = D a • x + a • g.symm (v.op (g x))
    rw [map_smul,v.scalar,map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply]
  product x y := by
    apply g.injective
    simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe,map_add,h,
      LinearEquiv.apply_symm_apply,v.product]

end

variable [Fintype ι] {R : (ι → ℂ) → System} {P : Set (ι → ℂ)}

/-- If every infinitesimal isomorphism fixes all parameters, the fibres over
isomorphism classes are finite. -/
theorem lower (hp : ConstructibleSet P) (hv : ∀ x ∈ P, Valid H (R x))
    (h : Vary H P R) (hd : natDim r ≤ affineDim P)
    (hs : ∀ x ∈ P, ∀ B : Model H (R x), ∀ D : ℂ →+ ℂ, Leibniz D →
      Velocity B.law D → ∀ i, D (x i) = 0) : ModalityAtLeast H r := by
  refine countRows (k := 0) hp hv h hd ?_
  intro y _ C
  let j : Empty → ℕ := 0
  let L : Empty → Space H →ₗ[ℂ] ℂ := 0
  let F := Motion.fiber P R C j L
  let g := fun x : ι → ℂ ↦ Sum.elim (0 : Empty → ℂ) x
  have hg : ConstructibleSet (F 0) := by
    apply (Motion.graph_def hp hv h C j L).preimage (f := g)
    rintro (a|a)
    · cases a
    exact PolyOn.coord id a
  refine ⟨F 0,affineDim_le_zero_of_finite ?_,fun x hx B u ↦
    ⟨hx,B,u,fun a ↦ a.elim⟩⟩
  apply finite_of_static hg (lawCoordinates C.law)
  rintro x ⟨hx,B,u,_⟩ D hD he
  exact hs _ hx B D hD ((basic hD he).pull u.g u.mult)
end HilbertModality.Infinitesimal
