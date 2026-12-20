import HilbertModality.ClassParameters

/-! Dimension bounds from polynomial generators of defining ideals. -/
noncomputable section
namespace HilbertModality.Parametric
open Module Fibers
variable {H : HF} {ι κ σ : Type} {r : ℕ}

theorem existsLinear [Fintype ι] {F : Type} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {d : ℕ} (p : (ι → ℂ) → (F →ₗ[ℂ] Vec d) → Prop)
    (h : ∀ {τ : Type} [Fintype τ] (u : (τ → ℂ) → ι → ℂ)
      (B : (τ → ℂ) → F →ₗ[ℂ] Vec d), (∀ i, PolyOn id (fun z ↦ u z i)) →
      (∀ v i, PolyOn id (fun z ↦ B z v i)) → ConstructibleSet {z | p (u z) (B z)}) :
    ConstructibleSet {x | ∃ b, p x b} := by
  let n := finrank ℂ (F →ₗ[ℂ] Vec d)
  let e : Vec n ≃ₗ[ℂ] (F →ₗ[ℂ] Vec d) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec,n])
  let u := fun z : ι ⊕ Fin n → ℂ ↦ z ∘ Sum.inl
  let B := fun z : ι ⊕ Fin n → ℂ ↦ e (z ∘ Sum.inr)
  have hu (i) : PolyOn id (fun z ↦ u z i) := PolyOn.coord id (Sum.inl i : ι ⊕ Fin n)
  have hv (v : F) (j) : PolyOn id (fun z ↦ B z v j) := by
    let map : Vec n →ₗ[ℂ] Vec d := {
      toFun y := e y v
      map_add' x y := by simp
      map_smul' c x := by simp }
    exact PolyOn.linear_apply (u := fun z : ι ⊕ Fin n → ℂ ↦ z ∘ Sum.inr)
      (fun _ ↦ PolyOn.coord id _) map j
  convert (h u B hu hv).image (f := u) hu using 1
  ext x
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨y,rfl⟩ := e.surjective b
    exact ⟨Sum.elim x y,hb,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,hz⟩

def locus (P : (ι → ℂ) → κ → Trunc H) : Relation ι (Laws H) :=
  fun u ↦ {b | Accept H (P u) (lawOfCoordinates b)}

theorem SystemPoly.constructible [Fintype ι] {P : (ι → ℂ) → κ → Trunc H}
    (h : SystemPoly P) : ConstructibleSet (graph (locus P)) := by
  let S := ι ⊕ Laws H
  let p := fun z : S → ℂ ↦ z ∘ Sum.inl
  let β := fun z : S → ℂ ↦ lawOfCoordinates (z ∘ Sum.inr)
  have hx : ConstructibleSet {z | β z ∈ X H} := by
    have he := (constructible_X H).preimage (f := fun z : S → ℂ ↦ z ∘ Sum.inr)
      (fun _ ↦ PolyOn.coord id _)
    convert he using 1
    ext z
    constructor
    · intro hz;exact ⟨β z,hz,lawCoordinates_lawOfCoordinates _⟩
    rintro ⟨b,hb,hc⟩
    change lawOfCoordinates (z ∘ Sum.inr) ∈ X H
    dsimp only at hc
    rw [← hc,lawOfCoordinates_lawCoordinates]
    exact hb
  haveI := finiteDimensional_trunc H
  refine hx.inter (existsLinear (fun z L ↦ Compatible H (β z) L ∧
    Function.Surjective (wide H L) ∧ ∀ j, wide H L (P (p z) j) = 0) ?_)
  intro T _ u B hu hb
  have hl (i) : PolyOn id (fun z ↦ lawCoordinates (β (u z)) i) := by
    simp only [β,lawCoordinates_lawOfCoordinates]
    exact hu _
  have hw := widePoly hb
  refine (compatibleDef (β := β ∘ u) hb hl).constructible.inter
    ((surjDef (F := fun z ↦ wide H (B z)) hw).inter (AlgebraicSet.constructible ?_))
  apply algebraic_forall
  intro j
  exact algebraic_vec_eq (h (p ∘ u) (fun z ↦ wide H (B z)) (fun i ↦ hu _) hw j)
    (fun i ↦ PolyOn.const id _)

section
variable {P : κ → Trunc H} {β : Law (radicalDim H)}

def Proper (H : HF) (P : κ → Trunc H) :=
  ∃ L : BottomMap H, Function.Surjective (wide H L) ∧
    ∀ x, wide H L x = 0 ↔ x ∈ Ideal.span (Set.range P)

theorem Accept.presents (h : Accept H P β) (hp : Proper H P) :
    Presents H β (Ideal.span (Set.range P)) := by
  obtain ⟨hb,L,hc,hs,hr⟩ := h
  obtain ⟨J,hj,he⟩ := compatible_presents hb hc hs
  have ht : Ideal.span (Set.range P) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (he _).mp (hr i)
  haveI := finiteDimensional_trunc H
  obtain ⟨M,hm,hk⟩ := hp
  have hker : LinearMap.ker (wide H M) = LinearMap.ker (wide H L) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      exact (he _).mpr (ht ((hk x).mp hx))
    have hv := (wide H L).finrank_range_add_finrank_ker
    have hu := (wide H M).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs] at hv
    rw [LinearMap.range_eq_top.mpr hm] at hu
    exact Nat.add_left_cancel (hu.trans hv.symm)
  have eq : Ideal.span (Set.range P) = J := by
    ext x
    rw [← hk,← he,← LinearMap.mem_ker,← LinearMap.mem_ker,hker]
  rw [eq]
  exact hj

theorem fromIso (hβ : β ∈ X H) {A : LocalModel} (hm : ModelsLaw A β)
    (eq : (Trunc H ⧸ Ideal.span (Set.range P)) ≃ₐ[ℂ] A.carrier) :
    Proper H P ∧ Accept H P β := by
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range P))
  let f := eq.toAlgHom.comp q
  have hf : Function.Surjective f :=
    eq.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span (Set.range P)))
  obtain ⟨_,L,hl,hs,hk⟩ := present hβ hm f hf
  have he (x) : wide H L x = 0 ↔ x ∈ Ideal.span (Set.range P) := by
    rw [hk]
    change eq (q x) = 0 ↔ _
    rw [map_eq_zero_iff _ eq.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact ⟨⟨L,hs,he⟩,hβ,L,hl,hs,fun j ↦ (he _).mpr (Ideal.subset_span (Set.mem_range_self _))⟩

end

theorem classify [Finite σ] (P : σ → Vec r → κ → Trunc H)
    (hp : ∀ i, SystemPoly (P i)) (hc : ∀ A : LocalModel, HasHilbert A H →
      ∃ i u, Nonempty (A.carrier ≃ₐ[ℂ] (Trunc H ⧸ Ideal.span (Set.range (P i u))))) :
    ModalityAtMost H r := by
  apply upper (fun i ↦ locus (P i)) (fun i ↦ SystemPoly.constructible (hp i))
    (fun i ↦ {u | Proper H (P i u)})
  · intro β hβ
    obtain ⟨A,ha,hm⟩ := (lawRealization H).2.1 β hβ
    obtain ⟨i,u,⟨e⟩⟩ := hc A ha
    obtain ⟨hu,he⟩ := fromIso hβ hm e.symm
    refine ⟨i,u,hu,?_⟩
    change Accept H _ (lawOfCoordinates (lawCoordinates β))
    rw [lawOfCoordinates_lawCoordinates]
    exact he
  intro i u hu β _ γ _ hb hg
  change Accept H _ (lawOfCoordinates (lawCoordinates β)) at hb
  change Accept H _ (lawOfCoordinates (lawCoordinates γ)) at hg
  rw [lawOfCoordinates_lawCoordinates] at hb hg
  apply (presents_orbit_iff (hb.presents hu) (hg.presents hu)).mpr
  exact ⟨AlgEquiv.refl,(Ideal.map_id _).symm⟩

theorem lines [Finite σ] (p q : σ → κ → Trunc H)
    (hc : ∀ A : LocalModel, HasHilbert A H →
      ∃ i, ∃ u : ℂ, Nonempty (A.carrier ≃ₐ[ℂ]
        (Trunc H ⧸ Ideal.span (Set.range fun j ↦ p i j+u • q i j)))) :
    ModalityAtMost H 1 := by
  apply classify (fun i (u : Vec 1) j ↦ p i j+u 0 • q i j) (fun i ↦ polyLine _ _)
  intro A ha
  obtain ⟨i,u,h⟩ := hc A ha
  exact ⟨i,fun _ ↦ u,h⟩
end HilbertModality.Parametric
