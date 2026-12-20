import HilbertModality.Statements

/-!
# Representatives for radical laws

Transport of multiplication is an equivalence relation. Whenever the
pointwise law comparison holds, a finite cover by orbits gives finitely
many unmarked classes of local algebras and conversely.
-/

namespace HilbertModality

variable {d : ℕ} {β γ δ : Law d}

theorem lawOrbit_refl (β : Law d) : β ∈ lawOrbit β :=
  ⟨LinearEquiv.refl ℂ (Vec d), fun _ _ ↦ rfl⟩

theorem lawOrbit_symm (h : γ ∈ lawOrbit β) : β ∈ lawOrbit γ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, fun x y ↦ g.injective ?_⟩
  rw [g.apply_symm_apply, hg, g.apply_symm_apply, g.apply_symm_apply]

theorem lawOrbit_trans (h : γ ∈ lawOrbit β) (k : δ ∈ lawOrbit γ) : δ ∈ lawOrbit β := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨f.trans g, fun x y ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, hf, hg]

theorem lawOrbit_eq (h : γ ∈ lawOrbit β) : lawOrbit γ = lawOrbit β :=
  Set.ext fun _ ↦ ⟨lawOrbit_trans h, lawOrbit_trans (lawOrbit_symm h)⟩

/-- A finite set of laws whose orbits cover the entire law locus. -/
def FiniteLawOrbits (H : HF) : Prop :=
  ∃ S : Set (Law (radicalDim H)), S.Finite ∧ S ⊆ X H ∧ ∀ β ∈ X H, ∃ γ ∈ S, β ∈ lawOrbit γ

theorem LawRealization.finite_iff {H : HF} (h : LawRealization H) :
    FinitelyManyClasses H ↔ FiniteLawOrbits H := by
  classical
  obtain ⟨law, model, iso⟩ := h
  constructor
  · rintro ⟨r, R, hR, hcover⟩
    choose f hf hfr using fun i ↦ law (R i) (hR i)
    refine ⟨Set.range f, Set.finite_range f, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hf i
    · intro β hβ
      obtain ⟨A, hA, hAβ⟩ := model β hβ
      obtain ⟨i, hi⟩ := hcover A hA
      exact ⟨f i, ⟨i, rfl⟩, lawOrbit_symm
        ((iso A (R i) hA (hR i) β hβ (f i) (hf i) hAβ (hfr i)).mp hi)⟩
  · rintro ⟨S, hS, hSX, hcover⟩
    let _ := hS.fintype
    let e := (Fintype.equivFin S).symm
    choose R hR hRf using fun i ↦ model (e i).val (hSX (e i).property)
    refine ⟨_, R, hR, ?_⟩
    intro A hA
    obtain ⟨β, hβ, hAβ⟩ := law A hA
    obtain ⟨γ, hγ, hβγ⟩ := hcover β hβ
    obtain ⟨i, hi⟩ := e.surjective ⟨γ, hγ⟩
    refine ⟨i, (iso A (R i) hA (hR i) β hβ _ (hSX (e i).property) hAβ (hRf i)).mpr ?_⟩
    rw [hi]
    exact lawOrbit_symm hβγ

/-- Keep one representative for each code that occurs. Neither uniqueness
of codes nor realization of every code is required. -/
theorem representatives_of_codes {X ι : Type*} [Finite ι] (P : X → ι → Prop)
    (hc : ∀ x, ∃ i, P x i) :
    ∃ (r : ℕ) (f : Fin r → X), ∀ x, ∃ j i, P x i ∧ P (f j) i := by
  classical
  choose w hw using hc
  choose g hg using fun i : Set.range w ↦ i.property
  let e := Finite.equivFin (Set.range w)
  refine ⟨_, g ∘ e.symm, fun x ↦ ?_⟩
  let i : Set.range w := ⟨w x, x, rfl⟩
  refine ⟨e i, w x, hw x, ?_⟩
  rw [Function.comp_apply, e.symm_apply_apply]
  have h := hw (g i)
  rw [hg i] at h
  exact h

/-- A finite list of algebra models need only cover the realizable cases. -/
theorem FinitelyManyClasses.of_models {ι : Type} [Finite ι] {H : HF} (M : ι → Type)
    [∀ i, CommRing (M i)] [∀ i, Algebra ℂ (M i)]
    (hc : ∀ A : LocalModel, HasHilbert A H → ∃ i, Nonempty (A.carrier ≃ₐ[ℂ] M i)) :
    FinitelyManyClasses H := by
  obtain ⟨r,f,h⟩ := representatives_of_codes
    (fun A : {A : LocalModel // HasHilbert A H} ↦ fun i ↦ Nonempty (A.val.carrier ≃ₐ[ℂ] M i))
    (fun A ↦ hc A.val A.property)
  refine ⟨r, fun j ↦ (f j).val, fun j ↦ (f j).property, fun A ha ↦ ?_⟩
  obtain ⟨j,_,⟨a⟩,⟨b⟩⟩ := h ⟨A,ha⟩
  exact ⟨j, ⟨a.trans b.symm⟩⟩

theorem law_representatives {ι : Type} [Finite ι] {S : Set (Law d)} (P : Law d → ι → Prop)
    (hc : ∀ β : S, ∃ i, P β.val i)
    (he : ∀ {β γ : Law d} {i}, β ∈ S → γ ∈ S → P β i → P γ i → γ ∈ lawOrbit β) :
    ∃ R : Set (Law d), R.Finite ∧ R ⊆ S ∧ ∀ β ∈ S, ∃ γ ∈ R, β ∈ lawOrbit γ := by
  obtain ⟨r,f,h⟩ := representatives_of_codes (fun β : S ↦ P β.val) hc
  let g := fun j ↦ (f j).val
  refine ⟨Set.range g, Set.finite_range g, Set.range_subset_iff.mpr (fun j ↦ (f j).property), ?_⟩
  intro β hβ
  obtain ⟨j,i,h₁,h₂⟩ := h ⟨β,hβ⟩
  exact ⟨g j, ⟨j,rfl⟩, he (f j).property hβ h₂ h₁⟩

end HilbertModality
