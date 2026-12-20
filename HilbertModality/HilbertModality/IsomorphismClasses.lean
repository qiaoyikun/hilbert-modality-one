import HilbertModality.FiniteClassification

/-! The finite-list theorem for the quotient of actual local models by algebra
isomorphism, together with witnesses to infinitude off the list. -/
namespace HilbertModality

def algebraIsomorphism (H : HF) : Setoid {A : LocalModel // HasHilbert A H} where
  r A B := Isomorphic A.val B.val
  iseqv := {
    refl := fun _ ↦ ⟨AlgEquiv.refl⟩
    symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩
  }

/-- The set of unmarked isomorphism classes, without a scheme structure. -/
abbrev IsomorphismClasses (H : HF) := Quotient (algebraIsomorphism H)

variable {H : HF}

theorem classes_finite_iff (H : HF) :
    Finite (IsomorphismClasses H) ↔ FinitelyManyClasses H := by
  constructor
  · intro hf
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (IsomorphismClasses H)
    refine ⟨n,fun i ↦ (e.symm i).out.val,fun i ↦ (e.symm i).out.property,?_⟩
    intro A hA
    let q : IsomorphismClasses H := Quotient.mk _ ⟨A,hA⟩
    refine ⟨e q,?_⟩
    have hh : q = Quotient.mk _ (e.symm (e q)).out := by
      rw [Quotient.out_eq,e.symm_apply_apply]
    exact Quotient.exact (s := algebraIsomorphism H) hh
  rintro ⟨n,R,hR,hc⟩
  let f : Fin n → IsomorphismClasses H := fun i ↦ Quotient.mk _ ⟨R i,hR i⟩
  apply Finite.of_surjective f
  intro q
  obtain ⟨A,rfl⟩ := Quotient.exists_rep q
  obtain ⟨i,hi⟩ := hc A.val A.property
  exact ⟨i,(Quotient.sound (s := algebraIsomorphism H) (a := A) (b := ⟨R i,hR i⟩) hi).symm⟩

theorem finite_isomorphism_classes (ha : Admissible H) :
    Finite (IsomorphismClasses H) ↔ FiniteTemplate H :=
  (classes_finite_iff H).trans (intrinsicFiniteClassification H ha)

theorem infinite_isomorphism_classes (ha : Admissible H) :
    Infinite (IsomorphismClasses H) ↔ ¬ FiniteTemplate H :=
  not_finite_iff_infinite.symm.trans (not_congr (finite_isomorphism_classes ha))

theorem pairwise_nonisomorphic (ha : Admissible H) (hf : ¬ FiniteTemplate H) :
    ∃ A : ℕ → LocalModel, (∀ n, HasHilbert (A n) H) ∧
      Pairwise (fun i j ↦ ¬ Isomorphic (A i) (A j)) := by
  haveI := (infinite_isomorphism_classes ha).mpr hf
  let F := Infinite.natEmbedding (IsomorphismClasses H)
  refine ⟨fun n ↦ (F n).out.val,fun n ↦ (F n).out.property,?_⟩
  intro i j hij he
  apply hij
  apply F.injective
  have hh := Quotient.sound (s := algebraIsomorphism H) (a := (F i).out) (b := (F j).out) he
  rwa [Quotient.out_eq,Quotient.out_eq] at hh

end HilbertModality
