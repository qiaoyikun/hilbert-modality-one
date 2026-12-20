import HilbertModality.AlgebraicSystem
import HilbertModality.OrbitPolynomial
import HilbertModality.Chevalley

/-! Constructibility of the unmarked orbit relation on structure constants. -/
noncomputable section
namespace HilbertModality
namespace LawSpace

variable {d : ℕ}

private abbrev PairIndex (d : ℕ) := LawIndex d ⊕ LawIndex d
private abbrev Entries (d : ℕ) := Bool × Fin d × Fin d
private abbrev RelationIndex (d : ℕ) := PairIndex d ⊕ Entries d

private def leftLaw (z : RelationIndex d → ℂ) : Law d :=
  lawOfCoordinates (fun i ↦ z (.inl (.inl i)))

private def rightLaw (z : RelationIndex d → ℂ) : Law d :=
  lawOfCoordinates (fun i ↦ z (.inl (.inr i)))

private def act (z : RelationIndex d → ℂ) (b : Bool) : Vec d →ₗ[ℂ] Vec d where
  toFun u k := ∑ i, u i * z (.inr (b,i,k))
  map_add' u v := by funext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by funext k; simp [Finset.mul_sum, mul_assoc]

private theorem poly_act (b : Bool) {u : (RelationIndex d → ℂ) → Vec d}
    (hu : ∀ i, PolyOn id (fun z ↦ u z i)) (k : Fin d) :
    PolyOn id (fun z ↦ act z b (u z) k) :=
  PolyOn.sum (f := fun z i ↦ u z i * z (.inr (b,i,k)))
    (fun i ↦ (hu i).mul (PolyOn.coord id (Sum.inr (b,i,k) : RelationIndex d)))

private def relation (d : ℕ) : Set (RelationIndex d → ℂ) :=
  {z | (∀ b u, act z b (act z (!b) u) = u) ∧
    ∀ u v, act z true (leftLaw z u v) = rightLaw z (act z true u) (act z true v)}

private theorem algebraic_relation (d : ℕ) : AlgebraicSet (relation d) := by
  have hL (i : LawIndex d) :
      PolyOn id (fun z : RelationIndex d → ℂ ↦ lawCoordinates (leftLaw z) i) := by
    simp only [leftLaw, lawCoordinates_lawOfCoordinates]
    exact PolyOn.coord id _
  have hR (i : LawIndex d) :
      PolyOn id (fun z : RelationIndex d → ℂ ↦ lawCoordinates (rightLaw z) i) := by
    simp only [rightLaw, lawCoordinates_lawOfCoordinates]
    exact PolyOn.coord id _
  have hA (b : Bool) (u : Vec d) (i : Fin d) :
      PolyOn id (fun z : RelationIndex d → ℂ ↦ act z b u i) :=
    poly_act b (u := fun _ ↦ u) (fun _ ↦ PolyOn.const id _) i
  change AlgebraicSet ({z : RelationIndex d → ℂ | ∀ b u, act z b (act z (!b) u) = u} ∩
    {z | ∀ u v, act z true (leftLaw z u v) = rightLaw z (act z true u) (act z true v)})
  apply AlgebraicSet.inter
  · refine algebraic_forall fun b ↦ algebraic_forall fun u ↦ ?_
    exact algebraic_vec_eq (f := fun z ↦ act z b (act z (!b) u)) (g := fun _ ↦ u)
      (poly_act b (u := fun z ↦ act z (!b) u) (hA _ u)) (fun _ ↦ PolyOn.const id _)
  · refine algebraic_forall fun u ↦ algebraic_forall fun v ↦ ?_
    refine algebraic_vec_eq (f := fun z ↦ act z true (leftLaw z u v))
      (g := fun z ↦ rightLaw z (act z true u) (act z true v)) ?_ ?_
    · exact poly_act true (u := fun z ↦ leftLaw z u v)
        (PolyOn.law_apply (β := leftLaw) (u := fun _ ↦ u) (v := fun _ ↦ v)
          hL (fun _ ↦ PolyOn.const id _) (fun _ ↦ PolyOn.const id _))
    · exact PolyOn.law_apply (β := rightLaw) (u := fun z ↦ act z true u)
        (v := fun z ↦ act z true v) hR (hA _ u) (hA _ v)

private def record (z : PairIndex d → ℂ) (g : Vec d ≃ₗ[ℂ] Vec d) : RelationIndex d → ℂ :=
  Sum.elim z (fun (b,i,k) ↦ if b then g (basisVector i) k else g.symm (basisVector i) k)

private theorem eval_linear (g : Vec d ≃ₗ[ℂ] Vec d) (u : Vec d) (k : Fin d) :
    ∑ i, u i * g (basisVector i) k = g u k := by
  have he : ∑ j, u j • basisVector j = u := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr u
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem record_mem (z : PairIndex d → ℂ) (β γ : Law d)
    (hb : lawCoordinates β = z ∘ Sum.inl) (hc : lawCoordinates γ = z ∘ Sum.inr)
    (g : Vec d ≃ₗ[ℂ] Vec d) (hg : ∀ u v, g (β u v) = γ (g u) (g v)) :
    record z g ∈ relation d := by
  have h1 (u) : act (record z g) true u = g u := funext (eval_linear g u)
  have h2 (u) : act (record z g) false u = g.symm u := funext (eval_linear g.symm u)
  have hL : leftLaw (record z g) = β := by
    change lawOfCoordinates (z ∘ Sum.inl) = β
    apply lawCoordinates_injective
    rw [lawCoordinates_lawOfCoordinates,hb]
  have hR : rightLaw (record z g) = γ := by
    change lawOfCoordinates (z ∘ Sum.inr) = γ
    apply lawCoordinates_injective
    rw [lawCoordinates_lawOfCoordinates,hc]
  constructor
  · intro b u
    cases b <;> simp [h1,h2]
  · intro u v
    rw [hL,hR,h1,h1,h1,hg]

end LawSpace

open LawSpace in
theorem constructible_lawOrbit_relation (d : ℕ) :
    ConstructibleSet {z : LawIndex d ⊕ LawIndex d → ℂ | ∃ β γ : Law d,
      lawCoordinates β = z ∘ Sum.inl ∧ lawCoordinates γ = z ∘ Sum.inr ∧ γ ∈ lawOrbit β} := by
  let π : (RelationIndex d → ℂ) → PairIndex d → ℂ := fun x ↦ x ∘ Sum.inl
  have hp (i : PairIndex d) : PolyOn id (fun x ↦ π x i) := PolyOn.coord id (Sum.inl i : RelationIndex d)
  convert (algebraic_relation d).constructible.image (f := π) hp using 1
  ext z
  constructor
  · rintro ⟨β,γ,hb,hc,g,hg⟩
    exact ⟨record z g, record_mem z β γ hb hc g hg,rfl⟩
  · rintro ⟨x,⟨hx,hg⟩,rfl⟩
    let g : Vec d ≃ₗ[ℂ] Vec d := LinearEquiv.ofLinear (act x true) (act x false)
      (LinearMap.ext (hx true)) (LinearMap.ext (hx false))
    exact ⟨leftLaw x,rightLaw x,lawCoordinates_lawOfCoordinates _,
      lawCoordinates_lawOfCoordinates _,g,hg⟩

end HilbertModality
