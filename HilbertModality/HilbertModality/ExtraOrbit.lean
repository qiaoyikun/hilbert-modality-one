import HilbertModality.ExtraIsomorphism
import HilbertModality.LayerBound

/-! Bounding the number of parameters in each isomorphism class of extensions. -/
noncomputable section
namespace HilbertModality.Extra
open TopLayer

variable {b d p k q e n u : ℕ} {E : Vec b ≃ₗ[ℂ] Vec d × Vec k}
    {T : Vec d ≃ₗ[ℂ] Vec p × Vec q} {β : Law d} {U : Vec d ≃ₗ[ℂ] Vec n × Vec u}

theorem univ_dim {ι : Type} [Fintype ι] :
    affineDim (Set.univ : Set (ι → ℂ)) = natDim (Fintype.card ι) :=
  Quad.dim_of_algebraic_compl (by rw [Set.compl_univ]; exact algebraic_empty) Set.univ_nonempty

def matrices (f : Fin q → Mat n n → Vec q) (z : Quad.Entries k n → ℂ) :
    Quad.Entries k q → ℂ :=
  Sum.elim (z ∘ Sum.inl) (fun ij ↦ f ij.1 (z ∘ Sum.inr) ij.2)

theorem polynomial (c : Coeff k q) (f : Fin q → Mat n n → Vec q)
    (hp : ∀ i j, PolyOn id (fun a ↦ f i a j)) (i : Quad.Index k q) :
    PolyOn id (fun z ↦ Quad.transformed c (matrices f z) i) := by
  have h (j : Quad.Entries k q) : PolyOn id (fun z ↦ matrices f z j) := by
    rcases j with j | ⟨a,b⟩
    · exact PolyOn.coord id (Sum.inl j : Quad.Entries k n)
    obtain ⟨r,hr⟩ := hp a b
    exact (PolyOn.eval (y := fun z : Quad.Entries k n → ℂ ↦ z ∘ Sum.inr)
      (fun l ↦ PolyOn.coord id (Sum.inr l)) r).congr (fun z ↦ (hr _).symm)
  obtain ⟨r,hr⟩ := Quad.transformed_poly c i
  exact (PolyOn.eval (y := matrices f) h r).congr (fun z ↦ (hr _).symm)

theorem bound (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    (hs : ∀ x y, β x y = β y x) (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hn : powerFromOne β (e+1) = ⊥)
    (hi : ∀ x, (∀ y, β x y ∈ powerFromOne β 2) → x ∈ powerFromOne β 1)
    (γ : Law b) :
    affineDim {c ∈ Set.univ | law E T β c ∈ lawOrbit γ} ≤ natDim (n*n + k*k) := by
  classical
  let S := {c ∈ Set.univ | law E T β c ∈ lawOrbit γ}
  rcases S.eq_empty_or_nonempty with hem | ⟨c,_,hc⟩
  · change affineDim S ≤ _
    rw [hem,affineDim_empty]
    exact bot_le
  choose a hp _ hf using fun i : Fin q ↦ graded_computes hU hU ha e (top hT (basisVector i))
  let f := fun i z ↦ down T (a i z)
  have hpoly := polynomial c f (fun i ↦ PolyOn.linear_apply (u := a i) (hp i) (down T))
  have hu := affineDim_polynomial_image Set.univ (f := Quad.transformed c ∘ matrices f) hpoly
  rw [univ_dim] at hu
  simp only [Quad.Entries,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hu
  rw [Nat.add_comm]
  refine (affineDim_mono ?_).trans hu
  rintro c' ⟨_,hc'⟩
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hc) hc'
  let F := blockMap E g
  let B := (down T).comp (F.comp (up T))
  let z : Quad.Entries k n → ℂ := Sum.elim (entries (lastMap E g.symm)) (tangent U U F)
  have hb : (fun ij : Fin q × Fin q ↦ matrices f z (.inr ij)) = entries B := by
    funext ⟨i,j⟩
    have hh := hf i F (graded hT he hg)
    rw [hn,Submodule.mem_bot,sub_eq_zero] at hh
    change down T (a i (tangent U U F)) j = down T (F (up T (basisVector i))) j
    rw [hh]
  refine ⟨z,Set.mem_univ _,?_⟩
  funext ⟨v,l⟩
  induction v using Sym2.inductionOn with
  | _ i j =>
    let w := Quad.pairing c (lastMap E g.symm (basisVector i)) (lastMap E g.symm (basisVector j))
    change (∑ t, w t * matrices f z (.inr (t,l))) = _
    refine (apply_eq (fun ij : Fin q × Fin q ↦ matrices f z (.inr ij)) w l).symm.trans ?_
    rw [hb,entries_apply]
    have hr := recover hT he hs ha hn hi hg (basisVector i) (basisVector j)
    rw [Quad.pairing_basis] at hr
    exact congrFun hr.symm l

end HilbertModality.Extra
