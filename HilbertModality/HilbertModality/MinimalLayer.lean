import HilbertModality.LayerProducts

/-!
# The common radical of the quadratic products

When the second coefficient needs all n generators, a vector whose
products vanish in the second layer already belongs to the square.
-/

noncomputable section
namespace HilbertModality.TopLayer
open Module

variable {d n m : ℕ} {β : Law d}

theorem low_kernel {P : Submodule ℂ (Vec d)} {E : Vec d ≃ₗ[ℂ] Vec n × Vec m}
    (he : ∀ x, (E x).1 = 0 ↔ x ∈ P) : LinearMap.ker (low E) = P := by
  ext x
  exact he x

theorem square_count (hs : ∀ x y, β x y = β y x)
    (W : Submodule ℂ (Vec d)) (hW : ∀ x ∈ W, ∀ y, β x y ∈ powerFromOne β 2)
    {E : Vec d ≃ₗ[ℂ] Vec n × Vec m} (he : ∀ x, (E x).1 = 0 ↔ x ∈ W) :
    finrank ℂ (powerFromOne β 1) ≤ monomialCount n 2 + finrank ℂ (powerFromOne β 2) := by
  classical
  let P := powerFromOne β 2
  have hd : finrank ℂ P ≤ d := (Submodule.finrank_le P).trans (by simp [Vec])
  obtain ⟨D,hD⟩ := decomposition P rfl (Nat.sub_add_cancel hd).symm
  let Q := low D
  let f := fun i : Fin n ↦ inc E (basisVector i)
  let w : Sym2 (Fin n) → Vec (d - finrank ℂ P) :=
    Sym2.lift ⟨fun i j ↦ Q (β (f i) (f j)),fun i j ↦ congrArg Q (hs _ _)⟩
  let S := Submodule.span ℂ (Set.range w)
  have hk : LinearMap.ker Q = P := low_kernel hD
  have hm (x y) : Q (β x y) = Q (β (inc E (low E x)) y) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply LinearMap.mem_ker.mp
    rw [hk]
    have hx : x - inc E (low E x) ∈ W := by
      apply (he _).mp
      change low E _ = 0
      rw [map_sub,low_inc,sub_self]
    simpa only [map_sub,LinearMap.sub_apply] using hW _ hx y
  have hu : (powerFromOne β 1).map Q ≤ S := by
    rw [powerFromOne,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,y,_,rfl⟩,rfl⟩
    rw [hm x y,hs,hm y,← expand (low E x),← expand (low E y)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem S _ (Submodule.subset_span ⟨s(j,i),rfl⟩)
  have hr := map_rank Q (powerFromOne β 1) (hk.le.trans (powerFromOne_succ_le β 1))
  rw [hk] at hr
  rw [← hr]
  apply Nat.add_le_add_right
  refine (Submodule.finrank_mono hu).trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card,← Quad.card_sym]
  exact Fintype.card_range_le w

theorem intrinsic {H : HF} {β : Law (radicalDim H)} (hb : β ∈ X H)
    (he : 2 ≤ lastDegree H)
    (hmin : ∀ a < embDim H, monomialCount a 2 < coeff H 2)
    {x : Vec (radicalDim H)} (hx : ∀ y, β x y ∈ powerFromOne β 2) :
    x ∈ powerFromOne β 1 := by
  let W : Submodule ℂ (Vec (radicalDim H)) :=
    { carrier := {x | ∀ y, β x y ∈ powerFromOne β 2}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb y
        rw [map_add,LinearMap.add_apply]
        exact Submodule.add_mem _ (ha y) (hb y)
      smul_mem' := by
        intro c a ha y
        rw [map_smul,LinearMap.smul_apply]
        exact Submodule.smul_mem _ c (ha y) }
  by_contra h
  have ht : powerFromOne β 1 < W := by
    refine lt_of_le_not_ge ?_ (fun hle ↦ h (hle hx))
    intro z hz y
    rw [hb.2.1]
    exact law_mul_mem y hz
  have hu := Submodule.finrank_lt_finrank_of_lt ht
  have hd : finrank ℂ W ≤ radicalDim H := (Submodule.finrank_le W).trans (by simp [Vec])
  obtain ⟨E,hE⟩ := decomposition W rfl (Nat.sub_add_cancel hd).symm
  have hm := square_count hb.2.1 W (fun _ hz y ↦ hz y) hE
  have h1 := hb.2.2.2.2 1 (by omega)
  change finrank ℂ (powerFromOne β 1) = (H.drop 2).sum at h1
  have h2 := hb.2.2.2.2 2 he
  have h3 := drop_sum_eq H 2
  have h4 : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa [radicalDim,embDim] using drop_sum_eq H 1
  have h5 := hmin (radicalDim H - finrank ℂ W) (by omega)
  omega

end HilbertModality.TopLayer
