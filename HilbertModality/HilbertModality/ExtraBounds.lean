import HilbertModality.ExtraOrbit
import HilbertModality.MinimalLayer

/-! A lower bound from generators with products in the last power. -/
noncomputable section
namespace HilbertModality
open Module TopLayer
variable {n k q r : ℕ} {L : HF}

theorem Extra.mem {β : Law (radicalDim (seq n L q))} (hb : β ∈ X (seq n L q))
    {T : Vec (radicalDim (seq n L q)) ≃ₗ[ℂ] Vec (n + L.sum) × Vec q}
    (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β (L.length+1))
    (he : 1 ≤ L.length)
    (E : Vec (radicalDim (seq (n+k) L q)) ≃ₗ[ℂ] Vec (radicalDim (seq n L q)) × Vec k)
    (c : Extra.Coeff k q) : Extra.law E T β c ∈ X (seq (n+k) L q) := by
  obtain ⟨hw,hs,ha,hn,hr⟩ := hb
  rw [degree] at hn
  have hd : 2 ≤ L.length+1 := by omega
  refine ⟨?_, Extra.comm E hs c, Extra.assoc E hT hs ha hn c, ?_, ?_⟩
  · simp [seq,wellFormed] at hw ⊢
    have hpos : 0 < n := by tauto
    have hpos' : 0 < n+k := by omega
    tauto
  · rw [degree,Extra.powers E hT hd,hn,Submodule.map_bot]
  · rintro (_|t) ht
    · simp [powerFromOne,Vec,seq,radicalDim]
    · rw [Extra.powers E hT hd]
      have hi : Function.Injective (inc E) :=
        (show Function.LeftInverse (low E) (inc E) from low_inc E).injective
      have hk := LinearMap.ker_eq_bot.mpr hi
      have h := map_rank (inc E) (powerFromOne β (t+1)) (by rw [hk]; exact bot_le)
      rw [hk,finrank_bot,add_zero] at h
      rw [degree] at ht
      rw [h,hr _ (by rw [degree];exact ht)]
      rfl

/-- Add k generators annihilating the old algebra, with arbitrary mutual
products in its last power. The second layer must need all n old generators. -/
theorem extra_lower (ha : Admissible (seq n L q)) (he : 1 ≤ L.length)
    (hmin : ∀ a < n, monomialCount a 2 < coeff (seq n L q) 2)
    (hd : r + (n*n + k*k) ≤ monomialCount k 2 * q) :
    ModalityAtLeast (seq (n+k) L q) r := by
  obtain ⟨β,hb⟩ := ha.nonempty_X
  obtain ⟨U,hU⟩ := split_first hb
  obtain ⟨T,hT⟩ := split_last hb
  have hn := hb.2.2.2.1
  rw [degree] at hn
  let E : Vec (radicalDim (seq (n+k) L q)) ≃ₗ[ℂ] Vec (radicalDim (seq n L q)) × Vec k :=
    LinearEquiv.ofFinrankEq _ _ (by rw [size,size]; simp [Vec,finrank_prod]; omega)
  refine FamilyComparison.modality_of_parameters (k := n*n+k*k)
    (f := Extra.law E T β) constructible_univ (fun c _ ↦ Extra.mem hb hT he E c) ?_ ?_ ?_
  · intro i
    obtain ⟨p,hp⟩ := Extra.poly E T β i
    exact ⟨p,fun x _ ↦ hp x⟩
  · intro γ _
    exact Extra.bound hU hT (by omega) hb.2.1 hb.2.2.1 hn
      (fun _ hx ↦ intrinsic hb (by rw [degree];omega) hmin hx) γ
  · rw [Extra.univ_dim,Quad.card_index,natDim_le_natDim]
    exact hd

end HilbertModality
