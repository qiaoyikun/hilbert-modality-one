import HilbertModality.SocleCancellation

/-! Increasing the embedding dimension preserves all lower bounds. -/
noncomputable section
namespace HilbertModality
namespace Socle
open Module TopLayer

variable {n : ℕ} {L : HF}
abbrev H (n : ℕ) (L : HF) := 1 :: n :: L

theorem extend_mem (E : Vec (radicalDim (H (n+1) L)) ≃ₗ[ℂ] Vec (radicalDim (H n L)) × ℂ)
    {β : Law (radicalDim (H n L))} (hb : β ∈ X (H n L)) :
    extend E β ∈ X (H (n+1) L) := by
  obtain ⟨hw,hs,ha,hn,hr⟩ := hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [H,wellFormed] at hw ⊢
    tauto
  · intro x y
    rw [ext_mul,ext_mul,hs]
  · intro x y z
    simp only [ext_mul,forget_include,ha]
  · have he : lastDegree (H n L) = L.length + 1 := by simp [H,lastDegree]
    rw [he] at hn
    rw [show lastDegree (H (n+1) L) = L.length+1 by simp [H,lastDegree],powers,hn,
      Submodule.map_bot]
  · rintro (_|t) ht
    · simp [powerFromOne,Vec,H,radicalDim]
    · rw [powers]
      have hi : Function.Injective (includeVec E) :=
        (show Function.LeftInverse (forget E) (includeVec E) from forget_include E).injective
      have hk := LinearMap.ker_eq_bot.mpr hi
      have h := map_rank (includeVec E) (powerFromOne β (t+1)) (by rw [hk]; exact bot_le)
      rw [hk,finrank_bot,add_zero] at h
      rw [h,hr _ ht]
      rfl

theorem extend_family (E : Vec (radicalDim (H (n+1) L)) ≃ₗ[ℂ] Vec (radicalDim (H n L)) × ℂ)
    {m : ℕ} {P : Set (Vec m)} {f : Vec m → Law (radicalDim (H n L))}
    (hf : LawFamily (H n L) P f) :
    LawFamily (H (n+1) L) P (fun x ↦ extend E (f x)) := by
  obtain ⟨hp,hx,hpoly,hfin⟩ := hf
  refine ⟨hp,fun x h ↦ extend_mem E (hx x h),?_,?_⟩
  · intro i
    let x : P → Vec m := fun z ↦ z.val
    have he (j) : PolyOn x (fun z ↦ lawCoordinates (f z.val) j) := by
      obtain ⟨p,hp'⟩ := hpoly j
      exact ⟨p,fun z ↦ hp' z z.property⟩
    let u := forget E (basisVector i.1)
    let v := forget E (basisVector i.2.1)
    have hu := PolyOn.law_apply (β := fun z : P ↦ f z.val)
      (u := fun _ ↦ u) (v := fun _ ↦ v) he (fun _ ↦ PolyOn.const x _) (fun _ ↦ PolyOn.const x _)
    obtain ⟨p,he'⟩ := PolyOn.linear_apply (u := fun z : P ↦ f z.val u v) hu (includeVec E) i.2.2
    exact ⟨p, fun z hz ↦ he' ⟨z,hz⟩⟩
  intro β _
  let S := {x | x ∈ P ∧ extend E (f x) ∈ lawOrbit β}
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx',ho⟩
  · change S.Finite
    rw [h]
    exact Set.finite_empty
  apply (hfin (f x) (hx x hx')).subset
  rintro y ⟨hy,hy'⟩
  exact ⟨hy,cancel E (lawOrbit_trans (lawOrbit_symm ho) hy')⟩

end Socle

theorem modality_add_generator {n r : ℕ} {L : HF} (h : ModalityAtLeast (1::n::L) r) :
    ModalityAtLeast (1::(n+1)::L) r := by
  obtain ⟨m,P,f,hf,hd⟩ := (familyThresholds _ _).mp h
  let E : Vec (radicalDim (1::(n+1)::L)) ≃ₗ[ℂ] Vec (radicalDim (1::n::L)) × ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec,radicalDim,Module.finrank_prod];omega)
  exact (familyThresholds _ _).mpr ⟨m,P,_,Socle.extend_family E hf,hd⟩

theorem modality_mono_embedding {n b r : ℕ} {L : HF} (h : ModalityAtLeast (1::n::L) r)
    (hle : n ≤ b) : ModalityAtLeast (1::b::L) r := by
  induction b, hle using Nat.le_induction with
  | base => exact h
  | succ b _ ih => exact modality_add_generator ih

end HilbertModality
