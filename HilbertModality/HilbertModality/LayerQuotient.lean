import HilbertModality.LayerSpace

noncomputable section
namespace HilbertModality.TopLayer
open Module
variable {d b m q p : ℕ} {β : Law d}
variable (E : Vec d ≃ₗ[ℂ] Vec p × Vec m) (D : Vec b ≃ₗ[ℂ] Vec p × Vec q)

def project (c : Mat m q) : Vec d →ₗ[ℂ] Vec b :=
  D.symm.toLinearMap.comp ((LinearMap.prodMap LinearMap.id (applyMat c)).comp E.toLinearMap)

theorem project_apply (c : Mat m q) (x : Vec d) :
    project E D c x = D.symm ((E x).1,applyMat c (E x).2) := rfl

def up (E : Vec d ≃ₗ[ℂ] Vec p × Vec m) : Vec m →ₗ[ℂ] Vec d :=
  E.symm.toLinearMap.comp (LinearMap.inr ℂ _ _)

def down (E : Vec d ≃ₗ[ℂ] Vec p × Vec m) : Vec d →ₗ[ℂ] Vec m :=
  (LinearMap.snd ℂ _ _).comp E.toLinearMap

@[simp] theorem up_back (x : Vec m) : E (up E x) = (0,x) := E.apply_symm_apply _
@[simp] theorem down_up (x : Vec m) : down E (up E x) = x := by
  change (E (up E x)).2 = _
  rw [up_back]

theorem project_up (c : Mat m q) (x : Vec m) :
    project E D c (up E x) = up D (applyMat c x) := by
  rw [project_apply,up_back]
  rfl

theorem onto {c : Mat m q} (hc : c ∈ full m q) : Function.Surjective (project E D c) := by
  intro x
  obtain ⟨y,hy⟩ := hc (D x).2
  refine ⟨E.symm ((D x).1,y), ?_⟩
  rw [project_apply, E.apply_symm_apply]
  simp [hy]

def liftLow : Vec b →ₗ[ℂ] Vec d :=
  E.symm.toLinearMap.comp ((LinearMap.inl ℂ _ _).comp
    ((LinearMap.fst ℂ _ _).comp D.toLinearMap))

def law (β : Law d) (c : Mat m q) : Law b :=
  LinearMap.mk₂ ℂ (fun x y ↦ project E D c (β (liftLow E D x) (liftLow E D y)))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

theorem poly (β : Law d) (j : LawIndex b) :
    PolyOn id (fun c : Mat m q ↦ lawCoordinates (law E D β c) j) := by
  let v := β (liftLow E D (basisVector j.1)) (liftLow E D (basisVector j.2.1))
  let a := D.symm.toLinearMap.comp (LinearMap.inl ℂ (Vec p) (Vec q))
  have h := PolyOn.linear_apply (u := fun c : Mat m q ↦ applyMat c (E v).2)
    (apply_poly (a := id) (v := fun _ ↦ (E v).2) (PolyOn.coord id)
      (fun _ ↦ PolyOn.const id _)) (up D) j.2.2
  refine ((PolyOn.const id (a (E v).1 j.2.2)).add h).congr fun c ↦ ?_
  change D.symm ((E v).1,0) j.2.2 + D.symm (0,applyMat c (E v).2) j.2.2 =
    D.symm ((E v).1,applyMat c (E v).2) j.2.2
  rw [← Pi.add_apply, ← map_add]
  simp

variable {E D}
theorem respects {e : ℕ} (hE : ∀ x, (E x).1 = 0 ↔ x ∈ powerFromOne β e)
    (hs : ∀ x y, β x y = β y x) (hn : powerFromOne β (e+1) = ⊥) (c : Mat m q) :
    Respects β (law E D β c) (project E D c) := by
  let L := fun x ↦ liftLow E D (project E D c x)
  have h (x y) : β x (L y) = β x y := by
    have hy : L y - y ∈ powerFromOne β e := by
      apply (hE _).mp
      rw [map_sub,Prod.fst_sub]
      change (E (E.symm ((D (project E D c y)).1,0))).1 - (E y).1 = 0
      rw [E.apply_symm_apply,project_apply,D.apply_symm_apply]
      exact sub_self _
    have hh := law_mul_mem x hy
    rw [hn,Submodule.mem_bot,map_sub] at hh
    exact sub_eq_zero.mp hh
  intro x y
  change project E D c (β x y) = project E D c (β (L x) (L y))
  rw [h,hs (L x),h,hs y]

theorem quotient_law {c : Mat m q} {e : ℕ}
    (hE : ∀ x, (E x).1 = 0 ↔ x ∈ powerFromOne β e)
    (hs : ∀ x y, β x y = β y x) (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hn : powerFromOne β (e+1) = ⊥) (hc : c ∈ full m q) :
    let δ := law E D β c
    (∀ x y, δ x y = δ y x) ∧ (∀ x y z, δ (δ x y) z = δ x (δ y z)) ∧
    powerFromOne δ (e+1) = ⊥ ∧
    ∀ t ≤ e, finrank ℂ (powerFromOne δ t) + d = finrank ℂ (powerFromOne β t) + b := by
  have h := respects (D := D) hE hs hn c
  have ho := onto E D hc
  have hp := h.powers ho
  unfold Respects at h
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := ho x
    obtain ⟨v,rfl⟩ := ho y
    rw [← h,← h,hs]
  · intro x y z
    obtain ⟨u,rfl⟩ := ho x
    obtain ⟨v,rfl⟩ := ho y
    obtain ⟨w,rfl⟩ := ho z
    rw [← h,← h,← h,← h,ha]
  · rw [← hp, hn, Submodule.map_bot]
  · intro t ht
    have hk : LinearMap.ker (project E D c) ≤ powerFromOne β e := by
      intro x hx
      rw [LinearMap.mem_ker,project_apply,map_eq_zero_iff D.symm D.symm.injective] at hx
      exact (hE _).mp (congrArg Prod.fst hx)
    have hl : powerFromOne β e ≤ powerFromOne β t :=
      antitone_nat_of_succ_le (powerFromOne_succ_le β) ht
    have hm := map_rank _ _ (hk.trans hl)
    rw [hp] at hm
    have hr := LinearMap.finrank_range_add_finrank_ker (project E D c)
    rw [LinearMap.range_eq_top.mpr ho,finrank_top,
      show finrank ℂ (Vec b) = b by simp [Vec],show finrank ℂ (Vec d) = d by simp [Vec]] at hr
    omega

end HilbertModality.TopLayer
