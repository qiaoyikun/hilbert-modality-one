import HilbertModality.LayerProducts

/-!
# Adjoining generators with prescribed products in the last layer

The new generators annihilate the old algebra. Their mutual products
are given by an arbitrary symmetric tensor with values in its last power.
-/
noncomputable section
namespace HilbertModality.Extra
open Module TopLayer

variable {b d p k q e : ℕ} (E : Vec b ≃ₗ[ℂ] Vec d × Vec k)
    (T : Vec d ≃ₗ[ℂ] Vec p × Vec q) (β : Law d)
abbrev Coeff (k q : ℕ) := Quad.Index k q → ℂ

def law (c : Coeff k q) : Law b :=
  LinearMap.mk₂ ℂ (fun x y ↦ inc E (β (low E x) (low E y) +
    up T (Quad.pairing c (down E x) (down E y))))
    (by intros; simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm])
    (by intros; simp only [map_smul, LinearMap.smul_apply, ← smul_add])
    (by intros; simp only [map_add]; rw [add_add_add_comm])
    (by intros; simp only [map_smul, ← smul_add])

theorem mul (c : Coeff k q) (x y : Vec b) :
    law E T β c x y = inc E (β (low E x) (low E y) +
      up T (Quad.pairing c (down E x) (down E y))) := rfl

@[simp] theorem low_up (x : Vec k) : low E (up E x) = 0 := by
  change (E (up E x)).1 = _
  rw [up_back]

@[simp] theorem down_inc (x : Vec d) : down E (inc E x) = 0 := by
  change (E (E.symm (x,0))).2 = _
  rw [E.apply_symm_apply]

theorem inc_mul (c : Coeff k q) (x y : Vec d) :
    law E T β c (inc E x) (inc E y) = inc E (β x y) := by simp [mul]

theorem up_mul (c : Coeff k q) (x y : Vec k) :
    law E T β c (up E x) (up E y) = inc E (up T (Quad.pairing c x y)) := by simp [mul]

theorem poly (i : LawIndex b) :
    PolyOn id (fun c : Coeff k q ↦ lawCoordinates (law E T β c) i) := by
  let x := basisVector i.1
  let y := basisVector i.2.1
  let v := fun c : Coeff k q ↦ Quad.pairing c (down E x) (down E y)
  have h := PolyOn.linear_apply (u := v) (Quad.pairing_poly _ _) (up T)
  exact PolyOn.linear_apply (u := fun c ↦ β (low E x) (low E y) + up T (v c))
    (fun j ↦ (PolyOn.const id _).add (h j)) (inc E) i.2.2

variable {T β}

theorem top (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (u : Vec q) :
    up T u ∈ powerFromOne β e := (hT _).mp (by rw [up_back])

theorem powers (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    (c : Coeff k q) (t : ℕ) :
    powerFromOne (law E T β c) (t+1) = (powerFromOne β (t+1)).map (inc E) := by
  induction t with
  | zero =>
    apply le_antisymm
    · rw [powerFromOne]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,_,rfl⟩
      have hh : powerFromOne β e ≤ powerFromOne β 1 :=
        antitone_nat_of_succ_le (powerFromOne_succ_le β) (by omega)
      exact ⟨_,Submodule.add_mem _ (law_mul_mem (low E x)
        (show low E y ∈ powerFromOne β 0 from Submodule.mem_top))
        (hh (top hT (Quad.pairing c (down E x) (down E y)))),rfl⟩
    · conv_lhs => rw [powerFromOne,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨x,y,_,rfl⟩,rfl⟩
      rw [← inc_mul E T β c]
      exact law_mul_mem _ (show inc E y ∈ powerFromOne (law E T β c) 0 from Submodule.mem_top)
  | succ t ih =>
    conv_rhs => rw [powerFromOne]
    rw [powerFromOne,ih,Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨x,_,⟨y,hy,rfl⟩,rfl⟩
      simp only [mul,low_inc,down_inc,map_zero,add_zero]
      exact ⟨_,⟨low E x,y,hy,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,y,hy,rfl⟩,rfl⟩
      exact ⟨_,_,⟨y,hy,rfl⟩,(inc_mul E T β c x y).symm⟩

theorem kill (hn : powerFromOne β (e+1) = ⊥) (x : Vec d) {y}
    (hy : y ∈ powerFromOne β e) : β x y = 0 := by
  have h := law_mul_mem x hy
  rwa [hn,Submodule.mem_bot] at h

theorem comm (hs : ∀ x y, β x y = β y x) (c : Coeff k q) (x y) :
    law E T β c x y = law E T β c y x := by
  rw [mul,mul,hs,Quad.pairing_comm]

theorem assoc (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e)
    (hs : ∀ x y, β x y = β y x) (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hn : powerFromOne β (e+1) = ⊥) (c : Coeff k q) (x y z) :
    law E T β c (law E T β c x y) z = law E T β c x (law E T β c y z) := by
  have h (u : Vec q) (v) : β (up T u) v = 0 := by rw [hs,kill hn v (top hT u)]
  simp only [mul,low_inc,down_inc,map_zero,LinearMap.zero_apply,add_zero,
    map_add,LinearMap.add_apply,h,kill hn _ (top hT _),ha]

end HilbertModality.Extra
