import HilbertModality.ExtraLaws

/-! Recovering the added products under arbitrary algebra isomorphisms. -/
noncomputable section
namespace HilbertModality.Extra
open Module TopLayer

variable {b d p k q e : ℕ} {E : Vec b ≃ₗ[ℂ] Vec d × Vec k}
    {T : Vec d ≃ₗ[ℂ] Vec p × Vec q} {β : Law d} {c c' : Coeff k q}

def blockMap (E : Vec b ≃ₗ[ℂ] Vec d × Vec k) (g : Vec b ≃ₗ[ℂ] Vec b) :=
  (low E).comp (g.toLinearMap.comp (inc E))

def lastMap (E : Vec b ≃ₗ[ℂ] Vec d × Vec k) (g : Vec b ≃ₗ[ℂ] Vec b) :=
  (down E).comp (g.toLinearMap.comp (up E))

theorem preserves (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    {g : Vec b ≃ₗ[ℂ] Vec b} (hg : ∀ x y, g (law E T β c x y) = law E T β c' (g x) (g y))
    {i : ℕ} (hi : 1 ≤ i) {x} (hx : x ∈ powerFromOne β i) :
    low E (g (inc E x)) ∈ powerFromOne β i ∧ down E (g (inc E x)) = 0 := by
  cases i with
  | zero => omega
  | succ t =>
    have h : g (inc E x) ∈ powerFromOne (law E T β c') (t+1) := by
      have hr : Respects (law E T β c) (law E T β c') g.toLinearMap := hg
      apply (hr.onGraded g.surjective).1
      rw [powers E hT he]
      exact ⟨x,hx,rfl⟩
    rw [powers E hT he] at h
    obtain ⟨y,hy,h'⟩ := h
    rw [← h',low_inc,down_inc]
    exact ⟨hy,rfl⟩

theorem graded (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    {g : Vec b ≃ₗ[ℂ] Vec b} (hg : ∀ x y, g (law E T β c x y) = law E T β c' (g x) (g y)) :
    OnGraded β β (blockMap E g) := by
  constructor
  · rintro (_|t) y hy
    · exact Submodule.mem_top
    · exact (preserves hT he hg (by omega) hy).1
  · intro t x y hy
    change low E (g (inc E (β x y))) - β (low E (g (inc E x))) (low E (g (inc E y))) ∈ _
    rw [← inc_mul E T β c,hg,mul,low_inc,add_sub_cancel_left]
    cases t with
    | zero => exact antitone_nat_of_succ_le (powerFromOne_succ_le β) he (top hT _)
    | succ t =>
      rw [(preserves hT he hg (by omega) hy).2,map_zero,map_zero]
      exact Submodule.zero_mem _

theorem radical (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    {g : Vec b ≃ₗ[ℂ] Vec b} (hg : ∀ x y, g (law E T β c x y) = law E T β c' (g x) (g y))
    (z : Vec k) (x : Vec d) : β (low E (g (up E z))) x ∈ powerFromOne β e := by
  obtain ⟨y,hy⟩ := g.surjective (inc E x)
  have hh := congrArg (low E) (hg (up E z) y)
  rw [hy,mul,mul,low_up,down_up,down_inc,low_inc,low_inc,map_zero,LinearMap.zero_apply,
    zero_add,map_zero,map_zero,add_zero] at hh
  rw [← hh]
  exact (preserves hT he hg (by omega) (top hT _)).1

theorem recover (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    (hs : ∀ x y, β x y = β y x) (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hn : powerFromOne β (e+1) = ⊥)
    (hi : ∀ x, (∀ y, β x y ∈ powerFromOne β 2) → x ∈ powerFromOne β 1)
    {g : Vec b ≃ₗ[ℂ] Vec b} (hg : ∀ x y, g (law E T β c x y) = law E T β c' (g x) (g y))
    (x y : Vec k) :
    Quad.pairing c' x y =
      down T (blockMap E g (up T (Quad.pairing c
        (lastMap E g.symm x) (lastMap E g.symm y)))) := by
  have hgs (x y) : g.symm (law E T β c' x y) = law E T β c (g.symm x) (g.symm y) := by
    apply g.injective
    rw [g.apply_symm_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  let r := fun x ↦ low E (g.symm (up E x))
  have hr (x y) : β (r x) y ∈ powerFromOne β e := radical hT he hgs x y
  have hy : r y ∈ powerFromOne β 1 :=
    hi _ fun u ↦ antitone_nat_of_succ_le (powerFromOne_succ_le β) he (hr y u)
  have hz : β (r x) (r y) = 0 := by
    generalize r y = w at hy ⊢
    rw [powerFromOne] at hy
    induction hy using Submodule.span_induction with
    | mem a h =>
      obtain ⟨u,v,_,rfl⟩ := h
      rw [← ha,hs,kill hn _ (hr x u)]
    | zero => rw [map_zero]
    | add _ _ _ _ h h' => rw [map_add,h,h',zero_add]
    | smul _ _ _ h => rw [map_smul,h,smul_zero]
  have hh := hg (g.symm (up E x)) (g.symm (up E y))
  unfold r at hz
  rw [g.apply_symm_apply,g.apply_symm_apply,up_mul,mul,hz,zero_add] at hh
  have hm := congrArg (down T ∘ low E) hh
  simp only [Function.comp_apply,low_inc,down_up] at hm
  exact hm.symm

end HilbertModality.Extra
