import HilbertModality.WeightLead

/-! An arbitrary change of radical basis is triangular to leading weight.
The relation x^b z = 0 excludes a pure term of any weight at most r in Z. -/
noncomputable section
namespace HilbertModality.Binary.Wt
open Module
variable {e b d r : ℕ} {B : Frame e b d} {c c' : ℂ} {g : Vec d ≃ₗ[ℂ] Vec d}

theorem P_nonzero (B : Frame e b d) {i : ℕ} (hi : i < e) : P B i ≠ 0 := by
  rw [show P B i = _ from P_fin B ⟨i,hi⟩]
  exact B.ne_zero _

theorem P_coeff {a : ℂ} {i : ℕ} (hi : i < e) (ha : a • P B i ∈ F B r (i+1+1)) :
    a = 0 := by
  have he := entry B ha (a := .inl ⟨i,hi⟩) (by simp [wt])
  rw [show P B i = _ from P_fin B ⟨i,hi⟩] at he
  simpa using he

variable (h : Fits e b r)
  (hg : ∀ u v, g (law B r c u v) = law B r c' (g u) (g v))
include h hg

theorem pure_change :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i) := by
  have hr := h.lo
  have he := h.end_le
  have hu : g (P B 0) ∈ F B r (0+1) := by rw [first B (by omega)];trivial
  obtain ⟨a,u,hu',hp⟩ := peel (by omega) hu
  rw [hu' (by omega),zero_smul,add_zero] at hp
  have pow (i : ℕ) : Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i) := by
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      have h1 := ih.mul hp c' h
      rw [← hg] at h1
      simp only [pp,Nat.add_zero,map_smul,LinearMap.smul_apply,smul_smul] at h1
      rw [pow_succ' a (i+1)]
      exact h1
  refine ⟨a,?_,pow⟩
  intro ha
  have hend := pow (e-1)
  rw [ha,zero_pow (by omega : e-1+1 ≠ 0),zero_smul] at hend
  have hz := hend.eq_zero
  rw [show e-1+1=e by omega,last B (by omega),Submodule.mem_bot] at hz
  exact P_nonzero B (by omega : e-1 < e) (g.injective (by rw [hz,map_zero]))

theorem mixed_change {a : ℂ} (ha : a ≠ 0)
    (hp : ∀ i, Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i)) :
    ∃ z : ℂ, Lead B r r (g (M B 0)) (z • M B 0) := by
  have hr := h.lo
  have hb := h.mid
  have he := h.end_le
  have step (i : ℕ) (hi : i+1 ≤ r) (hu : g (M B 0) ∈ F B r (i+1)) :
      ∃ z : ℂ, (i+1 ≠ r → z = 0) ∧ Lead B r (i+1) (g (M B 0)) (z • M B 0) := by
    obtain ⟨u,z,hz,hl⟩ := peel hi hu
    have h1 := (hp (b-1)).mul hl c' h
    rw [← hg,pm B c h,show b-1+0+1=b by omega,M_zero B le_rfl,map_zero,
      map_smul,LinearMap.smul_apply,map_add,map_smul,map_smul,pm B c' h,
      show b-1+0+1=b by omega,M_zero B le_rfl,smul_zero,add_zero,pp,smul_smul,
      show b-1+i+1=b+i by omega,show b+(i+1)=b+i+1 by omega] at h1
    have hu0 : u = 0 := (mul_eq_zero.mp (P_coeff (by omega) h1.zero)).resolve_left
      (pow_ne_zero _ ha)
    rw [hu0,zero_smul,zero_add] at hl
    exact ⟨z,hz,hl⟩
  have high (i : ℕ) (hi : i+1 ≤ r) : g (M B 0) ∈ F B r (i+1) := by
    induction i with
    | zero => rw [first B (by omega)];trivial
    | succ i ih =>
      obtain ⟨z,hz,hl⟩ := step i (by omega) (ih (by omega))
      rw [hz (by omega),zero_smul] at hl
      exact hl.eq_zero
  obtain ⟨z,_,hl⟩ := step (r-1) (by omega) (high _ (by omega))
  rw [show r-1+1=r by omega] at hl
  exact ⟨z,hl⟩

end HilbertModality.Binary.Wt
