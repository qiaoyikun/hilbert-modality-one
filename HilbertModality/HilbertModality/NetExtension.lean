import HilbertModality.NetCocycle

/-! Lifts for ternary nets descend from their one-dimensional cubic extensions. -/
noncomputable section
namespace HilbertModality.Ternary.Net.Extension
open Module Infinitesimal
variable {β : Law 6} {D : ℂ →+ ℂ}

def split : Vec 7 ≃ₗ[ℂ] Vec 6 × ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,Vec])

def pr : Vec 7 →ₗ[ℂ] Vec 6 := (LinearMap.fst ℂ _ _).comp split.toLinearMap
def inc : Vec 6 →ₗ[ℂ] Vec 7 := split.symm.toLinearMap.comp (LinearMap.inl ℂ _ _)
def top : Vec 7 := split.symm (0,1)

@[simp] theorem retraction (x) : pr (inc x) = x := by simp [inc,pr]
@[simp] theorem pr_top : pr top = 0 := by simp [pr,top]

theorem onto : Function.Surjective pr := fun x ↦ ⟨inc x,retraction x⟩

theorem ker : LinearMap.ker pr = Submodule.span ℂ {top} := by
  apply le_antisymm
  · intro x hx
    change (split x).1 = 0 at hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(split x).2,split.injective ?_⟩
    ext <;> simp [top,hx]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr pr_top)

theorem rank : finrank ℂ (LinearMap.ker pr) = 1 := by
  have hh := pr.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at hh
  simp only [Vec,finrank_pi,Fintype.card_fin] at *
  omega

section
variable (c : Cocycle β)

def law : Law 7 :=
  LinearMap.mk₂ ℂ (fun x y ↦ inc (β (pr x) (pr y)) + c.F (pr x) (pr y) • top)
    (by intros; simp [add_smul]; abel)
    (by intros; simp [smul_add,smul_smul])
    (by intros; simp [add_smul]; abel)
    (by intros; simp [smul_add,smul_smul])

theorem mult (x y) :
    law c x y = inc (β (pr x) (pr y)) + c.F (pr x) (pr y) • top := rfl

theorem quotient : TopLayer.Respects (law c) β pr := by
  intro x y
  simp [mult]

theorem third (h : β ∈ X [1,3,3]) : powerFromOne (law c) 2 = LinearMap.ker pr := by
  apply le_antisymm
  · intro x hx
    have hm : pr x ∈ (powerFromOne (law c) 2).map pr := ⟨x,hx,rfl⟩
    rw [(quotient c).powers onto,show powerFromOne β 2 = ⊥ from h.2.2.2.1] at hm
    exact hm
  rw [ker,Submodule.span_singleton_le_iff_mem]
  obtain ⟨x,u,hu,hn⟩ := c.nonzero
  obtain ⟨y,hy,rfl⟩ : u ∈ (powerFromOne (law c) 1).map pr := by
    rwa [(quotient c).powers onto]
  have hm : law c (inc x) y ∈ powerFromOne (law c) 2 :=
    Submodule.subset_span ⟨_,_,hy,rfl⟩
  rw [mult,retraction,vanish h _ _ hu,map_zero,zero_add] at hm
  simpa [smul_smul,hn] using Submodule.smul_mem _ (c.F x (pr y))⁻¹ hm

theorem cutoff (h : β ∈ X [1,3,3]) : powerFromOne (law c) 3 = ⊥ := by
  rw [powerFromOne,third c h,eq_bot_iff]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hy,rfl⟩
  simp [mult,LinearMap.mem_ker.mp hy]

theorem member (h : β ∈ X [1,3,3]) : law c ∈ X [1,3,3,1] := by
  have ha : ∀ x y z, β (β x y) z = β x (β y z) := h.2.2.1
  have hc : ∀ x y, β x y = β y x := h.2.1
  refine ⟨by decide,?_,?_,cutoff c h,?_⟩
  · change ∀ x y : Vec 7, law c x y = law c y x
    intro x y
    rw [mult,mult,c.symm,hc]
  · change ∀ x y z : Vec 7, law c (law c x y) z = law c x (law c y z)
    intro x y z
    rw [mult,quotient c x y,mult c x,quotient c y z,ha,c.symm,c.assoc (pr x) (pr y) (pr z)]
  · intro t ht
    change t ≤ 3 at ht
    interval_cases t
    · simp [powerFromOne,radicalDim,Vec]
    · have hr := TopLayer.map_rank pr (powerFromOne (law c) 1)
        ((third c h).ge.trans (powerFromOne_succ_le _ 1))
      rw [(quotient c).powers onto,rank,
        show finrank ℂ (powerFromOne β 1) = 3 from h.2.2.2.2 1 (by decide)] at hr
      exact hr.symm
    · rw [third c h]
      exact rank
    · rw [cutoff c h,finrank_bot]
      rfl

end

theorem preserves {d : ℕ} {b : Law d} (v : Velocity b D) (n : ℕ) :
    ∀ x ∈ powerFromOne b n, v.op x ∈ powerFromOne b n := by
  induction n with
  | zero => exact fun _ _ ↦ Submodule.mem_top
  | succ n ih =>
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a,b',hb,rfl⟩ := h
      rw [v.product]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_,_,hb,rfl⟩)
        (Submodule.subset_span ⟨_,_,ih _ hb,rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul a x hx hv =>
      rw [v.scalar]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hv)

variable {c : Cocycle β}

def descend (h : β ∈ X [1,3,3]) (v : Velocity (law c) D) : Velocity β D where
  op := pr.toAddMonoidHom.comp (v.op.comp inc.toAddMonoidHom)
  scalar a x := by
    change pr (v.op (inc (a • x))) = D a • x + a • pr (v.op (inc x))
    rw [map_smul,v.scalar,map_add,map_smul,map_smul,retraction]
  product x y := by
    have he (z : Vec 7) : pr (v.op (inc (pr z))) = pr (v.op z) := by
      rw [← sub_eq_zero,← map_sub,← map_sub,← LinearMap.mem_ker,← third c h]
      exact preserves v 2 _ (by rw [third c h,LinearMap.mem_ker,map_sub,retraction,sub_self])
    have hh := he (law c (inc x) (inc y))
    rw [quotient c _ _,retraction,retraction,v.product,map_add,quotient c _ _,
      quotient c _ _,retraction,retraction] at hh
    exact hh

theorem short : ModalityAtMost [1,3,3] 1 := by
  apply upper
  intro β h D E hD hE
  obtain ⟨c⟩ := extendable h
  obtain ⟨A,ha,hm⟩ := (lawRealization [1,3,3,1]).2.1 _ (member c h)
  obtain ⟨a,b,hu,hv⟩ := positive_bound (s := 0) ha D E hD hE
  obtain ⟨v⟩ := hv.velocity hm ha.2.2.1
  exact ⟨a,b,hu,⟨descend h v⟩⟩
end HilbertModality.Ternary.Net.Extension
