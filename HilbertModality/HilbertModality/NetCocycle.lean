import HilbertModality.NetTail

/-! Every ternary net admits a nonzero cubic prolongation. -/
noncomputable section
namespace HilbertModality.Ternary.Net.Extension
open Module Infinitesimal
variable {β : Law 6}

abbrev Pairing (n : ℕ) := Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] ℂ

def coord (B : Law 3) (i j k : Fin 3) : Pairing 3 →ₗ[ℂ] ℂ where
  toFun f := f (basisVector i) (B (basisVector j) (basisVector k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- There are only eight independent symmetry conditions on nine coefficients. -/
def constraints (B : Law 3) : Pairing 3 →ₗ[ℂ] Vec 8 :=
  let c := coord B
  LinearMap.pi ![c 0 0 1 - c 1 0 0, c 1 1 0 - c 0 1 1, c 0 0 2 - c 2 0 0,
    c 2 2 0 - c 0 2 2, c 1 1 2 - c 2 1 1, c 2 2 1 - c 1 2 2,
    c 0 1 2 - c 1 0 2, c 0 1 2 - c 2 0 1]

theorem kernel (B : Law 3) : ∃ f ∈ LinearMap.ker (constraints B), f ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp [Pairing,finrank_linearMap,Vec]))

section
variable {B : Law 3} {f : Pairing 3}

theorem on_basis (hs : ∀ x y, B x y = B y x) (hf : f ∈ LinearMap.ker (constraints B))
    (i j k : Fin 3) :
    f (basisVector i) (B (basisVector j) (basisVector k)) =
      f (basisVector k) (B (basisVector i) (basisVector j)) := by
  have he (a : Fin 8) := congrFun (LinearMap.mem_ker.mp hf) a
  have a := he 0
  have b := he 1
  have c := he 2
  have d := he 3
  have e := he 4
  have g := he 5
  have h := he 6
  have l := he 7
  have r := hs (basisVector 1) (basisVector 0)
  have s := hs (basisVector 2) (basisVector 0)
  have t := hs (basisVector 2) (basisVector 1)
  simp [constraints,coord,sub_eq_zero,r,s,t] at a b c d e g h l
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [r,s,t,← a,← b,← c,← d,← e,← g,← h,← l]

end

theorem pairing (B : Law 3) (hs : ∀ x y, B x y = B y x) :
    ∃ f : Pairing 3, f ≠ 0 ∧ ∀ x y z, f x (B y z) = f z (B x y) := by
  obtain ⟨f,hf,hn⟩ := kernel B
  refine ⟨f,hn,fun x y z ↦ ?_⟩
  suffices he : ∀ x y (k : Fin 3),
      f x (B y (basisVector k)) = f (basisVector k) (B x y) by
    rw [← TopLayer.expand z]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,he]
  intro x y k
  suffices he : ∀ x (j : Fin 3),
      f x (B (basisVector j) (basisVector k)) = f (basisVector k) (B x (basisVector j)) by
    rw [← TopLayer.expand y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,he]
  intro x j
  rw [← TopLayer.expand x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (on_basis hs hf i j k)

structure Cocycle (β : Law 6) where
  F : Pairing 6
  symm : ∀ x y, F x y = F y x
  assoc : ∀ x y z, F x (β y z) = F z (β x y)
  nonzero : ∃ x u, u ∈ powerFromOne β 1 ∧ F x u ≠ 0

abbrev Split := Vec 6 ≃ₗ[ℂ] Vec 3 × Vec 3

def includeLeft (e : Split) : Vec 3 →ₗ[ℂ] Vec 6 :=
  e.symm.toLinearMap.comp (LinearMap.inl ℂ _ _)

def compress (e : Split) (β : Law 6) : Law 3 :=
  let a := includeLeft e
  LinearMap.mk₂ ℂ (fun x y ↦ (e (β (a x) (a y))).2)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def pull (e : Split) (f : Pairing 3) : Pairing 6 :=
  LinearMap.mk₂ ℂ (fun x y ↦ f (e x).1 (e y).2 + f (e y).1 (e x).2)
    (by intros; simp; abel) (by intros; simp [mul_add])
    (by intros; simp; abel) (by intros; simp [mul_add])

theorem vanish (h : β ∈ X [1,3,3]) (x u) (hu : u ∈ powerFromOne β 1) :
    β x u = 0 := by
  have hm : β x u ∈ powerFromOne β 2 := Submodule.subset_span ⟨x,u,hu,rfl⟩
  rwa [show powerFromOne β 2 = ⊥ from h.2.2.2.1, Submodule.mem_bot] at hm

theorem extendable (h : β ∈ X [1,3,3]) : Nonempty (Cocycle β) := by
  obtain ⟨e,he⟩ := TopLayer.decomposition (powerFromOne β 1)
    (show finrank ℂ (powerFromOne β 1) = 3 from h.2.2.2.2 1 (by decide)) (p := 3) rfl
  have hc : ∀ x y, β x y = β y x := h.2.1
  have hu (x y) : (e (β x y)).1 = 0 :=
    (he _).mpr (Submodule.subset_span ⟨x,y,Submodule.mem_top,rfl⟩)
  have hh (x y) : β x (includeLeft e (e y).1) = β x y := by
    rw [← sub_eq_zero,← map_sub]
    exact vanish h _ _ ((he _).mp (by simp [includeLeft]))
  have ht (x y) : compress e β (e x).1 (e y).1 = (e (β x y)).2 := by
    change (e (β (includeLeft e (e x).1) (includeLeft e (e y).1))).2 = _
    rw [hh,hc,hh,hc]
  obtain ⟨f,hf,ha⟩ := pairing (compress e β) (fun x y ↦
    congrArg (fun a ↦ (e a).2) (hc (includeLeft e x) (includeLeft e y)))
  refine ⟨pull e f, fun _ _ ↦ add_comm _ _, ?_, ?_⟩
  · intro x y z
    simpa [pull,hu,ht] using ha (e x).1 (e y).1 (e z).1
  · by_contra! hn
    apply hf
    refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
    simpa [pull] using hn (e.symm (a,0)) (e.symm (0,b)) ((he _).mp (by simp))
end HilbertModality.Ternary.Net.Extension
