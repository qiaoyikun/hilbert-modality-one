import HilbertModality.LayerQuotient

/-!
# Top products see only the linear change of generators

If a surjective homomorphism induces the matrix A on the first layer,
a fixed element in the k-th power has image modulo the next power given
by a homogeneous polynomial of degree k in A.
-/

noncomputable section
namespace HilbertModality.TopLayer
open Module

variable {d b n m q : ℕ} {β : Law d} {γ : Law b}

def low (E : Vec d ≃ₗ[ℂ] Vec n × Vec m) : Vec d →ₗ[ℂ] Vec n :=
  (LinearMap.fst ℂ _ _).comp E.toLinearMap

def inc (E : Vec d ≃ₗ[ℂ] Vec n × Vec m) : Vec n →ₗ[ℂ] Vec d :=
  E.symm.toLinearMap.comp (LinearMap.inl ℂ _ _)

@[simp] theorem low_inc (E : Vec d ≃ₗ[ℂ] Vec n × Vec m) (x : Vec n) :
    low E (inc E x) = x := by
  change (E (E.symm (x,0))).1 = _
  rw [E.apply_symm_apply]

theorem square_mul (ha : ∀ u v w, γ (γ u v) w = γ u (γ v w))
    {x y : Vec b} (hx : x ∈ powerFromOne γ 1)
    {t : ℕ} (hy : y ∈ powerFromOne γ t) :
    γ x y ∈ powerFromOne γ (t+1+1) := by
  rw [powerFromOne] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v,w,_,rfl⟩ := hu
    rw [ha]
    exact law_mul_mem v (law_mul_mem w hy)
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ c hu

variable (β γ) (U : Vec d ≃ₗ[ℂ] Vec n × Vec m) (V : Vec b ≃ₗ[ℂ] Vec n × Vec q)

def tangent (F : Vec d →ₗ[ℂ] Vec b) : Mat n n :=
  entries ((low V).comp (F.comp (inc U)))

/-- A filtered map inducing multiplication on the associated graded. -/
def OnGraded (F : Vec d →ₗ[ℂ] Vec b) : Prop :=
  (∀ t y, y ∈ powerFromOne β t → F y ∈ powerFromOne γ t) ∧
    ∀ t x y, y ∈ powerFromOne β t →
      F (β x y) - γ (F x) (F y) ∈ powerFromOne γ (t+1+1)

theorem Respects.onGraded {β : Law d} {γ : Law b} {F : Vec d →ₗ[ℂ] Vec b}
    (h : Respects β γ F) (ho : Function.Surjective F) : OnGraded β γ F := by
  constructor
  · intro t y hy
    rw [← h.powers ho]
    exact ⟨y,hy,rfl⟩
  · intro t x y _
    rw [h x y,sub_self]
    exact Submodule.zero_mem _

def GradedFormula (t : ℕ) (x : Vec d) : Prop :=
  ∃ f : Mat n n → Vec b,
    (∀ j, PolyOn id (fun a ↦ f a j)) ∧
    (∀ a (s : ℂ), f (s • a) = s^(t+1) • f a) ∧
    ∀ F : Vec d →ₗ[ℂ] Vec b, OnGraded β γ F →
      F x - f (tangent U V F) ∈ powerFromOne γ (t+1)

variable {β γ U V}

theorem graded_first (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hV : ∀ y, (V y).1 = 0 ↔ y ∈ powerFromOne γ 1)
    (x : Vec d) : GradedFormula β γ U V 0 x := by
  refine ⟨fun a ↦ inc V (applyMat a (low U x)),?_,?_,?_⟩
  · exact PolyOn.linear_apply (u := fun a ↦ applyMat a (low U x))
      (apply_poly (a := id) (v := fun _ ↦ low U x) (PolyOn.coord id) (fun _ ↦ PolyOn.const id _))
      (inc V)
  · intro a s
    have he : applyMat (s • a) (low U x) = s • applyMat a (low U x) := by
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,apply_eq,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    simp only [he,map_smul,zero_add,pow_one]
  · intro F hF
    have h : F (x - inc U (low U x)) ∈ powerFromOne γ 1 := by
      refine hF.1 _ _ ((hU _).mp ?_)
      change low U (x - inc U (low U x)) = 0
      rw [map_sub,low_inc,sub_self]
    apply (hV _).mp
    change low V _ = 0
    rw [map_sub,low_inc,tangent,entries_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    have hh : low V (F (x - inc U (low U x))) = 0 := (hV _).mpr h
    rwa [map_sub,map_sub] at hh

theorem graded_computes (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hV : ∀ y, (V y).1 = 0 ↔ y ∈ powerFromOne γ 1)
    (ha : ∀ u v w, γ (γ u v) w = γ u (γ v w)) (t : ℕ)
    {x : Vec d} (hx : x ∈ powerFromOne β t) : GradedFormula β γ U V t x := by
  induction t generalizing x with
  | zero => exact graded_first hU hV x
  | succ t ih =>
    rw [powerFromOne] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,y,hy,rfl⟩ := hz
      obtain ⟨f,hf,ht,hm⟩ := graded_first hU hV x
      obtain ⟨g,hg,hu,hn⟩ := ih hy
      refine ⟨fun a ↦ γ (f a) (g a), ?_, ?_, ?_⟩
      · exact PolyOn.law_apply (β := fun _ ↦ γ) (u := f) (v := g)
          (fun _ ↦ PolyOn.const id _) hf hg
      · intro a s
        simp only [ht, hu, map_smul, LinearMap.smul_apply, smul_smul, zero_add,pow_one]
        rw [pow_succ s (t+1)]
      · intro F hF
        let a := tangent U V F
        have hy' : F y ∈ powerFromOne γ t := by
          exact hF.1 _ _ hy
        have h := Submodule.add_mem _ (square_mul ha (hm F hF) hy')
          (law_mul_mem (f a) (hn F hF))
        have h' := hF.2 t x y hy
        rw [map_sub,LinearMap.sub_apply,map_sub] at h
        unfold a at h
        rw [sub_add_sub_cancel] at h
        exact (sub_add_sub_cancel _ _ _ : F (β x y) - γ (F x) (F y) +
          (γ (F x) (F y) - γ (f (tangent U V F)) (g (tangent U V F))) = _) ▸
            Submodule.add_mem _ h' h
    | zero =>
      refine ⟨fun _ ↦ 0, fun _ ↦ PolyOn.const id 0,fun _ _ ↦ (smul_zero _).symm, ?_⟩
      intros; simp
    | add x y _ _ hx hy =>
      obtain ⟨f,hf,ht,hm⟩ := hx
      obtain ⟨g,hg,hu,hn⟩ := hy
      refine ⟨fun a ↦ f a + g a,fun i ↦ (hf i).add (hg i),?_,?_⟩
      · intro a s; dsimp only; rw [ht,hu,smul_add]
      · intro F hF
        rw [map_add,add_sub_add_comm]
        exact Submodule.add_mem _ (hm F hF) (hn F hF)
    | smul c x _ hx =>
      obtain ⟨f,hf,ht,hm⟩ := hx
      refine ⟨fun a ↦ c • f a,fun i ↦ (PolyOn.const id c).mul (hf i),?_,?_⟩
      · intro a s; dsimp only; rw [ht,smul_comm]
      · intro F hF
        rw [map_smul,← smul_sub]
        exact Submodule.smul_mem _ c (hm F hF)

variable (β γ U V)
def Computes (t : ℕ) (x : Vec d) : Prop :=
  ∃ f : Mat n n → Vec b,
    (∀ j, PolyOn id (fun a ↦ f a j)) ∧
    (∀ a (s : ℂ), f (s • a) = s^(t+1) • f a) ∧
    ∀ F : Vec d →ₗ[ℂ] Vec b, Respects β γ F → Function.Surjective F →
      F x - f (tangent U V F) ∈ powerFromOne γ (t+1)

variable {β γ U V}

theorem first (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hV : ∀ y, (V y).1 = 0 ↔ y ∈ powerFromOne γ 1)
    (x : Vec d) : Computes β γ U V 0 x := by
  obtain ⟨f,hp,hs,h⟩ := graded_first hU hV x
  exact ⟨f,hp,hs,fun F hF ho ↦ h F (hF.onGraded ho)⟩

theorem computes (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hV : ∀ y, (V y).1 = 0 ↔ y ∈ powerFromOne γ 1)
    (ha : ∀ u v w, γ (γ u v) w = γ u (γ v w)) (t : ℕ)
    {x : Vec d} (hx : x ∈ powerFromOne β t) : Computes β γ U V t x := by
  obtain ⟨f,hp,hs,h⟩ := graded_computes hU hV ha t hx
  exact ⟨f,hp,hs,fun F hF ho ↦ h F (hF.onGraded ho)⟩

end HilbertModality.TopLayer
