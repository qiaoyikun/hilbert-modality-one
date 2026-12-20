import HilbertModality.LayerProducts
import HilbertModality.ScalingBound

/-!
# Isomorphisms among the quotients

On a fixed isomorphism class every quotient matrix is a polynomial in
the two matrices acting on the first and last powers. A scalar on the
first layer acts by its e-th power on the last, saving one parameter.
-/

noncomputable section
namespace HilbertModality.TopLayer

open Module
variable {d b n m q p e u v : ℕ} {β : Law d} {γ : Law b} {E : Vec d ≃ₗ[ℂ] Vec p × Vec m}
variable {U : Vec d ≃ₗ[ℂ] Vec n × Vec u} {V : Vec b ≃ₗ[ℂ] Vec n × Vec v}
variable {T : Vec b ≃ₗ[ℂ] Vec p × Vec q}

theorem top_polynomials (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hV : ∀ y, (V y).1 = 0 ↔ y ∈ powerFromOne γ 1)
    (hE : ∀ x, (E x).1 = 0 ↔ x ∈ powerFromOne β e)
    (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne γ e)
    (ha : ∀ x y z, γ (γ x y) z = γ x (γ y z)) (hn : powerFromOne γ (e+1) = ⊥)
    (i : Fin m) :
    ∃ f : Mat n n → Vec q,
      (∀ j, PolyOn id (fun a ↦ f a j)) ∧
      (∀ a (s : ℂ), f (s • a) = s^(e+1) • f a) ∧
      ∀ F : Vec d →ₗ[ℂ] Vec b, Respects β γ F → Function.Surjective F →
        up T (f (tangent U V F)) = F (up E (basisVector i)) := by
  have hx : up E (basisVector i) ∈ powerFromOne β e :=
    (hE _).mp (by rw [up_back])
  obtain ⟨a,hp,hs,he⟩ := computes hU hV ha e hx
  refine ⟨fun z ↦ down T (a z), PolyOn.linear_apply (u := a) hp (down T), ?_, ?_⟩
  · intro z t
    simp only [hs,map_smul]
  · intro F hF hsur
    have h := he F hF hsur
    rw [hn,Submodule.mem_bot,sub_eq_zero] at h
    have hzero : (T (F (up E (basisVector i)))).1 = 0 := by
      apply (hT _).mpr
      rw [← hF.powers hsur]
      exact ⟨_,hx,rfl⟩
    dsimp only
    rw [← h]
    apply T.injective
    rw [up_back]
    exact Prod.ext hzero.symm rfl

abbrev Indices (n q : ℕ) := (Fin n × Fin n) ⊕ (Fin q × Fin q)

def parametrization (f : Fin m → Mat n n → Vec q) (z : Indices n q → ℂ) : Mat m q :=
  fun ij ↦ applyMat (z ∘ Sum.inr) (f ij.1 (z ∘ Sum.inl)) ij.2

theorem weighted (f : Fin m → Mat n n → Vec q)
    (hs : ∀ i a (s : ℂ), f i (s • a) = s^(e+1) • f i a)
    (z : Indices n q → ℂ) (s : ℂ) (hs' : s ≠ 0) :
    parametrization f (Sum.elim (fun i ↦ s * z (.inl i))
      (fun i ↦ (s^(e+1))⁻¹ * z (.inr i))) = parametrization f z := by
  funext ⟨i,j⟩
  change applyMat ((s^(e+1))⁻¹ • (z ∘ Sum.inr)) (f i (s • (z ∘ Sum.inl))) j = _
  rw [hs,apply_eq]
  unfold parametrization
  rw [apply_eq]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (pow_ne_zero _ hs'),one_mul]

theorem param_poly (f : Fin m → Mat n n → Vec q)
    (hp : ∀ i j, PolyOn id (fun a ↦ f i a j)) (ij : Fin m × Fin q) :
    PolyOn id (fun z ↦ parametrization f z ij) := by
  refine apply_poly (a := fun z ↦ z ∘ Sum.inr) (v := fun z ↦ f ij.1 (z ∘ Sum.inl))
    (fun k ↦ PolyOn.coord id (Sum.inr k)) ?_ _
  intro j
  obtain ⟨r,hr⟩ := hp ij.1 j
  exact (PolyOn.eval (y := fun z ↦ z ∘ Sum.inl) (fun k ↦ PolyOn.coord id (Sum.inl k)) r).congr
    (fun z ↦ (hr _).symm)

theorem bound (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hV : ∀ y, (V y).1 = 0 ↔ y ∈ powerFromOne γ 1)
    (hE : ∀ x, (E x).1 = 0 ↔ x ∈ powerFromOne β e)
    (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne γ e)
    (hs : ∀ x y, β x y = β y x) (hn : powerFromOne β (e+1) = ⊥)
    (ha : ∀ x y z, γ (γ x y) z = γ x (γ y z)) (hz : powerFromOne γ (e+1) = ⊥)
    (D : Vec b ≃ₗ[ℂ] Vec p × Vec q) (hq : 0 < q) :
    affineDim {c ∈ full m q | law E D β c ∈ lawOrbit γ} ≤ natDim (n*n + q*q - 1) := by
  classical
  choose f hf hscale he using top_polynomials hU hV hE hT ha hz
  have hbound := affineDim_weighted_scaling (e+1) (parametrization f)
    (param_poly f hf) (weighted f hscale)
  simp only [Fintype.card_prod,Fintype.card_fin] at hbound
  refine (affineDim_mono ?_).trans hbound
  rintro c ⟨hc,hc'⟩
  obtain ⟨g,hg⟩ := lawOrbit_symm hc'
  let F := g.toLinearMap.comp (project E D c)
  have hF : Respects β γ F := by
    intro x y
    change g (project E D c (β x y)) = _
    rw [respects (D := D) hE hs hn c x y, hg]
    rfl
  have hsur : Function.Surjective F := g.surjective.comp (onto E D hc)
  let A := tangent U V F
  let B := (down D).comp (g.symm.toLinearMap.comp (up T))
  have hb (i : Fin m) : B (f i A) = applyMat c (basisVector i) := by
    change down D (g.symm (up T (f i (tangent U V F)))) = _
    rw [he i F hF hsur]
    change down D (g.symm (g (project E D c (up E (basisVector i))))) = _
    rw [g.symm_apply_apply,project_up,down_up]
  have hA : ∃ i, A i ≠ 0 := by
    by_contra! h
    have hA : A = 0 := funext h
    have hzero : applyMat c = 0 := by
      apply LinearMap.ext
      intro x
      rw [← expand x,map_sum]
      change _ = (0 : Vec q)
      apply Finset.sum_eq_zero
      intro i _
      have hf0 := hscale i A 0
      simp only [zero_smul,zero_pow (Nat.succ_ne_zero _)] at hf0
      rw [map_smul,← hb,hA,hf0,map_zero,smul_zero]
    let i : Fin q := ⟨0,hq⟩
    obtain ⟨x,hx⟩ := hc (basisVector i)
    rw [hzero] at hx
    simpa [basisVector] using congrFun hx i
  refine ⟨Sum.elim A (entries B),hA,?_⟩
  funext ⟨i,j⟩
  change applyMat (entries B) (f i A) j = _
  rw [entries_apply,hb,apply_basis]

end HilbertModality.TopLayer
