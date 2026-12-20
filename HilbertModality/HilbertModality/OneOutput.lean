import HilbertModality.Small
import Mathlib.LinearAlgebra.QuadraticForm.Complex

/-! Recovering commutative laws from their square maps and classifying a single quadratic output. -/

noncomputable section

namespace HilbertModality

/-- Polarization identifies any two commutative laws with the same square table. -/
theorem orbit_of_square_table {d : ℕ} {β γ : Law d} {V : Type}
    [AddCommGroup V] [Module ℂ V] (q : V → V)
    (hb : ∀ u v, β u v = β v u) (hc : ∀ u v, γ u v = γ v u)
    (hβ : ∃ f : V ≃ₗ[ℂ] Vec d, ∀ v, β (f v) (f v) = f (q v))
    (hγ : ∃ g : V ≃ₗ[ℂ] Vec d, ∀ v, γ (g v) (g v) = g (q v)) :
    γ ∈ lawOrbit β := by
  obtain ⟨f,hf⟩ := hβ
  obtain ⟨g,hg⟩ := hγ
  let e := f.symm.trans g
  have he (v : V) : e (f v) = g v := by simp [e]
  have hs (x : Vec d) : e (β x x) = γ (e x) (e x) := by
    obtain ⟨v,rfl⟩ := f.surjective x
    rw [hf, he, he, hg]
  refine ⟨e, ?_⟩
  intro u v
  have h := hs (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [hb v u, hc (e v) (e u), hs u, hs v] at h
  apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
  rw [two_smul ℂ, two_smul ℂ]
  apply add_left_cancel (a := γ (e u) (e u))
  apply add_right_cancel (b := γ (e v) (e v))
  simpa only [add_assoc] using h

/-- When the third power vanishes, a normal form for the quadratic
map from a complement to the square gives a table for the entire law. -/
theorem square_table_of_cube_zero {d : ℕ} {β : Law d} {V W ι : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (q : ι → V → W)
    (hs : ∀ u v, β u v = β v u) (h₂ : powerFromOne β 2 = ⊥)
    (h₁ : Module.finrank ℂ (powerFromOne β 1) = Module.finrank ℂ W)
    (hd : Module.finrank ℂ V + Module.finrank ℂ W = d)
    (reduce : ∀ Q : QuadraticMap ℂ V W, ∃ (w : ι) (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W),
      ∀ v, Q (g v) = h (q w v)) :
    ∃ (w : ι) (f : (W × V) ≃ₗ[ℂ] Vec d), ∀ v, β (f v) (f v) = f (q w v.2, 0) := by
  let P := powerFromOne β 1
  obtain ⟨U, hu⟩ := P.exists_isCompl
  have hd' := Submodule.finrank_add_eq_of_isCompl hu
  rw [show Module.finrank ℂ P = _ from h₁, show Module.finrank ℂ (Vec d) = d by simp [Vec]] at hd'
  let e : W ≃ₗ[ℂ] P := LinearEquiv.ofFinrankEq _ _ h₁.symm
  let k : V ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ (by omega)
  let p := e.symm.toLinearMap.comp (P.linearProjOfIsCompl U hu)
  let i := U.subtype.comp k.toLinearMap
  let Q := p.compQuadraticMap ((LinearMap.BilinMap.toQuadraticMap β).comp i)
  obtain ⟨w,g₀,h,hg⟩ := reduce Q
  let g := g₀.trans k
  let f := ((h.trans e).prodCongr g).trans (P.prodEquivOfIsCompl U hu)
  have hz (u : Vec d) (z : P) : β u z.val = 0 := by
    have hm : β u z.val ∈ powerFromOne β 2 := by
      rw [powerFromOne]
      exact Submodule.subset_span ⟨u, z.val, z.property, rfl⟩
    rw [h₂] at hm
    exact hm
  have hz' (z : P) (u : Vec d) : β z.val u = 0 := (hs _ _).trans (hz u z)
  refine ⟨w, f, ?_⟩
  intro v
  have hf (z : W × V) : f z = (e (h z.1)).val + (g z.2).val := rfl
  rw [hf, hf]
  simp only [map_add, LinearMap.add_apply, hz', hz, zero_add, add_zero, map_zero,
    Submodule.coe_zero]
  have hm : β (g v.2).val (g v.2).val ∈ P := by
    unfold P
    rw [powerFromOne]
    exact Submodule.subset_span ⟨_, _, Submodule.mem_top, rfl⟩
  let a : P := ⟨_, hm⟩
  have hp : e.symm a = h (q w v.2) := by
    rw [← hg]
    change e.symm a = e.symm (P.linearProjOfIsCompl U hu a.val)
    rw [Submodule.linearProjOfIsCompl_apply_left]
  exact congrArg Subtype.val (e.symm_apply_eq.mp hp)

namespace OneOutput

open QuadraticMap

variable {n : ℕ}

def form (w : Fin n → Bool) : QuadraticForm ℂ (Vec n) :=
  weightedSumSquares ℂ (fun i ↦ if w i then 1 else 0 : Fin n → ℂ)

theorem diagonalize {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (Q : QuadraticForm ℂ U) (h : Module.finrank ℂ U = n) :
    ∃ (w : Fin n → Bool) (g : Vec n ≃ₗ[ℂ] U), ∀ v, Q (g v) = form w v := by
  classical
  subst n
  obtain ⟨w, ⟨f⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  let e := (f.trans (QuadraticForm.isometryEquivSumSquares w)).symm
  refine ⟨fun i ↦ decide (w i ≠ 0), e.toLinearEquiv, ?_⟩
  intro v
  simpa only [form, decide_eq_true_eq, ite_not] using e.map_app v

private def Normal (β : Law (n + 1)) (w : Fin n → Bool) : Prop :=
  ∃ g : (ℂ × Vec n) ≃ₗ[ℂ] Vec (n + 1), ∀ v, β (g v) (g v) = g (form w v.2, 0)

private theorem normal {β : Law (n + 1)} (hs : ∀ u v, β u v = β v u)
    (h1 : Module.finrank ℂ (powerFromOne β 1) = 1) (h2 : powerFromOne β 2 = ⊥) :
    ∃ w : Fin n → Bool, Normal β w := by
  refine square_table_of_cube_zero (fun (w : Fin n → Bool) (v : Vec n) ↦ form w v)
    hs h2 (by simpa using h1)
    (by simp [Vec]) fun Q ↦ ?_
  obtain ⟨w,g,hg⟩ := diagonalize Q (by simp [Vec] : Module.finrank ℂ (Vec n) = n)
  exact ⟨w,g,LinearEquiv.refl ℂ ℂ,hg⟩

private theorem normal_orbit {β γ : Law (n + 1)} {w : Fin n → Bool}
    (hb : ∀ u v, β u v = β v u) (hc : ∀ u v, γ u v = γ v u)
    (hβ : Normal β w) (hγ : Normal γ w) : γ ∈ lawOrbit β := by
  exact orbit_of_square_table (fun v : ℂ × Vec n ↦ (form w v.2, 0)) hb hc hβ hγ

end OneOutput

open OneOutput in
theorem oneOutput_finite (n : ℕ) : FinitelyManyClasses [1,n,1] := by
  let T := X [1,n,1]
  have hn (β : T) : ∃ w : Fin n → Bool, Normal β.val w := by
    have h := β.property
    apply normal h.2.1 _ h.2.2.2.1
    exact h.2.2.2.2 1 (show 1 ≤ 2 by decide)
  apply (finitelyManyClasses_iff_finiteLawOrbits _).mpr
  exact law_representatives Normal hn fun hb hc ↦ normal_orbit hb.2.1 hc.2.1

end HilbertModality
