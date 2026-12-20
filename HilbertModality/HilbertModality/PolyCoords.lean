import HilbertModality.Compatible
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Polynomial dependence of incidence coordinates and change-of-basis matrices. -/

noncomputable section
namespace HilbertModality

/-- A polynomial in the coordinates x, restricted to the parameter set Ω. -/
def PolyOn {Ω ι : Type} (x : Ω → ι → ℂ) (f : Ω → ℂ) : Prop :=
  ∃ p : MvPolynomial ι ℂ, ∀ t, f t = MvPolynomial.eval (x t) p

namespace PolyOn

variable {Ω ι : Type} {x : Ω → ι → ℂ} {f g : Ω → ℂ}

theorem const (x : Ω → ι → ℂ) (c : ℂ) : PolyOn x (fun _ ↦ c) :=
  ⟨MvPolynomial.C c, fun _ ↦ (MvPolynomial.eval_C _).symm⟩

theorem coord (x : Ω → ι → ℂ) (i : ι) : PolyOn x (fun t ↦ x t i) :=
  ⟨MvPolynomial.X i, fun _ ↦ (MvPolynomial.eval_X _).symm⟩

theorem congr (hf : PolyOn x f) (he : ∀ t, f t = g t) : PolyOn x g :=
  (funext he : f = g) ▸ hf

theorem add (hf : PolyOn x f) (hg : PolyOn x g) : PolyOn x (fun t ↦ f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p + q,fun t ↦ by simp only [map_add, hp, hq]⟩

theorem sub (hf : PolyOn x f) (hg : PolyOn x g) : PolyOn x (fun t ↦ f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p - q,fun t ↦ by simp only [map_sub, hp, hq]⟩

theorem mul (hf : PolyOn x f) (hg : PolyOn x g) : PolyOn x (fun t ↦ f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p * q,fun t ↦ by simp only [map_mul, hp, hq]⟩

theorem pow (hf : PolyOn x f) (n : ℕ) : PolyOn x (fun t ↦ f t ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p ^ n,fun t ↦ by simp only [map_pow, hp]⟩

theorem sum {κ : Type} [Fintype κ] {f : Ω → κ → ℂ}
    (h : ∀ i, PolyOn x (fun t ↦ f t i)) : PolyOn x (fun t ↦ ∑ i, f t i) := by
  choose p hp using h
  exact ⟨∑ i, p i,fun t ↦ by simp only [MvPolynomial.eval_sum, hp]⟩

theorem matrix {κ : Type} [Fintype κ] [DecidableEq κ] {M : Ω → Matrix κ κ ℂ}
    (h : ∀ i j, PolyOn x (fun t ↦ M t i j)) :
    ∃ P : Matrix κ κ (MvPolynomial ι ℂ), ∀ t, M t = (MvPolynomial.eval (x t)).mapMatrix P := by
  choose p hp using h
  exact ⟨Matrix.of p, fun t ↦ Matrix.ext fun i j ↦ hp i j t⟩

theorem det {κ : Type} [Fintype κ] [DecidableEq κ] {M : Ω → Matrix κ κ ℂ}
    (h : ∀ i j, PolyOn x (fun t ↦ M t i j)) : PolyOn x (fun t ↦ (M t).det) := by
  obtain ⟨P,hp⟩ := matrix h
  exact ⟨P.det,fun t ↦ by simp only [hp, RingHom.map_det]⟩

theorem adjugate {κ : Type} [Fintype κ] [DecidableEq κ] {M : Ω → Matrix κ κ ℂ}
    (h : ∀ i j, PolyOn x (fun t ↦ M t i j)) (i j : κ) :
    PolyOn x (fun t ↦ (M t).adjugate i j) := by
  obtain ⟨P,hp⟩ := matrix h
  exact ⟨P.adjugate i j,fun t ↦ by
    change (M t).adjugate i j = _
    rw [hp, ← RingHom.map_adjugate]
    rfl⟩

theorem law_apply {d : ℕ} {β : Ω → Law d} {u v : Ω → Vec d}
    (hb : ∀ i, PolyOn x (fun t ↦ lawCoordinates (β t) i))
    (hu : ∀ i, PolyOn x (fun t ↦ u t i)) (hv : ∀ i, PolyOn x (fun t ↦ v t i))
    (k : Fin d) : PolyOn x (fun t ↦ β t (u t) (v t) k) := by
  have expand (w : Vec d) : ∑ j, w j • basisVector j = w := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr w
  have h : PolyOn x (fun t ↦ ∑ i, u t i * ∑ j, v t j * lawCoordinates (β t) (i,j,k)) :=
    sum (f := fun t i ↦ u t i * ∑ j, v t j * lawCoordinates (β t) (i,j,k))
      (fun i ↦ (hu i).mul (sum (f := fun t j ↦ v t j * lawCoordinates (β t) (i,j,k))
        (fun j ↦ (hv j).mul (hb (i,j,k)))))
  refine h.congr fun t ↦ ?_
  conv_rhs => rw [← expand (u t), ← expand (v t)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lawCoordinates, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

end PolyOn

/-- Multiplication by a variable recursively determines all coordinates of
a compatible map by polynomials in the law, generators and value on 1. -/
theorem polyOn_bottom {H : HF} {Ω ι : Type} (x : Ω → ι → ℂ)
    (β : Ω → Law (radicalDim H)) (L : Ω → BottomMap H)
    (hc : ∀ t, Compatible H (β t) (L t))
    (hb : ∀ i, PolyOn x (fun t ↦ lawCoordinates (β t) i))
    (hv : ∀ i j, PolyOn x (fun t ↦ L t (varT H i) j))
    (h1 : ∀ j, PolyOn x (fun t ↦ L t 1 j))
    (a : Trunc H) (j : Fin (radicalDim H)) : PolyOn x (fun t ↦ L t a j) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) a
  let q := Ideal.Quotient.mkₐ ℂ (cutoff H)
  change PolyOn x (fun t ↦ L t (q p) j)
  induction p using MvPolynomial.induction_on generalizing j with
  | C c =>
    change PolyOn x (fun t ↦ L t (q (algebraMap ℂ (Poly _) c)) j)
    refine ((PolyOn.const x c).mul (h1 j)).congr fun t ↦ ?_
    rw [q.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
    rfl
  | add p r hp hr =>
    refine ((hp j).add (hr j)).congr fun t ↦ ?_
    rw [map_add, map_add]
    rfl
  | mul_X p i hp =>
    let d := aug H (q p)
    have hu (k) : PolyOn x (fun t ↦ (L t (q p) - d • L t 1) k) :=
      (hp k).sub ((PolyOn.const x d).mul (h1 k))
    have h := PolyOn.law_apply (β := β) (u := fun t ↦ L t (q p) - d • L t 1)
      (v := fun t ↦ L t (varT H i)) hb hu (hv i) j
    refine (h.add ((PolyOn.const x d).mul (hv i j))).congr fun t ↦ ?_
    rw [map_mul q]
    change _ = L t (q p * varT H i) j
    rw [(hc t).mul_right _ _ (varT_mem H i)]
    rfl

end HilbertModality
