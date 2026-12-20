import HilbertModality.LabeledCover
import HilbertModality.FanParameters

/-! A finite ambiguity in the parameters suffices after the points have been labelled. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {r k n d : ℕ}

open Lex

theorem scale_pow {x y c : ℂ} {m l e r : ℕ} (hc : c ≠ 0)
    (hm : l < m) (hp : c ^ m = c ^ l)
    (he : c ^ e * x = c ^ r * y) : x^(m-l) = y^(m-l) := by
  have hh : c ^ (m-l) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero l hc)
    rw [← pow_add,Nat.sub_add_cancel hm.le,one_mul,hp]
  have hw := congrArg (· ^ (m-l)) he
  dsimp only at hw
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm e,mul_comm r,pow_mul,pow_mul,
    hh,one_pow,one_pow,one_mul,one_mul] at hw
  exact hw

theorem powers_zero (t : Vec k) (hr : 0 < r) :
    affineDim {s : Vec k | ∀ i, s i ^ r = t i ^ r} ≤ natDim 0 := by
  apply affineDim_le_zero_of_finite
  have hf (i : Fin k) : {x : ℂ | x ^ r = t i ^ r}.Finite := by
    simpa only [← Polynomial.mem_nthRootsFinset hr,Finset.setOf_mem] using
      (Polynomial.nthRootsFinset r (t i ^ r)).finite_toSet
  exact Set.Finite.pi' (t := fun i ↦ {x : ℂ | x ^ r = t i ^ r}) hf

theorem Fan.power_bound {R : System} {b : ℕ} {p : ℕ → Point}
    {f : Vec k → ℕ → Row} (h : Fan H R r d b p)
    (he : ∀ x, Edit R d b (f x)) (hp : ∀ i a, PolyOn id fun x ↦ f x i a)
    (hl : R 1 = plain (box n 1)) (ha : ∀ i, i < b → Active n (p i))
    {m : ℕ} (hm : 0 < m)
    (hi : ∀ s t, ∀ B : Model H (rays H R r p (f s)), ∀ C : Model H (rays H R r p (f t)),
      ∀ u : Arrow B C, ∀ A : Subst n, u.Has A →
      (∀ i : Fin b, ∃ c : ℂ, c ≠ 0 ∧ act A (p i.val) = c • p i.val) →
        ∀ i, s i ^ m = t i ^ m) :
    ModalityAtLeast H k := by
  let P : Set (Vec k) := Set.univ
  let Q := fun (_ : P) (i : Fin b) ↦ p i.val
  refine labeled_cover (k := 0) (P := P) constructible_univ (fun x _ ↦ h.valid (he x))
    (h.vary (fun x _ ↦ he x) hp) ?_ (fun _ ↦ h.first hl _)
    (fun s B ↦ h.letters (he s.val) hl B) Q (fun _ i ↦ ha _ i.isLt) Q ?_
    (fun t ↦ {x : Vec k | ∀ i, x i ^ m = t.val i ^ m}) (fun t ↦ powers_zero t.val hm)
    (fun s t B C u A hA hh ↦ hi _ _ B C u _ hA hh)
  · rw [show P = Set.univ from rfl,Extra.univ_dim,Fintype.card_fin,Nat.add_zero]
  intro s t B C u A hA i
  exact h.mark (he t) (he s) hl hA i.isLt (ha _ i.isLt)

end HilbertModality.Rows
