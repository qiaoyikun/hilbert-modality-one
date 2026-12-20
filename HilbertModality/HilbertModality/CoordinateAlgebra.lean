import HilbertModality.KrullAffine
import HilbertModality.Dimension
import HilbertModality.Union

/-! The coordinate ring of a parametrized image as an algebra of functions. -/
noncomputable section
namespace HilbertModality
open MvPolynomial

variable {Ω ι κ : Type}

def funcs (x : Ω → ι → ℂ) : Subalgebra ℂ (Ω → ℂ) :=
  (aeval (R := ℂ) (fun i t ↦ x t i)).range

theorem eval_funcs (x : Ω → ι → ℂ) (p : MvPolynomial ι ℂ) (t : Ω) :
    (aeval (R := ℂ) (fun i s ↦ x s i) p) t = eval (x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp => simp only [map_mul, Pi.mul_apply, hp, aeval_X, eval_X]

theorem mem_funcs {x : Ω → ι → ℂ} {f : Ω → ℂ} :
    f ∈ funcs x ↔ ∃ p : MvPolynomial ι ℂ, ∀ t, f t = eval (x t) p := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p, eval_funcs x p⟩
  · rintro ⟨p,hp⟩
    exact ⟨p, funext (fun t ↦ (eval_funcs x p t).trans (hp t).symm)⟩

theorem mem_funcs_coord (x : Ω → ι → ℂ) (i : ι) :
    (fun t ↦ x t i) ∈ funcs x := mem_funcs.mpr ⟨MvPolynomial.X i, by simp⟩

theorem funcs_le {x : Ω → ι → ℂ} {A : Subalgebra ℂ (Ω → ℂ)}
    (h : ∀ i, (fun t ↦ x t i) ∈ A) : funcs x ≤ A := by
  rw [funcs, ← Algebra.adjoin_range_eq_range_aeval]
  exact Algebra.adjoin_le (Set.range_subset_iff.mpr h)

instance funcs_finiteType [Finite ι] (x : Ω → ι → ℂ) : Algebra.FiniteType ℂ (funcs x) :=
  Algebra.FiniteType.of_surjective inferInstance _ (AlgHom.rangeRestrict_surjective
    (aeval (R := ℂ) (fun i s ↦ x s i)))

theorem affineDim_funcs (x : Ω → ι → ℂ) :
    affineDim (Set.range x) = ringKrullDim (funcs x) := by
  let a := aeval (R := ℂ) (fun i t ↦ x t i)
  have h : vanishingIdeal (Set.range x) = RingHom.ker a.rangeRestrict := by
    ext p
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker, Set.forall_mem_range]
    constructor
    · intro hp
      exact Subtype.ext (funext (fun t ↦ (eval_funcs x p t).trans (hp t)))
    · intro hp t
      exact (eval_funcs x p t).symm.trans (congrArg (fun y : a.range ↦ y.val t) hp)
  rw [affineDim, h]
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientKerAlgEquivOfSurjective a.rangeRestrict_surjective).toRingEquiv

theorem dim_mono_funcs [Finite ι] [Finite κ] {x : Ω → ι → ℂ} {y : Ω → κ → ℂ}
    (h : funcs x ≤ funcs y) : affineDim (Set.range x) ≤ affineDim (Set.range y) := by
  cases isEmpty_or_nonempty Ω with
  | inl he => simp [Set.range_eq_empty]
  | inr he =>
    obtain ⟨m,hm,em⟩ := krull_trdeg (funcs x)
    obtain ⟨n,hn,en⟩ := krull_trdeg (funcs y)
    have hle := trdeg_le_of_injective (Subalgebra.inclusion h)
      (Subalgebra.inclusion_injective h)
    rw [em,en] at hle
    rw [affineDim_funcs, affineDim_funcs, hm, hn, natDim_le_natDim]
    exact_mod_cast hle

end HilbertModality
