import HilbertModality.KrullPolynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Dimension and transcendence degree of an affine algebra

Going up lifts each finite chain of primes through a normalization, and
incomparability preserves strict inclusions under contraction. For a
possibly reducible algebra, each algebraically independent family stays
independent in some prime quotient. This reduces the transcendence degree
bound to the domain case without assuming the algebra itself is reduced.
-/

namespace HilbertModality

open Algebra Cardinal

variable {R S : Type} [CommRing R] [CommRing S]

private theorem lift_chain [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Function.Injective (algebraMap R S)) (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = p.length ∧
      Ideal.comap (algebraMap R S) q.last.asIdeal = p.last.asIdeal := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    have hz : Ideal.comap (algebraMap R S) ⊥ ≤ x.asIdeal := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hi]
      exact bot_le
    obtain ⟨I, _, hp, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ hz
    exact ⟨RelSeries.singleton _ ⟨I, hp⟩, rfl, he⟩
  | snoc p x hx ih =>
    obtain ⟨q, hq, hlast⟩ := ih
    have hlt : Ideal.comap (algebraMap R S) q.last.asIdeal < x.asIdeal :=
      hlast.trans_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hx)
    obtain ⟨I, hle, hp, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ hlt.le
    have hstep : q.last < (⟨I, hp⟩ : PrimeSpectrum S) := by
      apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      exact lt_of_le_of_ne hle (fun h ↦ hlt.ne ((congrArg (Ideal.comap (algebraMap R S)) h).trans he))
    refine ⟨q.snoc _ hstep, ?_, ?_⟩
    · simp [hq]
    · simpa using he

theorem krull_eq_of_integral_injective [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Function.Injective (algebraMap R S)) : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · let f : PrimeSpectrum S → PrimeSpectrum R :=
      fun q ↦ ⟨Ideal.comap (algebraMap R S) q.asIdeal, Ideal.comap_isPrime _ _⟩
    apply Order.krullDim_le_of_strictMono f
    intro x y h
    obtain ⟨hle, a, ha, hn⟩ := SetLike.lt_iff_le_and_exists.mp
      ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h)
    exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      (Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨ha, hn⟩
        (Algebra.IsIntegral.isIntegral (R := R) a))
  · apply iSup_le
    intro p
    obtain ⟨q, he, _⟩ := lift_chain hi p
    exact le_iSup_of_le q (by simp [he])

variable [Algebra ℂ R]

private theorem trdeg_le_of_integral_domain [IsDomain R] {n : ℕ}
    (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R) (hg : g.IsIntegral) :
    trdeg ℂ R ≤ (n : Cardinal) := by
  let x : Fin n → R := g ∘ MvPolynomial.X
  have hi : Algebra.IsIntegral (adjoin ℂ (Set.range x)) R := by
    have he : adjoin ℂ (Set.range x) = g.range := by
      rw [adjoin_range_eq_range_aeval, show MvPolynomial.aeval x = g from
        (MvPolynomial.aeval_unique g).symm]
    rw [he]
    exact ⟨RingHom.IsIntegral.tower_top g.rangeRestrict.toRingHom
      (algebraMap g.range R) hg⟩
  apply (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range x)).trans
  simpa using (Cardinal.mk_range_le (f := x))

private theorem trdeg_le_of_integral {n : ℕ}
    (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R) (hg : g.IsIntegral) :
    trdeg ℂ R ≤ (n : Cardinal) := by
  unfold trdeg
  apply ciSup_le'
  intro i
  let f := MvPolynomial.aeval (R := ℂ) ((↑) : i.val → R)
  have hinj : Function.Injective f := i.property
  have hz : Ideal.comap f ⊥ ≤ ⊥ := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
  have hb : (⊥ : Ideal (MvPolynomial i.val ℂ)).IsPrime := Ideal.bot_prime
  obtain ⟨P, _, hp, hP⟩ := Ideal.exists_ideal_comap_le_prime
    (f := f) (⊥ : Ideal (MvPolynomial i.val ℂ)) (⊥ : Ideal R) hz
  let q := Ideal.Quotient.mkₐ ℂ P
  have hq : Function.Injective (q.comp f) := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro a ha
    apply hP
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have hgi : (q.comp g).IsIntegral :=
    hg.trans _ _ (RingHom.isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ P))
  have he := (trdeg_le_of_injective (q.comp f) hq).trans (trdeg_le_of_integral_domain _ hgi)
  simpa using he

theorem trdeg_eq_of_normalization {n : ℕ} (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R)
    (hi : Function.Injective g) (hg : g.IsIntegral) : trdeg ℂ R = (n : Cardinal) := by
  apply le_antisymm (trdeg_le_of_integral g hg)
  simpa using trdeg_le_of_injective g hi

/-- Krull dimension and transcendence degree of a nonzero affine algebra
over the complex numbers are the same finite number. -/
theorem krull_trdeg (R : Type) [CommRing R] [Nontrivial R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] :
    ∃ n : ℕ, ringKrullDim R = natDim n ∧ Algebra.trdeg ℂ R = (n : Cardinal) := by
  obtain ⟨n, g, hi, hg⟩ := exists_integral_inj_algHom_of_fg ℂ R
  refine ⟨n, ?_, trdeg_eq_of_normalization g hi hg⟩
  letI := g.toRingHom.toAlgebra
  have h : Algebra.IsIntegral (MvPolynomial (Fin n) ℂ) R := ⟨hg⟩
  exact (krull_eq_of_integral_injective (R := MvPolynomial (Fin n) ℂ) (S := R) hi).trans
    (krull_polynomial n)

end HilbertModality
