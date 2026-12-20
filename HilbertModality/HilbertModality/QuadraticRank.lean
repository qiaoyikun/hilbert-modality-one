import HilbertModality.QuadDefinitions
import HilbertModality.AlgebraicSystem
import HilbertModality.KrullPolynomial
import Mathlib.Data.Sym.Card

/-!
# The full rank locus of symmetric bilinear maps

The complement is algebraic by the rank equations. When the number of
outputs is at most the number of quadratic monomials, the full rank locus
is nonempty and dense in affine space.
-/

noncomputable section
namespace HilbertModality.Quad

open Module MvPolynomial

theorem card_sym (n : ℕ) : Fintype.card (Sym2 (Fin n)) = monomialCount n 2 := by
  simpa [monomialCount] using (Sym2.card (α := Fin n))

theorem card_index (n q : ℕ) : Fintype.card (Index n q) = monomialCount n 2 * q := by
  change Fintype.card (Sym2 (Fin n) × Fin q) = _
  rw [Fintype.card_prod, card_sym, Fintype.card_fin]

theorem bad_algebraic (n q : ℕ) : AlgebraicSet (good n q)ᶜ := by
  let u := dir (n := n) (q := q)
  have hu (a i) : PolyOn id (fun c ↦ u c a i) := PolyOn.coord id (a,i)
  have he : (good n q)ᶜ =
      {c | finrank ℂ (Submodule.span ℂ (Set.range (u c))) < q} := by
    ext c
    let W := Submodule.span ℂ (Set.range (u c))
    change W ≠ ⊤ ↔ finrank ℂ W < q
    have hq : finrank ℂ (Vec q) = q := by simp [Vec]
    constructor
    · intro h
      exact (Submodule.finrank_lt h).trans_eq hq
    · intro h he
      rw [he, finrank_top, hq] at h
      exact lt_irrefl _ h
  rw [he]
  exact LawSpace.algebraic_rank_lt (u := u) hu q

theorem good_constructible (n q : ℕ) : ConstructibleSet (good n q) := by
  simpa only [compl_compl] using (bad_algebraic n q).constructible.compl

theorem good_nonempty {n q : ℕ} (hq : q ≤ monomialCount n 2) : (good n q).Nonempty := by
  have hc : Fintype.card (Fin q) ≤ Fintype.card (Sym2 (Fin n)) := by
    rw [Fintype.card_fin, card_sym]
    exact hq
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let B := Pi.basisFun ℂ (Fin q)
  let f := Function.extend e (fun i ↦ B i) (fun _ ↦ 0)
  let c : Index n q → ℂ := fun a ↦ f a.1 a.2
  have hs : Set.range B ⊆ Set.range (dir c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, e.injective.extend_apply (fun i ↦ B i) (fun _ ↦ 0) i⟩
  have h := Submodule.span_mono (R := ℂ) hs
  rw [B.span_eq] at h
  exact ⟨c, top_unique h⟩

theorem dim_of_algebraic_compl {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}
    (hc : AlgebraicSet Sᶜ) (hs : S.Nonempty) : affineDim S = natDim (Fintype.card ι) := by
  obtain ⟨x, hx⟩ := hs
  have hn : x ∉ zeroLocus (vanishingIdeal Sᶜ) := by
    rw [← show Sᶜ = _ from hc]
    exact fun h ↦ h hx
  rw [mem_zeroLocus_iff] at hn
  push_neg at hn
  obtain ⟨q, hq, hxq⟩ := hn
  have hne : q ≠ 0 := fun h ↦ hxq (by rw [h, map_zero])
  have hz : vanishingIdeal S = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    have he : p * q = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_mul, map_zero]
      by_cases hy : y ∈ S
      · rw [mem_vanishingIdeal_iff.mp hp y hy, zero_mul]
      · rw [mem_vanishingIdeal_iff.mp hq y hy, mul_zero]
    exact Ideal.mem_bot.mpr ((mul_eq_zero.mp he).resolve_right hne)
  rw [affineDim, hz, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    ringKrullDim_eq_of_ringEquiv (renameEquiv ℂ (Fintype.equivFin ι)).toRingEquiv,
    krull_polynomial]

theorem good_dim {n q : ℕ} (hq : q ≤ monomialCount n 2) :
    affineDim (good n q) = natDim (monomialCount n 2 * q) := by
  rw [dim_of_algebraic_compl (bad_algebraic n q) (good_nonempty hq), card_index]

end HilbertModality.Quad
