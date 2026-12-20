import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-! A common local-ring criterion for unitizations and polynomial quotients. -/
namespace HilbertModality.Augmentation

open IsLocalRing

variable {k R S : Type*} [CommRing R] [CommRing S]

section
variable [CommRing k] [Algebra k R] [Algebra k S]

/-- Surjections carry scalar representatives to the image ideal. -/
theorem map {I : Ideal R} (f : R →ₐ[k] S) (hf : Function.Surjective f)
    (hs : ∀ x : R, ∃ a : k, x - algebraMap k R a ∈ I) (y : S) :
    ∃ a : k, y - algebraMap k S a ∈ Ideal.map f I := by
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨a, ha⟩ := hs x
  refine ⟨a, ?_⟩
  rw [← f.commutes, ← map_sub]
  exact Ideal.mem_map_of_mem f ha

/-- A finite-type algebra with scalar representatives modulo a nilpotent
ideal is module finite. -/
theorem finite [Algebra.FiniteType k R] {I : Ideal R} {e : ℕ} (hn : I ^ (e+1) = ⊥)
    (hs : ∀ x : R, ∃ a : k, x - algebraMap k R a ∈ I) : Module.Finite k R := by
  have hi : Algebra.IsIntegral k R := by
    constructor
    intro x
    obtain ⟨a, ha⟩ := hs x
    have hz := Ideal.pow_mem_pow ha (e+1)
    rw [hn, Ideal.mem_bot] at hz
    have h : IsIntegral k (x - algebraMap k R a) :=
      IsIntegral.of_pow (Nat.succ_pos e) (hz.symm ▸ isIntegral_zero)
    simpa only [sub_add_cancel] using h.add (isIntegral_algebraMap (x := a))
  exact Algebra.IsIntegral.finite
end

variable [Field k] [Algebra k R] [Nontrivial R]

/-- If every element differs from a scalar by a member of a set of
nilpotents, that set is the maximal ideal and the residue field is k. -/
theorem local_of_nil (N : Set R) (hn : ∀ x ∈ N, IsNilpotent x)
    (hs : ∀ x : R, ∃ a : k, x - algebraMap k R a ∈ N) :
    ∃ _ : IsLocalRing R, (∀ x, x ∈ maximalIdeal R ↔ x ∈ N) ∧
      Function.Bijective (algebraMap k (ResidueField R)) := by
  have hu {x : R} (hx : x ∉ N) : IsUnit x := by
    obtain ⟨a, ha⟩ := hs x
    have hne : a ≠ 0 := fun he ↦ hx (by simpa [he] using ha)
    have unit := (isUnit_iff_ne_zero.mpr hne).map (algebraMap k R)
    simpa only [sub_add_cancel] using
      (hn _ ha).isUnit_add_right_of_commute unit (Commute.all _ _)
  have loc : IsLocalRing R := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    by_cases hx : x ∈ N
    · exact .inr (hn _ hx).isUnit_one_sub
    exact .inl (hu hx)
  have hm (x : R) : x ∈ maximalIdeal R ↔ x ∈ N :=
    ⟨fun h ↦ by_contra fun hx ↦ h (hu hx), fun hx ↦ (hn _ hx).not_isUnit⟩
  refine ⟨loc, hm, (algebraMap k (ResidueField R)).injective, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨a, ha⟩ := hs x
  have h := (residue_eq_zero_iff _).mpr ((hm _).mpr ha)
  rw [map_sub, sub_eq_zero] at h
  exact ⟨a, h.symm⟩

theorem local_of_pow {I : Ideal R} {e : ℕ} (hn : I ^ e = ⊥)
    (hs : ∀ x : R, ∃ a : k, x - algebraMap k R a ∈ I) :
    ∃ _ : IsLocalRing R, maximalIdeal R = I ∧
      Function.Bijective (algebraMap k (ResidueField R)) := by
  have nil (x : R) (hx : x ∈ I) : IsNilpotent x := by
    have hp := Ideal.pow_mem_pow hx e
    rw [hn, Ideal.mem_bot] at hp
    exact ⟨e, hp⟩
  obtain ⟨loc, hm, hr⟩ := local_of_nil (I : Set R) nil hs
  exact ⟨loc, Ideal.ext hm, hr⟩

end HilbertModality.Augmentation
