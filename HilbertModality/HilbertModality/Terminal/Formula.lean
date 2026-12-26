import HilbertModality.CubicFinite
import HilbertModality.OneOutput
import HilbertModality.Terminal.CubicTests
import HilbertModality.TernaryOutputs

section TerminalModality

/-!
# Equality of all modality thresholds and of all dimension drops
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem family_eq (S : Set (Classes H)) :
    familyDimension (h.dual '' S) = familyDimension S := by
  have he : classOf ⁻¹' (h.dual '' S) = h.opposite '' (classOf ⁻¹' S) := by
    ext x
    obtain ⟨a,rfl⟩ := h.presentations.surjective x
    change classOf (h.opposite a) ∈ h.dual '' S ↔ _
    rw [← dual_class]
    exact h.dualEquiv.injective.mem_set_image.trans
      (h.presentations.injective.mem_set_image (s := classOf ⁻¹' S) (a := a)).symm
  rw [familyDimension,he,h.dim_eq]
  rfl

theorem fiber_eq (a : Classes H) : fiberDimension (h.dual a) = fiberDimension a :=
  fiber_of_families h.dualEquiv h.family_eq a

theorem drop_eq (a b : Classes H) :
    orbitDimension (h.dual a) - orbitDimension (h.dual b) =
      orbitDimension a - orbitDimension b := by
  rw [Presentation.drop_eq,Presentation.drop_eq,h.fiber_eq,h.fiber_eq]

theorem law_shift (S : Set (Classes H)) :
    lawDim (laws (h.dual '' S)) + natDim (offset H) =
      lawDim (laws S) + natDim (offset K) := by
  rw [family_shift,family_shift,h.family_eq,add_right_comm]

include h

theorem modality_iff (r : ℕ) : ModalityAtLeast H r ↔ ModalityAtLeast K r :=
  modality_of_families h.dualEquiv h.family_eq r

theorem exactly_iff (r : ℕ) : ModalityExactly H r ↔ ModalityExactly K r :=
  and_congr (h.modality_iff r) (not_congr (h.modality_iff (r+1)))

end TerminalGeometry.Terminal.Paired

end

end TerminalModality

section TerminalFiniteOrders

/-! The strict product inequality leaves only the full truncation and three
finite cases up to annihilator duality. Each uses its local finiteness proof. -/

open HilbertModality
namespace TerminalGeometry.Terminal

variable {n d q r : ℕ}

private theorem small_terminal_finite (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n d) (hp : q*r < n^2) : Finite (Classes (profile n d q)) := by
  apply (classes_finite_iff _).mpr
  have ht := two_letters hn hq (hq.trans_le ho) hs
  rcases hd.eq_or_lt with h | h
  · subst d
    have he : profile n 2 q = [1,n,q] := by
      simp [profile,lower,show List.range 2 = [0,1] by decide,monomialCount]
    rw [he]
    rcases small_quadratic ht hq ho hs hp.le with
      rfl | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact oneOutput_finite n
    · exact finite_132
    all_goals omega
  rcases small_higher ht h hq ho hs hp.le with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact Binary.Cubic.finite 0
  all_goals omega

namespace Shape

variable {H : HF} (h : Shape H r)
include h

theorem finite_iff : Finite (Classes H) ↔ r * lastSize H < embDim H ^ 2 := by
  refine ⟨h.finite_necessary, fun hp ↦ ?_⟩
  have hn := h.letters_pos
  have hd := h.degree
  have hq := h.positive_last
  have hs := h.slots
  rw [h.profile_eq]
  by_cases hr : r = 0
  · rw [hr,Nat.add_zero] at hs
    rw [hs]
    exact (classes_finite_iff _).mpr ((modality_zero_iff _).mp (f1_modality (full hn hd))).2
  rcases le_total (lastSize H) r with ho | ho
  · exact small_terminal_finite hn hd hq ho hs ((Nat.mul_comm _ _).trans_lt hp)
  have hr' := Nat.pos_of_ne_zero hr
  apply (Equiv.finite_iff (paired hn hd hq hr' hs).dualEquiv).mpr
  exact small_terminal_finite hn hd hr' ho ((Nat.add_comm _ _).trans hs) hp

theorem zero_iff : ModalityExactly H 0 ↔ r * lastSize H < embDim H ^ 2 := by
  rw [← h.finite_iff, classes_finite_iff, finitelyManyClasses_iff_not_one]
  exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨modalityAtLeast_mono (Nat.zero_le _) h.deficit, hm⟩⟩

end Shape

end TerminalGeometry.Terminal

end TerminalFiniteOrders

section HigherFormula

/-!
# The full higher-degree formula without a modality-one upper bound

Use j = 1 for cubics on at least three letters and for every
higher degree. The binary cubic pencil takes j = 2.
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem higher_test (hd : 3 ≤ lastDegree H) (hp : embDim H ^ 2 ≤ r * lastSize H) :
    ∃ j, OperatorTest H j 0 ∧ j ≤ min r (lastSize H) := by
  have hn2 : 0 < embDim H ^ 2 := pow_pos h.letters_pos _
  have hr := Nat.pos_of_ne_zero (show r ≠ 0 by
    rintro rfl
    rw [zero_mul] at hp
    omega)
  have hm : 1 ≤ min r (lastSize H) := le_min hr h.positive_last
  have hn := two_letters h.letters_pos h.positive_last hr h.slots
  rcases hd.eq_or_lt with he|he
  · rcases hn.eq_or_lt with h2|h3
    · refine ⟨2,two_cubics_test he.symm hn,?_⟩
      have hs := h.slots
      rw [← h2,← he,show monomialCount 2 3 = 4 from rfl] at hs
      rw [← h2] at hp
      by_contra! hm'
      rcases show r = 1 ∨ lastSize H = 1 by omega with h1|h1
      · rw [h1,one_mul] at hp
        omega
      rw [h1,mul_one] at hp
      omega
    exact ⟨1,all_cubic_test he.symm h3,hm⟩
  exact ⟨1,degree_four_test he hn,hm⟩

theorem higher_formula (hd : 3 ≤ lastDegree H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases lt_or_ge (r * lastSize H) (embDim H ^ 2) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp]
    exact h.zero_iff.mpr hp
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_exact ht hj (by decide)

theorem higher_boundary (hd : 3 ≤ lastDegree H) (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_strict ht hj k hx

theorem higher_dense (hd : 3 ≤ lastDegree H) (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_dense ht hj k x

end TerminalGeometry.Terminal.Shape

end

end HigherFormula

section UniformTerminal

/-!
# The terminal formula with a uniform proof for quadratic pencils

The estimates with positive modality are independent of the earlier
four-generator case split and of the companion upper bounds.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.Terminal.Flow TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem uniform_saving (hp : embDim H ^ 2 ≤ r * lastSize H) : Saving H r 0 := by
  rcases h.degree.eq_or_lt with hd|hd
  · have hs := h.slots
    rw [← hd] at hs
    rcases Quadrics.at_square h.letters_pos hs hp with he|he
    · exact h.ternary_saving hd.symm he.1 he.2.1 he.2.2
    exact h.plane_saving hd.symm (by omega) (by omega) (by omega)
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_saving ht hj

theorem uniform_positive (hp : embDim H ^ 2 ≤ r * lastSize H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.saving_exact (h.uniform_saving hp) (by decide)

theorem uniform_formula :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases lt_or_ge (r * lastSize H) (embDim H ^ 2) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp]
    exact h.zero_iff.mpr hp
  exact h.uniform_positive hp

theorem uniform_boundary (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_boundary (h.uniform_saving hp) k hx

theorem uniform_dense (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_dense (h.uniform_saving hp) k x

end TerminalGeometry.Terminal.Shape

end

end UniformTerminal

section TerminalStratum

/-!
# The unique orbit dimension attaining positive terminal modality
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
open TerminalGeometry.Terminal.Flow TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem maximal_fiber (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H}
    (hx : count k x = r * lastSize H + 1 - embDim H ^ 2) :
    fiberDimension x = embDim H ^ 2 - 1 := by
  apply (h.projective_bound x).antisymm
  by_contra! he
  have := h.uniform_saving hp k x he
  omega

theorem unique_stratum (hp : embDim H ^ 2 ≤ r * lastSize H) (j : ℕ) :
    natDim (j + (r * lastSize H + 1 - embDim H ^ 2)) ≤ lawDim (Xstratum H j) ↔
      j = (embDim H ^ 2 - 1) + offset H := by
  letI := prime_countable
  have hu (i : ℕ) (hi : natDim (i + (r * lastSize H + 1 - embDim H ^ 2)) ≤
      lawDim (Xstratum H i)) : i = (embDim H ^ 2 - 1) + offset H := by
    obtain ⟨x,hx,he⟩ := (stratum_spectrum ⊥ H i _).mp hi
    change orbitDimension x = i at hx
    rw [← hx,orbit_shift,h.maximal_fiber hp ⊥ he]
  refine ⟨hu j,fun hj ↦ ?_⟩
  obtain ⟨i,_,hi⟩ := h.deficit
  rwa [hj,← hu i hi]

theorem smaller_finite (hp : r * lastSize H = embDim H ^ 2) :
    ((topLevel H)ᶜ).Finite := by
  by_contra hi
  obtain ⟨j,hj⟩ := Moduli.infinite_stratum hi
  have hs := Moduli.positive_excess (hj.mono Set.inter_subset_right)
    (Set.Subset.rfl : Moduli.stratum H j ⊆ Moduli.stratum H j)
  rw [Moduli.laws_stratum] at hs
  have he : r * lastSize H + 1 - embDim H ^ 2 = 1 := by omega
  rw [← he,(h.unique_stratum hp.ge j)] at hs
  obtain ⟨x,hx,hl⟩ := hj.nonempty
  change orbitDimension x = j at hl
  rw [orbit_shift,hs] at hl
  have hf := (h.below_projective hx)
  omega

end TerminalGeometry.Terminal.Shape

end

end TerminalStratum

section DirectExtrema

/-!
# Orbit extrema as a consequence of the exact modality

The total dimension forces the largest orbit. This proof uses no
choice of explicit diagonal test plane.
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem direct_peak :
    maxFiber H = min (r * lastSize H) (embDim H ^ 2 - 1) := by
  have hb := defect_bound h.has_classes h.total_dimension
  have hl : r * lastSize H - maxFiber H ≤ r * lastSize H + 1 - embDim H ^ 2 :=
    le_of_not_gt fun he ↦ h.uniform_formula.2 (modalityAtLeast_mono he hb)
  have hn := pow_pos h.letters_pos 2
  have := h.maximum_le
  omega

theorem direct_extrema :
    ∃ x : Classes H, let p := min (r * lastSize H) (embDim H ^ 2 - 1)
                    fiberDimension x = p ∧
                    orbitDimension x = p + (radicalDim H - embDim H) * radicalDim H ∧
                    derivations x = embDim H * radicalDim H - p ∧
                    ∀ y : Classes H, fiberDimension y ≤ p ∧
                      orbitDimension y ≤ orbitDimension x ∧ derivations x ≤ derivations y := by
  obtain ⟨x,hx⟩ := topLevel_nonempty h.has_classes
  change fiberDimension x = maxFiber H at hx
  rw [← h.direct_peak]
  have he (y : Classes H) : fiberDimension y + derivations y = embDim H * radicalDim H :=
    (class_dimensions y _ (lawOrbit_refl _)).2
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [orbit_shift,hx]
    rfl
  · have := he x
    omega
  intro y
  have := he x
  have := he y
  have := le_maxFiber y
  rw [orbit_shift,orbit_shift]
  omega

end TerminalGeometry.Terminal.Shape

end

end DirectExtrema
