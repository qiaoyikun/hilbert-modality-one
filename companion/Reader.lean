import HilbertModality
import Lean.Util.CollectAxioms

/-!
# Hilbert functions of modality at most one

This file checks the five pages of the statement guide. All indices and
coefficients are arbitrary naturals unless restricted. Every declaration used
below has a proof in this project. The two additional finite-count assertions
are in Checks/Counts.lean and are compiled by the same verification script.
-/
namespace Reader
open HilbertModality

/- Page 1. For the definitions see Algebras.lean, Numerics.lean and Laws.lean. -/
theorem classification {H : HF} (ha : Admissible H) :
    (Finite (IsomorphismClasses H) ↔ FiniteShape H) ∧
    (ModalityExactly H 0 ↔ FiniteShape H) ∧
    (ModalityExactly H 1 ↔ OneShape H) ∧
    (ModalityAtLeast H 2 ↔ ¬ FiniteShape H ∧ ¬ OneShape H) ∧
    (ModalityAtMost H 1 ↔ FiniteShape H ∨ OneShape H) :=
  MainResults.threshold ha

theorem examples :
    ModalityExactly [1,3,2,2] 0 ∧
    ModalityExactly [1,3,2,2,1] 2 ∧
    ModalityExactly [1,3,2,2,1,1] 1 :=
  ⟨FiniteTemplate.modality (by unfold FiniteTemplate; decide),
   (exactTwoStatement 3 1 le_rfl).mpr (by decide),
   OneTemplate.modality (by unfold OneTemplate; decide)⟩

theorem families (H : HF) (r : ℕ) : ModalityAtLeast H r ↔ FamilyAtLeast H r :=
  familyThresholds H r

#check TerminalGeometry.Presentation.continuum_iff_modality
#check MainResults.embedding_bound

/- Pages 2 and 3. Display the actual indexed lists, including the conditions
on B and C. These are the very predicates in the equivalences on page 1. -/
#print fullSequence
#print block
#print FiniteShape
#print OneShape
#print InRowB
#print InRowC

theorem admissibility : AdmissibilityStatement := admissibilityStatement
theorem listed {H : HF} (h : FiniteShape H ∨ OneShape H) : Admissible H :=
  admissible_templates (h.imp finiteTemplate_of_shape oneTemplate_of_shape)

theorem two (k s : ℕ) (hk : 3 ≤ k) :
    let H := [1,3] ++ block 2 (k-1) ++ block 1 s
    Admissible H ∧ (ModalityExactly H 2 ↔
      (k = 3 ∧ s = 1) ∨ (k = 4 ∧ s = 2) ∨ (3 ≤ s ∧ s + 7 ≤ 2*k)) :=
  ⟨narrow_admissible hk s, exactTwoStatement k s hk⟩

/- Page 4. A presentation and a law represent the same unmarked algebra.
The shift applies to arbitrary invariant subsets. -/
theorem presentations : PresentationStatement := presentationStatement
theorem shift (H : HF) : TransportShift H := transportShift H
#print TransportShift
#print ShiftOn

open TerminalGeometry.Terminal in
theorem fullGrowth {n d q r : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hr : q + r = (n+d-1).choose d) :
    ModalityExactly (profile n d q) (q*r + 1 - n^2) ∧
    (ModalityExactly (profile n d q) 1 ↔ q*r = n^2) := by
  have hu : q ≤ monomialCount n d := by
    unfold monomialCount
    omega
  have er : monomialCount n d - q = r := by
    unfold monomialCount
    omega
  simpa only [er] using And.intro (MainResults.terminal_formula hn hd hq hu)
    (MainResults.terminal_cases hn hd hq hu).2.1

/-- Entries in the printed order, given as (degree, embedding dimension, output). -/
def eight : List (ℕ × ℕ × ℕ) :=
  [(2,3,3), (2,4,2), (2,4,8), (3,2,2), (3,3,1), (3,3,9), (4,2,1), (4,2,4)]

open TerminalGeometry.Terminal in
theorem terminalList {n d q : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hu : q ≤ monomialCount n d) :
    ModalityExactly (profile n d q) 1 ↔ (d,n,q) ∈ eight := by
  rw [MainResults.terminal_one_iff hn hd hq hu]
  simp only [eight, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false, and_or_left,
    or_assoc, and_assoc]

#print eight
#check MainResults.terminal_one_iff
#check MainResults.quadratic_threshold
#check TerminalGeometry.Terminal.shape
#check TerminalGeometry.Terminal.Shape.direct_extrema
#check TerminalGeometry.Terminal.Shape.unique_stratum
#check TerminalGeometry.Terminal.Shape.smaller_finite
#check TerminalGeometry.intrinsic_dimensions
#check TerminalGeometry.automorphism_dimension

/- Page 5. Length includes the initial 1. Coefficients start at index 0 in
the library. The PDF starts at 1 and retains all entries through 30. -/
open HilbertModality.Counts
#print firstG
#print firstA
#print constants
#print ordered
#print pairs
#print Q
#check count_one
#check count_at_most_one
#check counts
#check MainResults.conditional_limits

theorem lengthCounts (l : ℕ) (hl : 31 ≤ l) :
    a l = 2*l + 8 + bit (Odd l) + bit (3 ∣ l) + ordered l + Q l ∧
    4*g l = 3*l + [20,21,14,23,12,21,22,19,12,25,14,19].getD (l%12) 0 ∧
    g (l+12) = g l + 9 :=
  ⟨a_formula hl, g_linear l hl, g_recurrence hl⟩

theorem sampleCount : f 35 = 51 ∧ g 35 = 31 ∧ a 35 = 82 :=
  ⟨length35.2.2.2.2, length35.2.2.1, length35.2.2.2.1⟩

theorem originalTargets : FiveStatements := fiveStatements
end Reader

open Lean in
run_cmd
  let env ← getEnv
  let names := #[`Reader.classification, `Reader.examples, `Reader.families, `Reader.admissibility,
    `Reader.listed, `Reader.two, `Reader.presentations, `Reader.shift, `Reader.fullGrowth,
    `Reader.terminalList, `Reader.lengthCounts, `Reader.sampleCount, `Reader.originalTargets]
  for n in names do
    let some (.thmInfo _) := env.find? n | throwError "Missing theorem {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {names.size} reader theorems. Axioms {s.axioms}"
