import HilbertModality.AssociatedGraded
import HilbertModality.StandardMonomials
import HilbertModality.OrderIdeal
import HilbertModality.LexOrder
import HilbertModality.ShadowBound
import HilbertModality.Carry

/-!
# Macaulay admissibility for local algebras

The forward implication constructs a single finite order ideal, degree by
degree. The reverse implication passes to the associated graded algebra,
takes its standard monomials, and bounds the size of each successive layer.
-/

namespace HilbertModality
variable {H : HF}

theorem Admissible.hasLexQuotient (h : Admissible H) : HasLexQuotient H := by
  refine (Lex.standardSet h).hasLexQuotient (Lex.bounded h) ?_
  intro a b hc hlt hb
  rw [Lex.mem_standard, hc]
  exact Lex.seg_lex a b hc hlt (Lex.mem_standard.mp hb)

theorem Admissible.hasGradedQuotient (h : Admissible H) : HasGradedQuotient H :=
  h.hasLexQuotient.graded

theorem HasGradedQuotient.admissible (hq : HasGradedQuotient H)
    (hw : wellFormed H = true) : Admissible H := by
  obtain ⟨S,hs⟩ := hq.standardSet hw
  exact hs.admissible hw Lex.raise_split

theorem admissible_iff_graded (hw : wellFormed H = true) :
    Admissible H ↔ HasGradedQuotient H :=
  ⟨Admissible.hasGradedQuotient, fun h ↦ h.admissible hw⟩

theorem admissible_iff_realizable (hw : wellFormed H = true) :
    Admissible H ↔ Realizable H :=
  (admissible_iff_graded hw).trans (realizable_iff_graded hw).symm

/-- Proposition 2.11, including the lexicographic realization and both loci. -/
theorem admissibilityStatement : AdmissibilityStatement := by
  intro H hw
  have hr := admissible_iff_realizable hw
  have hx := hr.trans (realizable_iff_nonempty_X H)
  exact ⟨hr, admissible_iff_graded hw, hx, hx.trans (nonempty_X_iff_nonempty_Y H),
    Admissible.hasLexQuotient⟩

end HilbertModality
