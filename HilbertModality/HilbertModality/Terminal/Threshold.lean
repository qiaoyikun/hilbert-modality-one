import HilbertModality.Terminal.Formula

/-!
# Full growth before the final degree

All thresholds follow from one formula. Natural subtraction implements the
positive part, including full truncations and the one-generator case.
-/

namespace HilbertModality.MainResults
open TerminalGeometry.Terminal

variable {n d q : ℕ}

/-- Theorem 3.8. The numerical hypotheses also guarantee existence. -/
theorem terminal_formula (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hu : q ≤ monomialCount n d) :
    ModalityExactly (profile n d q) (q * (monomialCount n d - q) + 1 - n^2) := by
  have h := (shape hn hd hq (Nat.add_sub_of_le hu)).uniform_formula
  rwa [last_size, emb _ _ hd, Nat.mul_comm] at h

/-- Every threshold, including those above two. -/
theorem terminal_threshold (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hu : q ≤ monomialCount n d) (s : ℕ) :
    ModalityAtLeast (profile n d q) s ↔ s ≤ q * (monomialCount n d - q) + 1 - n^2 := by
  have h := terminal_formula hn hd hq hu
  exact ⟨fun hs ↦ le_of_not_gt fun hlt ↦ h.2 (modalityAtLeast_mono hlt hs),
    fun hs ↦ modalityAtLeast_mono hs h.1⟩

/-- Trichotomy for all terminal profiles, in terms of the product itself. -/
theorem terminal_cases (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hu : q ≤ monomialCount n d) :
    let b := q * (monomialCount n d - q)
    let H := profile n d q
    (ModalityExactly H 0 ↔ b < n^2) ∧ (ModalityExactly H 1 ↔ b = n^2) ∧
    (ModalityAtLeast H 2 ↔ n^2 < b) := by
  dsimp only [ModalityExactly]
  simp only [terminal_threshold hn hd hq hu]
  omega

/-- One calculation serves all eight occurrences in rows B, D, F and G. -/
theorem terminal_at_square (n d q : ℕ)
    (h : 0 < n ∧ 2 ≤ d ∧ 0 < q ∧ q ≤ monomialCount n d ∧
      q * (monomialCount n d - q) = n^2) :
    ModalityAtMost (profile n d q) 1 := by
  obtain ⟨hn,hd,hq,hu,he⟩ := h
  exact ((terminal_cases hn hd hq hu).2.1.mpr he).2

/-- The exact formula for binary subspaces of any dimension. -/
theorem binary_terminal (hd : 2 ≤ d) (hq : 0 < q) (hu : q ≤ d+1) :
    ModalityExactly (profile 2 d q) (q * (d+1-q) - 3) := by
  have h := terminal_formula (n := 2) (by decide) hd hq
    (by rwa [Rows.binary_monomials])
  rw [Rows.binary_monomials] at h
  rwa [show q * (d+1-q) - 3 = q * (d+1-q) + 1 - 2^2 by omega]

private theorem quadratic_profile (n q : ℕ) : profile n 2 q = [1,n,q] := by
  simp [profile,lower,show List.range 2 = [0,1] by decide,monomialCount]

theorem quadratic_formula (hn : 0 < n) (hq : 0 < q) (hu : q ≤ monomialCount n 2) :
    ModalityExactly [1,n,q] (q * (monomialCount n 2 - q) + 1 - n^2) := by
  rw [← quadratic_profile]
  exact terminal_formula hn (by decide) hq hu

/-- A quadratic pencil and its complementary profile, for any number of letters. -/
theorem quadratic_pencils (hn : 2 ≤ n) :
    ModalityExactly [1,n,2] (n - 3) ∧
    ModalityExactly [1,n,monomialCount n 2 - 2] (n - 3) := by
  have ht := Rows.quad_twice n
  have h₃ : 3 ≤ monomialCount n 2 := by nlinarith
  rw [Nat.mul_add, Nat.mul_one, ← sq] at ht
  have hf := quadratic_formula (n := n) (q := 2) (by omega) (by decide) (by omega)
  rw [show 2 * (monomialCount n 2 - 2) + 1 - n^2 = n - 3 by omega] at hf
  refine ⟨hf,?_⟩
  have he := quadratic_formula (n := n) (q := monomialCount n 2 - 2)
    (by omega) (by omega) (by omega)
  rw [show monomialCount n 2 - (monomialCount n 2 - 2) = 2 by omega,
      show (monomialCount n 2 - 2) * 2 + 1 - n^2 = n - 3 by omega] at he
  exact he

theorem quadratic_examples :
    ModalityExactly [1,3,3] 1 ∧ ModalityExactly [1,4,2] 1 ∧ ModalityExactly [1,4,8] 1 :=
  ⟨quadratic_formula (n := 3) (q := 3) (by decide) (by decide) (by decide),
   quadratic_formula (n := 4) (q := 2) (by decide) (by decide) (by decide),
   quadratic_formula (n := 4) (q := 8) (by decide) (by decide) (by decide)⟩

/-- Proposition 4.2. Identify the equality cases using the smaller of the two sides. -/
theorem quadratic_threshold (hn : 0 < n) (hq : 0 < q)
    (hu : q ≤ monomialCount n 2) :
    let p := q * (monomialCount n 2 - q)
    (ModalityExactly [1,n,q] 0 ↔ p < n*n) ∧
    (ModalityExactly [1,n,q] 1 ↔ p = n*n) ∧
    (ModalityAtLeast [1,n,q] 2 ↔ n*n < p) ∧
    (p = n*n ↔ (n = 3 ∧ q = 3) ∨ (n = 4 ∧ (q = 2 ∨ q = 8))) := by
  have h := terminal_cases hn (by decide : 2 ≤ 2) hq hu
  rw [quadratic_profile, sq] at h
  refine ⟨h.1,h.2.1,h.2.2,?_,?_⟩
  · intro he
    let r := monomialCount n 2 - q
    have hs : q+r = monomialCount n 2 := Nat.add_sub_of_le hu
    have hp : r*q = n^2 := (Nat.mul_comm r q).trans (he.trans (sq n).symm)
    rcases Quadrics.at_square hn hs hp.ge with ht|ht
    · exact .inl ⟨ht.1,ht.2.2⟩
    have hr : 0 < r := by omega
    have ht' := two_letters hn hq hr hs
    rcases le_total q r with ho|ho
    · rcases small_quadratic ht' hq ho hs ((Nat.mul_comm q r).trans_le hp.le) with
        h|h|h|h <;> omega
    rcases small_quadratic ht' hr ho ((Nat.add_comm r q).trans hs) hp.le with
      h|h|h|h <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩) <;> rfl

/-- Exactly eight terminal profiles have modality one. No enumeration of all rows is used. -/
theorem terminal_one_iff (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hu : q ≤ monomialCount n d) :
    ModalityExactly (profile n d q) 1 ↔
      (d = 2 ∧ ((n = 3 ∧ q = 3) ∨ (n = 4 ∧ (q = 2 ∨ q = 8)))) ∨
      (d = 3 ∧ ((n = 2 ∧ q = 2) ∨ (n = 3 ∧ (q = 1 ∨ q = 9)))) ∨
      (d = 4 ∧ n = 2 ∧ (q = 1 ∨ q = 4)) := by
  rcases hd.eq_or_lt with he | he
  · subst d
    rw [quadratic_profile, (quadratic_threshold hn hq hu).2.1,
      (quadratic_threshold hn hq hu).2.2.2]
    simp
  rw [(terminal_cases hn hd hq hu).2.1]
  constructor
  · intro hp
    let r := monomialCount n d - q
    have hs : q+r = monomialCount n d := Nat.add_sub_of_le hu
    have hp' : q*r = n^2 := hp
    clear_value r
    have hr : 0 < r := Nat.pos_of_ne_zero fun hz ↦ by
      rw [hz, mul_zero] at hp'
      exact (pow_pos hn 2).ne hp'
    have ht := two_letters hn hq hr hs
    rcases le_total q r with ho | ho
    · rcases small_higher ht he hq ho hs hp'.le with
        ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
        norm_num at hp' ⊢
    rcases small_higher ht he hr ho ((Nat.add_comm r q).trans hs)
        ((Nat.mul_comm r q).trans_le hp'.le) with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
      norm_num at hp' ⊢
  rintro (⟨rfl,_⟩ | ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩⟩ | ⟨rfl,rfl,rfl|rfl⟩)
  · omega
  all_goals rfl

end HilbertModality.MainResults
