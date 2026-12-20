import HilbertModality.CubicRange
import HilbertModality.SmallTop

/-!
# Reduction of the classification to the outstanding bounds

For a fixed tail it suffices to prove the off-list lower bound at the first
admissible embedding dimension off both lists. In degree at least three,
if this dimension exceeds five, it has to be the least dimension in which
the second coefficient is possible. The tests below use no modality predicates.
-/

namespace HilbertModality
open TopLayer LargeEmbedding

variable {n q r : ℕ} {L : HF}

def LayerGap (n : ℕ) (L : HF) (q r : ℕ) : Prop :=
  ∀ a ≤ n, Admissible (seq a L q) → lastLayerBound (seq a L q) < r

theorem lower_of_no_gap (h : ¬ LayerGap n L q r) : ModalityAtLeast (seq n L q) r := by
  unfold LayerGap at h
  push_neg at h
  obtain ⟨a,hle,ha,hr⟩ := h
  exact modality_mono_embedding (L := L ++ [q]) (n := a) (b := n) (lastLayer_lower ha hr) hle

def FirstOutside (n : ℕ) (L : HF) (q : ℕ) : Prop :=
  ∀ a < n, Admissible (seq a L q) → FiniteTemplate (seq a L q) ∨ OneTemplate (seq a L q)

theorem first_outside_lower (ha : Admissible (seq n L q)) (he : 1 ≤ L.length)
    (hm : 2 ≤ coeff (seq n L q) 2) (hfirst : FirstOutside n L q)
    (h : ¬ (n ≤ 5 ∨ monomialCount (n-1) 2 < coeff (seq n L q) 2)) :
    ModalityAtLeast (seq n L q) 2 := by
  push_neg at h
  cases n with
  | zero => omega
  | succ n =>
    have hb : Admissible (seq n L q) := change_first (L := L ++ [q]) (n := n+1) ha (by omega) h.2
    have ht := hfirst n (by omega) hb
    have hd : 3 ≤ lastDegree (seq n L q) := by rw [degree];omega
    have hf := large_template (L := L ++ [q]) (n := n) (by omega) hd hm ht
    exact full_extension (by omega) he hf

def KnownLowerRange (H : HF) : Prop :=
  FullPenultimate H ∨
  ∃ b w t, H = [1,b,w,t] ∧
    ((17 ≤ w ∧ t < macaulay 2 w) ∨ ∃ a, 4 ≤ a ∧ w = monomialCount a 2)

theorem KnownLowerRange.lower {H : HF} (h : KnownLowerRange H) (ha : Admissible H)
    (he : 3 ≤ lastDegree H) (hf : ¬ FiniteTemplate H) (ho : ¬OneTemplate H) :
    ModalityAtLeast H 2 := by
  rcases h with hp | ⟨b,w,t,rfl,hw⟩
  · exact (full_penultimate_lower ha he hp hf).2 ho
  · rcases hw with ⟨hw,ht⟩ | ⟨a,h₄,ht⟩
    · exact cubic_proper_lower ha hw ht
    rcases cubic_triangular ha ht h₄ with ⟨_,_,_,h⟩ | ⟨_,_,h⟩
    · exact (hf h).elim
    · exact h

def ResidualOffList : Prop :=
  ∀ n L q, Admissible (seq n L q) → ¬FiniteTemplate (seq n L q) → ¬OneTemplate (seq n L q) →
    1 ≤ L.length → FirstOutside n L q →
    (n ≤ 5 ∨ monomialCount (n-1) 2 < coeff (seq n L q) 2) →
    ¬KnownLowerRange (seq n L q) → LayerGap n L q 2 → ModalityAtLeast (seq n L q) 2

/-- For a fixed tail, prove the lower bound only at the first admissible
embedding dimension outside a given list. Adjoining socle generators does the rest. -/
theorem lower_at_first (listed : HF → Prop) (ha : Admissible (seq n L q))
    (hx : ¬ listed (seq n L q))
    (step : ∀ m, Admissible (seq m L q) → ¬ listed (seq m L q) →
      (∀ a < m, Admissible (seq a L q) → listed (seq a L q)) → ModalityAtLeast (seq m L q) r) :
    ModalityAtLeast (seq n L q) r := by
  classical
  have h : ∃ m, Admissible (seq m L q) ∧ ¬ listed (seq m L q) := ⟨n, ha, hx⟩
  obtain ⟨hm, ho⟩ := Nat.find_spec h
  have hfirst (a) (hlt : a < Nat.find h) (had : Admissible (seq a L q)) :
      listed (seq a L q) :=
    by_contra fun hn ↦ Nat.find_min h hlt ⟨had, hn⟩
  exact modality_mono_embedding (L := L ++ [q]) (step _ hm ho hfirst)
    (Nat.find_min' h ⟨ha, hx⟩)

theorem ResidualOffList.lower (h : ResidualOffList)
    (ha : Admissible (seq n L q)) (hf : ¬FiniteTemplate (seq n L q))
    (ho : ¬OneTemplate (seq n L q)) (he : 1 ≤ L.length) : ModalityAtLeast (seq n L q) 2 := by
  refine lower_at_first (fun H ↦ FiniteTemplate H ∨ OneTemplate H) ha (not_or.mpr ⟨hf, ho⟩) ?_
  intro m hm hx ht
  obtain ⟨hf, ho⟩ := not_or.mp hx
  by_cases hg : LayerGap m L q 2
  · by_cases hb : m ≤ 5 ∨ monomialCount (m-1) 2 < coeff (seq m L q) 2
    · by_cases hk : KnownLowerRange (seq m L q)
      · exact hk.lower hm (by rw [degree]; omega) hf ho
      exact h m L q hm hf ho he ht hb hk hg
    exact first_outside_lower hm he (hm.off_finite_boundary hf).2.2.1 ht hb
  exact lower_of_no_gap hg

def ResidualBounds : Prop :=
  (FinitelyManyClasses [1,3,2] ∧ FinitelyManyClasses [1,3,4] ∧
    ∀ H, FiniteTemplate H → ¬FirstFiniteRows H → 3 ≤ lastDegree H → FinitelyManyClasses H) ∧
  (∀ H, OneTemplate H → ModalityAtMost H 1) ∧
  (∀ n L q, OneTemplate (seq n L q) → 1 ≤ L.length → ¬ FullPenultimate (seq n L q) →
    LayerGap n L q 1 →
    ModalityAtLeast (seq n L q) 1) ∧
  ResidualOffList ∧
  (∀ k s, 3 ≤ k → exactTwoRange k s = true → ModalityAtMost (narrow k s) 2)

theorem classification_iff_residual : ClassificationStatement ↔ ResidualBounds := by
  rw [← fiveStatements_iff_classification, fiveStatements_iff_geometricBounds]
  constructor
  · rintro ⟨hf,hu,hl,ho,ht⟩
    refine ⟨hf,hu,fun n L q h he _ _ ↦ hl _ h (by rw [degree];omega),?_,ht⟩
    intro n L q ha hn hm he _ _ _ _
    obtain ⟨hb,_,hc,_⟩ := ha.off_finite_boundary hn
    exact ho _ ha hn hm hb (by rw [degree];omega) hc
  · rintro ⟨hf,hu,hl,ho,ht⟩
    refine ⟨hf,hu,?_,?_,ht⟩
    · intro H h he
      obtain ⟨n,L,q,rfl⟩ := shape (admissible_templates (.inr h)).wellFormed (by omega)
      rw [degree] at he
      by_cases hg : LayerGap n L q 1
      · by_cases hp : FullPenultimate (seq n L q)
        · exact (full_penultimate_lower (admissible_templates (.inr h)) (by rw [degree];omega)
            hp (fun hf ↦ finite_one_disjoint _ ⟨hf,h⟩)).1
        · exact hl n L q h (by omega) hp hg
      · exact lower_of_no_gap hg
    · intro H ha hn hm _ he _
      obtain ⟨n,L,q,rfl⟩ := shape ha.wellFormed (by omega)
      rw [degree] at he
      exact ho.lower ha hn hm (by omega)

end HilbertModality
