import HilbertModality.Terminal.Spectra

section MirrorWeight

/-!
# Equality at a quadratic weight reflects the letter spectrum
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

/-- Multiplicity on letters, indexed by twice the eigenvalue. -/
def mult (T : Square n) (s : ℂ) := nullity (letters T - (s/2) • 1)

theorem mult_rank (T : Square n) (s : ℂ) : shiftRank T s + mult T s = n :=
  rank_identity T s

theorem shift_plus (T : Square n) (t s : ℂ) :
    factor (letters T - (t/2) • 1) ((s-t)/2) = letters T - (s/2) • 1 := by
  unfold factor
  rw [sub_sub,← add_smul,show t/2+(s-t)/2=s/2 by ring]

theorem shift_minus (T : Square n) (t s : ℂ) :
    factor (letters T - (t/2) • 1) (-((s-t)/2)) =
      letters T - ((2*t-s)/2) • 1 := by
  unfold factor
  rw [sub_sub,← add_smul,show t/2 + -((s-t)/2)=(2*t-s)/2 by ring]

theorem mirror_matrix (k : Subfield ℂ) (T : Square n) {t s : ℂ} (hs : s ≠ t) :
    2*(trSize k (Flow.entries T) + 2*size (letters T - (t/2) • 1) false) +
      shiftRank T t + 2*((mult T s)^2+(mult T (2*t-s))^2) +
      mult T s + mult T (2*t-s) ≤
    4*monomialCount n 2 + 4*(mult T s * mult T (2*t-s))+4 := by
  have ha : (s-t)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs) two_ne_zero
  obtain ⟨Z,hz,hr,hb⟩ := ambient_pair (vectorTransport n) (letters T - (t/2) • 1) ha
  rw [shift_plus,shift_minus,Module.finrank_pi,Fintype.card_fin] at hb
  have he := entries_bound k hz hr
  have hn := twice n
  unfold shiftRank mult
  omega

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem mirror_cost (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (hs : s ≠ t) :
    2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
      shiftRank T t + 2*((mult T s)^2+(mult T (2*t-s))^2) +
      mult T s + mult T (2*t-s) ≤
    4*monomialCount (embDim H) (lastDegree H) + 4*(mult T s * mult T (2*t-s))+4 := by
  have := mirror_matrix k T hs
  have := eigenspace_size hd T t h
  have := congrArg (monomialCount (embDim H)) hd
  omega

theorem opposite_bound (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (hs : s ≠ t) :
    2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
      shiftRank T t + 2*mult T s ≤
    4*monomialCount (embDim H) (lastDegree H) + 4 := by
  have := mirror_cost hd h k T hs
  have := penalty (mult T s) (mult T (2*t-s))
  omega

theorem reflects (k : Subfield ℂ) (T : Square (embDim H)) {t : ℂ}
    (he : 4*monomialCount (embDim H) (lastDegree H) + 2 ≤
      2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
        shiftRank T t) {s : ℂ} (hs : s ≠ t) (hp : 0 < mult T s) :
    mult T s = 1 ∧ mult T (2*t-s) = 1 := by
  have := mirror_cost hd h k T hs
  exact penalty_zero hp (by omega)

end TerminalGeometry.Terminal.Quadrics

end

end MirrorWeight

section FiniteMirrors

/-!
# A nonempty finite spectrum has at most one center of reflection
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem mirror_unique {S : Set ℂ} (hf : S.Finite) (hne : S.Nonempty) {t s : ℂ}
    (ht : ∀ x ∈ S, 2*t-x ∈ S) (hs : ∀ x ∈ S, 2*s-x ∈ S) : t = s := by
  by_contra h
  obtain ⟨x,hx⟩ := hne
  let f : ℕ → ℂ := fun i ↦ x + (i : ℂ)*(2*(t-s))
  have hi : Function.Injective f := by
    intro i j he
    have hq : (i : ℂ) = (j : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h)) (add_left_cancel he)
    exact_mod_cast hq
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨i,rfl⟩
  induction i with
  | zero => simpa [f]
  | succ i ih =>
    rw [show f (i+1) = 2*t - (2*s - f i) by simp only [f,Nat.cast_add,Nat.cast_one]; ring]
    exact ht _ (hs _ ih)

theorem pos_iff (T : Square n) (t : ℂ) :
    0 < mult T t ↔ (letters T).HasEigenvalue (t/2) := by
  rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def,Ne,
    ← Submodule.finrank_eq_zero]
  exact Nat.pos_iff_ne_zero

theorem finite_weights (T : Square n) : {s | 0 < mult T s}.Finite := by
  apply ((letters T).finite_hasEigenvalue.image (fun x ↦ 2*x)).subset
  intro x hx
  exact ⟨x/2,(pos_iff T x).mp hx,by ring⟩

def Reflects (T : Square n) (t : ℂ) : Prop :=
  ∀ s, 0 < mult T s → 0 < mult T (2*t-s)

theorem center_unique (T : Square n) {t s : ℂ} (hn : 0 < n)
    (ht : Reflects T t) (hs : Reflects T s) : t = s := by
  letI : Nontrivial (Vec n) := finrank_pos_iff.mp
    (show 0 < finrank ℂ (Vec n) by rw [Module.finrank_pi,Fintype.card_fin]; exact hn)
  obtain ⟨x,hx⟩ := (letters T).exists_eigenvalue
  have hne : {s | 0 < mult T s}.Nonempty := by
    refine ⟨2*x,(pos_iff T _).mpr ?_⟩
    rwa [show 2*x/2=x by ring]
  exact mirror_unique (finite_weights T) hne ht hs

end TerminalGeometry.Terminal.Quadrics

end

end FiniteMirrors

section MirrorGaps

/-!
# The parity of the unmatched weights of a finite spectrum

A mirror pairs the matched weights off its center without fixed points.
Two different mirrors cannot both match a nonempty finite spectrum.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

def gap (S : Finset ℂ) (c : ℂ) : ℕ :=
  (S.filter fun x ↦ 2*c-x ∉ S).card

theorem paired_even (c : ℂ) (S : Finset ℂ) (h : ∀ x ∈ S, 2*c-x ∈ S) (hc : c ∉ S) :
    ∃ k, S.card = 2*k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · exact ⟨0,by simp [he]⟩
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let y := 2*c-x
    have hy : y ∈ S := h x hx
    have hne : y ≠ x := by
      intro e
      apply hc
      rw [show c = x by unfold y at e; linear_combination e / 2]
      exact hx
    let U := (S.erase x).erase y
    have hm : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hne,hy⟩
    have hl : U ⊂ S := ⟨fun _ hz ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,
      fun e ↦ Finset.notMem_erase x S (Finset.mem_erase.mp (e hx)).2⟩
    have hp : ∀ z ∈ U, 2*c-z ∈ U := by
      intro z hz
      simp only [U,Finset.mem_erase] at hz ⊢
      refine ⟨fun e ↦ hz.2.1 ?_,fun e ↦ hz.1 ?_,h _ hz.2.2⟩
      · unfold y at e
        linear_combination -e
      · unfold y
        linear_combination -e
    obtain ⟨k,hk⟩ := ih U hl hp (fun hh ↦ hc (hl.1 hh))
    unfold U at hk
    rw [Finset.card_erase_of_mem hm,Finset.card_erase_of_mem hx] at hk
    have h2 := Finset.card_pos.mpr (show (S.erase x).Nonempty from ⟨_,hm⟩)
    rw [Finset.card_erase_of_mem hx] at h2
    exact ⟨k+1,by omega⟩

theorem gap_parity (S : Finset ℂ) (c : ℂ) :
    ∃ k : ℕ, S.card = gap S c + (if c ∈ S then 1 else 0) + 2*k := by
  let M := S.filter fun x ↦ 2*c-x ∈ S
  have hm : M.card + gap S c = S.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  have h : ∀ x ∈ M.erase c, 2*c-x ∈ M.erase c := by
    intro x hx
    simp only [M,Finset.mem_erase,Finset.mem_filter] at hx ⊢
    refine ⟨fun e ↦ hx.1 ?_,hx.2.2,?_⟩
    · linear_combination -e
    · rw [show 2*c-(2*c-x) = x by ring]
      exact hx.2.1
  obtain ⟨k,hk⟩ := paired_even c _ h (Finset.notMem_erase _ _)
  have he : c ∈ M ↔ c ∈ S := by simp [M,show 2*c-c=c by ring]
  refine ⟨k,?_⟩
  split
  next h' =>
    have hc := he.mpr h'
    rw [Finset.card_erase_of_mem hc] at hk
    have := Finset.card_pos.mpr (show M.Nonempty from ⟨_,hc⟩)
    omega
  next h' =>
    rw [Finset.erase_eq_of_notMem (mt he.mp h')] at hk
    omega

theorem gap_zero {S : Finset ℂ} {c : ℂ} (h : gap S c = 0) :
    ∀ x ∈ (S : Set ℂ), 2*c-x ∈ (S : Set ℂ) := by
  intro x hx
  by_contra hn
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩⟩)) h

theorem gap_pair {S : Finset ℂ} {t s : ℂ} (h : t ≠ s) (hne : S.Nonempty) :
    (if t ∈ S then 1 else 0) + (if s ∈ S then 1 else 0) ≤ gap S t + gap S s ∧
    (t ∉ S → s ∉ S → 2 ≤ gap S t + gap S s) := by
  have hp : gap S t ≠ 0 ∨ gap S s ≠ 0 := by
    by_contra! e
    exact h (mirror_unique S.finite_toSet hne (gap_zero e.1) (gap_zero e.2))
  obtain ⟨i,hi⟩ := gap_parity S t
  obtain ⟨j,hj⟩ := gap_parity S s
  split_ifs at * <;> constructor <;> first | omega | (intro h₁ h₂; contradiction)

theorem gap_hits (S : Finset ℂ) {t s : ℂ} (h : t ≠ s) :
    (if t ∈ S then 1 else 0) + (if s ∈ S then 1 else 0) ≤ gap S t + gap S s := by
  by_cases he : S = ∅
  · simp [he]
  exact (gap_pair h (Finset.nonempty_iff_ne_empty.mpr he)).1

end TerminalGeometry.Terminal.Quadrics

end

end MirrorGaps

section MirrorComponents

/-!
# Recording a spectrum by its two reflection gaps

Weights fixed by the same scalars form a union of components for both
reflections. Each component requiring a new scalar misses both centers
and costs at least two gaps.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

def pinned (Z : Set ℂ) (a : ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → σ a = a

theorem pinned_mem {Z : Set ℂ} {a : ℂ} (h : a ∈ Z) : pinned Z a :=
  fun _ he ↦ he a h

theorem pinned_mono {Z Y : Set ℂ} {a : ℂ} (hp : pinned Z a) (h : Z ⊆ Y) :
    pinned Y a := fun σ he ↦ hp σ (fun z hz ↦ he z (h hz))

theorem pinned_mirror {Z : Set ℂ} {c : ℂ} (hc : c ∈ Z) (x : ℂ) :
    pinned Z (2*c-x) ↔ pinned Z x := by
  constructor <;> intro h σ hf <;> have h₂ : σ 2 = 2 := by rw [one_add_one_eq_two.symm,map_add,map_one]
  · have he := h σ hf
    simpa [h₂,hf c hc] using he
  · simp [h₂,hf c hc,h σ hf]

theorem gap_filter (S : Finset ℂ) (c : ℂ) (P : ℂ → Prop) [DecidablePred P]
    (hp : ∀ x, P (2*c-x) ↔ P x) :
    gap (S.filter P) c + gap (S.filter fun x ↦ ¬P x) c = gap S c := by
  have he : ∀ (Q : ℂ → Prop) [DecidablePred Q], (∀ x, Q (2*c-x) ↔ Q x) →
      gap (S.filter Q) c = ∑ x ∈ S.filter Q, if 2*c-x ∉ S then 1 else 0 := by
    intro Q dq h
    unfold gap
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [Finset.mem_filter,h x,(Finset.mem_filter.mp hx).2]
  rw [he P hp, he _ (fun x ↦ not_congr (hp x)),Finset.sum_filter_add_sum_filter_not]
  exact (Finset.card_filter _ _).symm

theorem gap_record (S : Finset ℂ) {t s : ℂ} (h : t ≠ s) :
    ∃ Z : Set ℂ, Z.Finite ∧ t ∈ Z ∧ s ∈ Z ∧ (∀ x ∈ S, pinned Z x) ∧
      2*Z.ncard + (if t ∈ S then 1 else 0) + (if s ∈ S then 1 else 0) ≤
        gap S t + gap S s + 4 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let D : Set ℂ := {t,s}
    have ht : t ∈ D := by simp [D]
    have hs : s ∈ D := by simp [D]
    by_cases hf : ∀ x ∈ S, pinned D x
    · refine ⟨D,Set.finite_singleton s |>.insert t,ht,hs,hf,?_⟩
      have h₂ : D.ncard ≤ 2 := by simpa [D] using Set.ncard_insert_le t {s}
      have := gap_hits S h
      omega
    push_neg at hf
    obtain ⟨x,hx,hf⟩ := hf
    let P := fun z ↦ pinned (insert x D) z ∧ ¬pinned D z
    let A := S.filter P
    let B := S.filter fun z ↦ ¬P z
    have hp : P x := ⟨pinned_mem (Set.mem_insert _ _),hf⟩
    have hm : ∀ c ∈ D, gap A c + gap B c = gap S c := by
      intro c hc
      apply gap_filter
      intro z
      simp only [P,pinned_mirror hc,pinned_mirror (Set.mem_insert_of_mem x hc)]
    have ht' : t ∉ A := fun h ↦ (Finset.mem_filter.mp h).2.2 (pinned_mem ht)
    have hs' : s ∉ A := fun h ↦ (Finset.mem_filter.mp h).2.2 (pinned_mem hs)
    have ha : 2 ≤ gap A t + gap A s :=
      (gap_pair h ⟨x,Finset.mem_filter.mpr ⟨hx,hp⟩⟩).2 ht' hs'
    have hb : B ⊂ S :=
      ⟨Finset.filter_subset _ _,fun he ↦ (Finset.mem_filter.mp (he hx)).2 hp⟩
    obtain ⟨Z,hz,htz,hsz,hf',hc⟩ := ih B hb
    refine ⟨insert x Z,hz.insert _,Set.mem_insert_of_mem _ htz,
      Set.mem_insert_of_mem _ hsz,?_,?_⟩
    · intro z hz'
      by_cases hP : P z
      · exact pinned_mono hP.1 (Set.insert_subset_insert (by
          exact Set.insert_subset htz (Set.singleton_subset_iff.mpr hsz)))
      exact pinned_mono (hf' z (Finset.mem_filter.mpr ⟨hz',hP⟩)) (Set.subset_insert _ _)
    · have he : ∀ c ∈ D, c ∈ B ↔ c ∈ S := by
        intro c he
        simp [B,P,pinned_mem he]
      simp only [he t ht,he s hs] at hc
      have := Set.ncard_insert_le x Z
      have := hm t ht
      have := hm s hs
      omega

end TerminalGeometry.Terminal.Quadrics

end

end MirrorComponents

section MirrorLoss

/-!
# Geometric multiplicities at two centers

Each level set of the multiplicity function has its own parity constraint.
Only its support requires scalar parameters.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

def loss (S : Finset ℂ) (m : ℂ → ℕ) (c : ℂ) : ℕ :=
  ∑ x ∈ S, (m x - m (2*c-x))

theorem loss_level (S : Finset ℂ) (m : ℂ → ℕ) (h : ∀ x, 0 < m x → x ∈ S)
    (c : ℂ) :
    loss S m c = gap (S.filter fun x ↦ 0 < m x) c + loss S (fun x ↦ m x - 1) c := by
  unfold loss gap
  rw [Finset.card_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he : ∀ a : ℂ, a ∈ S.filter (fun y ↦ 0 < m y) ↔ 0 < m a :=
    fun a ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun ha ↦ Finset.mem_filter.mpr ⟨h a ha,ha⟩⟩
  simp only [he]
  split_ifs <;> omega

theorem loss_hits (S : Finset ℂ) (m : ℂ → ℕ) (hs : ∀ x, 0 < m x → x ∈ S)
    {t s : ℂ} (h : t ≠ s) (n : ℕ) (hn : ∀ x, m x ≤ n) :
    m t + m s ≤ loss S m t + loss S m s := by
  induction n generalizing m with
  | zero =>
    have := hn t
    have := hn s
    omega
  | succ n ih =>
    have ht := ih (fun x ↦ m x - 1) (fun x hx ↦ hs x (by dsimp at hx; omega))
      (fun x ↦ by dsimp; have := hn x; omega)
    dsimp only at ht
    have he := gap_hits (S.filter fun x ↦ 0 < m x) h
    have he' : ∀ a : ℂ, a ∈ S.filter (fun y ↦ 0 < m y) ↔ 0 < m a :=
      fun a ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun ha ↦ Finset.mem_filter.mpr ⟨hs a ha,ha⟩⟩
    simp only [he'] at he
    rw [loss_level S m hs t,loss_level S m hs s]
    split_ifs at he <;> omega

theorem loss_record (S : Finset ℂ) (m : ℂ → ℕ) (hs : ∀ x, x ∈ S ↔ 0 < m x)
    {t s : ℂ} (h : t ≠ s) (n : ℕ) (hn : ∀ x, m x ≤ n) :
    ∃ Z : Set ℂ, Z.Finite ∧ t ∈ Z ∧ s ∈ Z ∧ (∀ x ∈ S, pinned Z x) ∧
      2*Z.ncard + m t + m s ≤ loss S m t + loss S m s + 4 := by
  obtain ⟨Z,hz,ht,hs',hp,hc⟩ := gap_record S h
  refine ⟨Z,hz,ht,hs',hp,?_⟩
  have he := loss_hits S (fun x ↦ m x - 1)
    (fun x hx ↦ (hs x).mpr (by dsimp at hx; omega)) h n (fun x ↦ by dsimp; have := hn x; omega)
  dsimp only at he
  have hf : S.filter (fun x ↦ 0 < m x) = S := Finset.filter_true_of_mem
    (fun x hx ↦ (hs x).mp hx)
  rw [loss_level S m (fun x ↦ (hs x).mpr) t,loss_level S m (fun x ↦ (hs x).mpr) s,hf]
  simp only [hs] at hc
  split_ifs at hc <;> omega

end TerminalGeometry.Terminal.Quadrics

end

end MirrorLoss

section LossRemoval

/-!
# Change of the reflection loss at a single pair of opposite weights
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

theorem loss_remove (S : Finset ℂ) (m r : ℂ → ℕ) (c p : ℂ)
    (he : ∀ x, x ≠ p → x ≠ 2*c-p → m x = r x) :
    loss S m c + 2*(m p*m (2*c-p)) ≤
      loss S r c + (m p)^2 + (m (2*c-p))^2 := by
  let q := 2*c-p
  have hi : 2*c-q = p := by unfold q; ring
  have hv : loss S m c ≤ loss S r c +
      (∑ x ∈ S, if x = p then m p - m q else 0) +
      (∑ x ∈ S, if x = q then m q - m p else 0) := by
    unfold loss
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x = p
    · rw [hx,if_pos rfl]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    by_cases hy : x = q
    · rw [hy,if_pos rfl,hi]
      exact Nat.le_add_left _ _
    have hz : 2*c-x ≠ p := fun h ↦ hy (by unfold q; linear_combination -h)
    have hz' : 2*c-x ≠ q := fun h ↦ hx (by unfold q at h; linear_combination -h)
    rw [he x hx hy,he _ hz hz']
    omega
  rw [Finset.sum_ite_eq' S p (fun _ ↦ m p - m q),
      Finset.sum_ite_eq' S q (fun _ ↦ m q - m p)] at hv
  have ha : m p - m q + (m q - m p) + 2*(m p*m q) ≤ (m p)^2 + (m q)^2 := by
    have aux : ∀ x y : ℕ, x ≤ y → y - x + 2*(x*y) ≤ x^2 + y^2 := by
      intro x y h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      nlinarith [show k ≤ k^2 by nlinarith]
    rcases le_total (m p) (m q) with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add]
      exact aux _ _ h
    · rw [Nat.sub_eq_zero_of_le h,add_zero,mul_comm (m p),add_comm ((m p)^2)]
      exact aux _ _ h
  change loss S m c + 2*(m p*m q) ≤ loss S r c + (m p)^2 + (m q)^2
  split_ifs at hv <;> omega

end TerminalGeometry.Terminal.Quadrics

end

end LossRemoval

section UnmovedKernel

/-!
# A shifted image retains all eigenspaces except the one being removed
-/
noncomputable section
open Module
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

theorem nullity_retained (h : Stable A U) (he : b ≠ a) :
    nullity (factor (part (h.shifted a)) b) = nullity (factor (part h) b) := by
  rw [shifted_nullity,shifted_nullity]
  apply congrArg (fun W : Submodule ℂ V ↦ finrank ℂ W)
  refine le_antisymm (inf_le_inf_right _ (h.shift a)) (le_inf ?_ inf_le_right)
  intro x hx
  have hb : A x = b • x := by
    have := LinearMap.mem_ker.mp hx.2
    rwa [factor_apply,sub_eq_zero] at this
  apply ((U.map (factor A a)).smul_mem_iff (sub_ne_zero.mpr he)).mp
  exact ⟨x,hx.1,by rw [factor_apply,hb,sub_smul]⟩

theorem self_retained (h : Stable A U) (he : b ≠ 0) :
    nullity (factor (part h.image) b) = nullity (factor (part h) b) := by
  have := nullity_retained h he
  rw [shifted_nullity,show factor A 0 = A by simp [factor]] at this
  exact (shifted_nullity _ _).trans this

def spectrumAt (A : Module.End ℂ V) (c x : ℂ) : ℕ :=
  nullity (factor A ((x-c)/2))

theorem spectrumAt_self (h : Stable A U) (c : ℂ) {x : ℂ} (he : x ≠ c) :
    spectrumAt (part h.image) c x = spectrumAt (part h) c x :=
  self_retained h (div_ne_zero (sub_ne_zero.mpr he) two_ne_zero)

theorem spectrumAt_pair (h : Stable A U) (c a : ℂ) {x : ℂ} (hp : x ≠ c+2*a)
    (hq : x ≠ 2*c-(c+2*a)) :
    spectrumAt (part ((h.shifted a).shifted (-a))) c x = spectrumAt (part h) c x := by
  have ha : (x-c)/2 ≠ a := fun e ↦ hp (by linear_combination 2*e)
  have hb : (x-c)/2 ≠ -a := fun e ↦ hq (by linear_combination 2*e)
  exact (nullity_retained (h.shifted a) hb).trans (nullity_retained h ha)

end TerminalGeometry.Terminal.Quadrics

end

end UnmovedKernel

section LayerLoss

/-!
# The reflection loss under the self and opposite-pair steps
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

theorem self_loss (S : Finset ℂ) (c : ℂ) (h : Stable A U) :
    loss S (spectrumAt (part h) c) c = loss S (spectrumAt (part h.image) c) c := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x = c
  · subst x
    simp [show 2*c-c = c by ring]
  have he : 2*c-x ≠ c := fun h ↦ hx (by linear_combination -h)
  rw [spectrumAt_self h c hx,spectrumAt_self h c he]

theorem pair_loss (S : Finset ℂ) (c : ℂ) (h : Stable A U) (a : ℂ) :
    loss S (spectrumAt (part h) c) c +
      2*(nullity (factor (part h) a)*nullity (factor (part h) (-a))) ≤
      loss S (spectrumAt (part ((h.shifted a).shifted (-a))) c) c +
        (nullity (factor (part h) a))^2 + (nullity (factor (part h) (-a)))^2 := by
  have he := loss_remove S (spectrumAt (part h) c)
    (spectrumAt (part ((h.shifted a).shifted (-a))) c) c (c+2*a)
    (fun _ hp hq ↦ (spectrumAt_pair h c a hp hq).symm)
  unfold spectrumAt at he
  rw [show (c+2*a-c)/2 = a by ring,show (2*c-(c+2*a)-c)/2 = -a by ring] at he
  exact he

end TerminalGeometry.Terminal.Quadrics

end

end LayerLoss

section FormCeiling

/-!
# Quadratic eigenvectors in a small image
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

theorem triangle_bound (A : Module.End ℂ V) (s : Bool) :
    size A s ≤ (triangle (finrank ℂ V) s).card := by
  let Y := Fin 0 → ℂ
  let b := finBasis ℂ V
  let F : solutions A s →ₗ[ℂ] Y := 0
  let I := triangle (finrank ℂ V) s
  have he : size A s ≤ finrank ℂ Y + Fintype.card ↥I := by
    apply evaluations (Y := Y) F (fun p : ↥I ↦ b p.val.1) (fun p ↦ b p.val.2)
    intro C _ hc
    refine Subtype.ext (b.ext fun i ↦ b.ext fun j ↦ ?_)
    exact all_pairs b C (fun p hp ↦ hc ⟨p,hp⟩) i j
  simpa only [Y,I,Module.finrank_pi,Fintype.card_fin,zero_add,Fintype.card_coe] using he

theorem form_ceiling (h : Stable A U) :
    2*size (part h) false + finrank ℂ (U.map A) ≤
      (nullity (part h))^2 + nullity (part h) + (finrank ℂ (U.map A))^2 := by
  have hs := h.self.self_bound false
  simp only [Bool.not_false] at hs
  have := triangle_bound (part h.image) true
  have := triangle_count (finrank ℂ (U.map A))
  have := triangle_count (nullity (part h))
  omega

theorem form_two (h : Stable A U) (hn : finrank ℂ U ≤ 2)
    (hz : nullity (part h) ≤ 1) : size (part h) false ≤ 1 := by
  have hr := restricted_rank h
  have hs := form_ceiling h
  have hc : finrank ℂ (U.map A) ≤ 2 := by omega
  interval_cases nullity (part h) <;> interval_cases finrank ℂ (U.map A) <;> omega

theorem form_one (h : Stable A U) (hn : finrank ℂ U ≤ 1)
    (hz : nullity (part h) = 0) : size (part h) false = 0 := by
  have hr := restricted_rank h
  have hs := form_ceiling h
  have hc : finrank ℂ (U.map A) ≤ 1 := by omega
  rw [hz] at hs
  interval_cases finrank ℂ (U.map A) <;> omega

theorem form_four (h : Stable A U) (hn : finrank ℂ U = 4)
    (hz : nullity (part h) = 2) : size (part h) false ≤ 4 := by
  have hr := restricted_rank h
  have hs := form_ceiling h
  rw [hz,show finrank ℂ (U.map A) = 2 by omega] at hs
  omega

end TerminalGeometry.Terminal.Quadrics

end

end FormCeiling

section SurvivingLetters

/-!
# Peeling an opposite pair preserves every other letter kernel
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

theorem kernel_survives (h : Stable A U) {b : ℂ} (hb : b ≠ a) :
    nullity (factor (part (h.shifted a)) b) = nullity (factor (part h) b) := by
  rw [shifted_nullity,shifted_nullity]
  suffices he : U.map (factor A a) ⊓ LinearMap.ker (factor A b) =
      U ⊓ LinearMap.ker (factor A b) by rw [he]
  refine le_antisymm (inf_le_inf_right _ (h.shift a)) (le_inf ?_ inf_le_right)
  intro x hx
  have hf : A x = b • x := sub_eq_zero.mp (by
    rw [← factor_apply]; exact (LinearMap.mem_ker.mp hx.2))
  apply ((U.map (factor A a)).smul_mem_iff (sub_ne_zero.mpr hb)).mp
  exact ⟨x,hx.1,by rw [factor_apply,hf,sub_smul]⟩

theorem peel (h : Stable A U) (ha : a ≠ 0) :
    ∃ (W : Submodule ℂ V) (hw : Stable A W), W ≤ U ∧
      finrank ℂ W + nullity (factor (part h) a) + nullity (factor (part h) (-a)) =
        finrank ℂ U ∧
      size (part h) false ≤ size (part hw) false +
        nullity (factor (part h) a)*nullity (factor (part h) (-a)) ∧
      nullity (part hw) = nullity (part h) ∧
      ∀ b : ℂ, b ≠ a → b ≠ -a →
        nullity (factor (part hw) b) = nullity (factor (part h) b) := by
  have hk (b : ℂ) (hb : b ≠ a) (hb' : b ≠ -a) :
      nullity (factor (part ((h.shifted a).shifted (-a))) b) =
        nullity (factor (part h) b) :=
    (kernel_survives (h.shifted a) hb').trans (kernel_survives h hb)
  refine ⟨_,(h.shifted a).shifted (-a),((h.shifted a).shift (-a)).trans (h.shift a),
    ?_,(h.double a).pair_bound ha false,?_,hk⟩
  · have := shifted_rank h a
    have := paired_rank h ha
    omega
  simpa only [factor,zero_smul,sub_zero] using hk 0 (Ne.symm ha)
    (Ne.symm (neg_ne_zero.mpr ha))

end TerminalGeometry.Terminal.Quadrics

end

end SurvivingLetters

section ThinForms

/-!
# Two independent balanced forms need two distinct opposite pairs

In dimension four, if a cyclic operator has at least three distinct
eigenvalues, a single opposite pair cannot account for both forms.
The pair {0,0} is permitted.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

def Thin (A : Module.End ℂ V) : Prop := ∀ a, nullity (factor A a) ≤ 1

def Root (A : Module.End ℂ V) (a : ℂ) : Prop := 0 < nullity (factor A a)

def Matched (A : Module.End ℂ V) (a : ℂ) : Prop := Root A a ∧ Root A (-a)

theorem Thin.rest (h : Stable A U) (hw : Stable A W) (hl : W ≤ U)
    (ht : Thin (part h)) : Thin (part hw) := by
  intro b
  apply le_trans _ (ht b)
  rw [shifted_nullity,shifted_nullity]
  exact Submodule.finrank_mono (inf_le_inf_right _ hl)

omit [FiniteDimensional ℂ V] in
theorem Thin.center (ht : Thin A) : nullity A ≤ 1 := by
  simpa only [factor,zero_smul,sub_zero] using ht 0

theorem root_exists (A : Module.End ℂ V) (hn : 0 < finrank ℂ V) :
    ∃ a, Root A a := by
  letI : Nontrivial V := finrank_pos_iff.mp hn
  obtain ⟨a,ha⟩ := A.exists_eigenvalue
  refine ⟨a,Nat.pos_of_ne_zero fun he ↦ Module.End.hasEigenvalue_iff.mp ha ?_⟩
  rw [Module.End.eigenspace_def]
  exact Submodule.finrank_eq_zero.mp he

theorem small_invertible (h : Stable A U) (ht : Thin (part h))
    (hn : finrank ℂ U ≤ 3) (hz : nullity (part h) = 0) :
    size (part h) false ≤ 1 := by
  by_cases h₂ : finrank ℂ U ≤ 2
  · exact form_two h h₂ (by omega)
  obtain ⟨a,ha⟩ := root_exists (part h) (by omega)
  have he : a ≠ 0 := by
    rintro rfl
    simp only [Root,factor,zero_smul,sub_zero,hz,lt_self_iff_false] at ha
  obtain ⟨W,hw,_,hm,hs,hh,_⟩ := peel h he
  have h₁ : nullity (factor (part h) a) = 1 := le_antisymm (ht a) ha
  rw [h₁,one_mul] at hs
  rcases Nat.eq_zero_or_pos (nullity (factor (part h) (-a))) with hl|hl
  · have := form_two hw (by omega) (by omega)
    omega
  have := form_one hw (by omega) (by omega)
  have := ht (-a)
  omega

def Many (A : Module.End ℂ V) : Prop :=
  ∀ a b, ∃ c, Root A c ∧ c ≠ a ∧ c ≠ b

def Collision (A : Module.End ℂ V) : Prop :=
  ∃ a b, Matched A a ∧ Matched A b ∧ b ≠ a ∧ b ≠ -a

theorem unpaired_loss (h : Stable A U) (ht : Thin (part h))
    (ha : Root (part h) a) (hn : ¬ Root (part h) (-a)) :
    ∃ (W : Submodule ℂ V) (hw : Stable A W), Thin (part hw) ∧
      finrank ℂ W + 1 = finrank ℂ U ∧
      size (part h) false ≤ size (part hw) false ∧
      nullity (part hw) = nullity (part h) ∧
      ∀ b : ℂ, b ≠ a → b ≠ -a → (Root (part hw) b ↔ Root (part h) b) := by
  have he : a ≠ 0 := by rintro rfl; rw [neg_zero] at hn; contradiction
  obtain ⟨W,hw,hl,hm,hs,hz,hk⟩ := peel h he
  have h₀ : nullity (factor (part h) (-a)) = 0 := Nat.eq_zero_of_not_pos hn
  have h₁ : nullity (factor (part h) a) = 1 := le_antisymm (ht a) ha
  rw [h₁,h₀,add_zero] at hm
  rw [h₀,mul_zero,add_zero] at hs
  exact ⟨W,hw,ht.rest h hw hl,hm,hs,hz,fun b hb hb' ↦ by
    unfold Root
    rw [hk b hb hb']⟩

theorem two_pairs (h : Stable A U) (ht : Thin (part h)) (hn : finrank ℂ U ≤ 4)
    (hm : Many (part h)) (hs : 2 ≤ size (part h) false) : Collision (part h) := by
  by_cases hh : ∀ a, Root (part h) a → Root (part h) (-a)
  · obtain ⟨a,ha,_,_⟩ := hm 0 0
    obtain ⟨b,hb,hb₁,hb₂⟩ := hm a (-a)
    exact ⟨a,b,⟨ha,hh a ha⟩,⟨hb,hh b hb⟩,hb₁,hb₂⟩
  push_neg at hh
  obtain ⟨a,ha,ha'⟩ := hh
  obtain ⟨W,hw,ht',hw',hs',hz,hr⟩ := unpaired_loss h ht ha ha'
  have h₀ : 0 < nullity (part h) := by
    by_contra! hz'
    have := small_invertible hw ht' (by omega) (by omega)
    omega
  obtain ⟨b,hb,hb₁,hb₂⟩ := hm a 0
  have hb' : b ≠ -a := fun h ↦ ha' (h ▸ hb)
  have hm' : Root (part h) (-b) := by
    by_contra he
    have h₁ : -b ≠ a := fun h ↦ hb' (by rw [← h,neg_neg])
    have h₂ : -b ≠ -a := fun h ↦ hb₁ (neg_injective h)
    obtain ⟨X,hx,ht'',hx',hs'',_⟩ := unpaired_loss hw ht' ((hr b hb₁ hb').mpr hb)
      (fun h ↦ he ((hr (-b) h₁ h₂).mp h))
    have := form_two hx (by omega) ht''.center
    omega
  have hc : Matched (part h) 0 := by
    simpa only [Matched,Root,neg_zero,factor,zero_smul,sub_zero,and_self]
  exact ⟨0,b,hc,⟨hb,hm'⟩,hb₂,by rwa [neg_zero]⟩

end TerminalGeometry.Terminal.Quadrics

end

end ThinForms

section SpectrumRecord

/-!
# Recording an endomorphism once the eigenvalues are fixed

At a step of kernel dimension h the incremental cost 2h(n-h)
saves h². The sum of these savings is at least n.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

open TerminalGeometry.Coordinates

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem root_ambient (h : Stable A U) (hr : Root (part h) a) : Root A a := by
  unfold Root at hr ⊢
  rw [shifted_nullity] at hr
  exact hr.trans_le (Submodule.finrank_mono inf_le_right)

theorem fixed_spectrum (h : Stable A U) {Z : Set ℂ} (hz : Z.Finite)
    (hZ : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ a, Root A a → σ a = a) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + finrank ℂ U ≤ Z.ncard + (finrank ℂ U)^2 := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · refine ⟨Z,hz,Set.Subset.rfl,?_,by simp⟩
      intro σ _ _ x hx
      rw [Submodule.finrank_eq_zero.mp hn,Submodule.mem_bot] at hx
      have he : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
      rw [hx,map_zero,he,map_zero]
    obtain ⟨a,ha⟩ := root_exists (part h) (by omega)
    have hh := shifted_rank h a
    have ht : 0 < nullity (factor (part h) a) := ha
    have hm : finrank ℂ (U.map (factor A a)) < n := by omega
    obtain ⟨X,hx,hz',hr,hk⟩ := ih _ hm (h.shifted a) rfl
    obtain ⟨Y,hy,hxy,hc,he⟩ := Transport.records.lift C (h.shift a) hr hx
    have hs := hz'.trans hxy
    refine ⟨Y,hy,hs,fun σ hσ hf ↦ he σ hσ hf
      (hZ σ (fun z h ↦ hf z (hs h)) a (root_ambient _ ha)),?_⟩
    let m := finrank ℂ (U.map (factor A a))
    change Y.ncard ≤ X.ncard + 2*m*(finrank ℂ U-m) at hc
    change X.ncard + m ≤ Z.ncard + m^2 at hk
    change m + nullity (factor (part h) a) = finrank ℂ U at hh
    rw [Nat.sub_eq_of_eq_add' hh.symm] at hc
    have he' : n^2 = m^2 + 2*m*nullity (factor (part h) a) +
        nullity (factor (part h) a)^2 := by rw [← add_sq,hh,hn]
    have : nullity (factor (part h) a) ≤ nullity (factor (part h) a)^2 := by nlinarith
    omega

end TerminalGeometry.Terminal.Quadrics

end

end SpectrumRecord

section SpectrumLift

/-!
# Extending a matrix record without paying again for the chosen root
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem lift_pinned (h : Stable A U) {Z : Set ℂ} (hf : Z.Finite) (hp : pinned Z a)
    (hr : C.records A (U.map (factor A a)) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + (finrank ℂ (U.map (factor A a)))^2 +
        (nullity (factor (part h) a))^2 ≤ Z.ncard + (finrank ℂ U)^2 := by
  obtain ⟨Y,hy,hz,hc,he⟩ := Transport.records.lift C (h.shift a) hr hf
  refine ⟨Y,hy,hz,fun σ hu hσ ↦ he σ hu hσ (pinned_mono hp hz σ hσ),?_⟩
  have hh := shifted_rank h a
  let m := finrank ℂ (U.map (factor A a))
  let b := nullity (factor (part h) a)
  change Y.ncard ≤ Z.ncard + 2*m*(finrank ℂ U-m) at hc
  change m + b = finrank ℂ U at hh
  rw [Nat.sub_eq_of_eq_add' hh.symm] at hc
  change Y.ncard + m^2 + b^2 ≤ _
  rw [← hh,add_sq]
  omega

theorem lift_pinned_zero (h : Stable A U) {Z : Set ℂ} (hf : Z.Finite)
    (hr : C.records A (U.map A) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + (finrank ℂ (U.map A))^2 + nullity (part h)^2 ≤
        Z.ncard + (finrank ℂ U)^2 := by
  have he := lift_pinned C h hf (show pinned Z 0 from fun σ _ ↦ map_zero σ)
  rw [show factor A 0 = A by simp [factor],show factor (part h) 0 = part h by simp [factor]] at he
  exact he hr

theorem lift_pinned_pair (h : Stable A U) (ha : a ≠ 0) {Z : Set ℂ} (hf : Z.Finite)
    (hp : pinned Z a) (hr : C.records A ((U.map (factor A a)).map (factor A (-a))) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + (finrank ℂ ((U.map (factor A a)).map (factor A (-a))))^2 +
        (nullity (factor (part h) a))^2 + (nullity (factor (part h) (-a)))^2 ≤
          Z.ncard + (finrank ℂ U)^2 := by
  have hp' : pinned Z (-a) := fun σ hσ ↦ by rw [map_neg,hp σ hσ]
  obtain ⟨X,hx,hz,hr',hk⟩ := lift_pinned C (h.shifted a) hf hp' hr
  obtain ⟨Y,hy,hm,hr'',hc⟩ := lift_pinned C h hx (pinned_mono hp hz) hr'
  refine ⟨Y,hy,hz.trans hm,hr'',?_⟩
  have he := shifted_rank (h.shifted a) (-a)
  rw [Nat.add_left_cancel (he.trans (paired_rank h ha).symm)] at hk
  omega

end TerminalGeometry.Terminal.Quadrics

end

end SpectrumLift

section PinnedBudget

/-!
# Recording the operator with the entire spectrum specified

The geometric multiplicity at the center is the only possible excess.
In a pair step the squared difference pays for the loss of unmatched
eigenvectors. In a self step the next sign is opposite.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {ι : Type} [Fintype ι] (C : Transport V ι) (Z : Set ℂ) (S : Finset ℂ) (c : ℂ)

def PinnedBudget (h : Stable A U) (s : Bool) : Prop :=
  ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
    Y.ncard + 2*size (part h) s + loss S (spectrumAt (part h) c) c ≤
      Z.ncard + (finrank ℂ U)^2 + (if s then 0 else nullity (part h))

omit [Fintype ι] in
theorem pinned_zero (h : Stable A U) (hn : finrank ℂ U = 0) (s : Bool) (hf : Z.Finite) :
    PinnedBudget C Z S c h s := by
  obtain ⟨X,_,_,hb⟩ := charged_zero C h hn s
  have hl : loss S (spectrumAt (part h) c) c = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have he := shifted_rank h ((x-c)/2)
    unfold spectrumAt
    omega
  have hz : nullity (part h) = 0 := by have := restricted_rank h; omega
  have he : X.ncard = 0 ∧ size (part h) s = 0 := by
    unfold Budget at hb
    rw [hn] at hb
    omega
  refine ⟨Z,hf,Set.Subset.rfl,?_,by simp [he.2,hl,hn,hz]⟩
  intro σ hσ _ x hx
  rw [Submodule.finrank_eq_zero.mp hn,Submodule.mem_bot] at hx
  have he' : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
  rw [hx,map_zero,he',map_zero]

theorem pinned_self (h : Stable A U) (s : Bool) (ih : PinnedBudget C Z S c h.image (!s)) :
    PinnedBudget C Z S c h s := by
  obtain ⟨X,hx,hz,hr,hb⟩ := ih
  obtain ⟨Y,hy,hxy,hr',hk⟩ := lift_pinned_zero C h hx hr
  refine ⟨Y,hy,hz.trans hxy,hr',?_⟩
  rw [self_loss S c h]
  have ht := h.self.self_bound s
  have hu := triangle_count (nullity (part h))
  have := nullity_decreases h
  cases s <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    at hb ht ⊢ <;> omega

theorem pinned_pair (h : Stable A U) (s : Bool) (ha : a ≠ 0) (hp : pinned Z a)
    (ih : PinnedBudget C Z S c ((h.shifted a).shifted (-a)) s) :
    PinnedBudget C Z S c h s := by
  obtain ⟨X,hx,hz,hr,hb⟩ := ih
  obtain ⟨Y,hy,hxy,hr',hk⟩ := lift_pinned_pair C h ha hx (pinned_mono hp hz) hr
  refine ⟨Y,hy,hz.trans hxy,hr',?_⟩
  have ht := (h.double a).pair_bound ha s
  have hl := pair_loss S c h a
  have hu : nullity (part ((h.shifted a).shifted (-a))) ≤ nullity (part h) := by
    rw [restricted_nullity,restricted_nullity]
    exact Submodule.finrank_mono
      (inf_le_inf_right _ (((h.shifted a).shift (-a)).trans (h.shift a)))
  split_ifs at * <;> omega

theorem pinned_budget (h : Stable A U) (s : Bool) (hf : Z.Finite)
    (hz : ∀ a, Root A a → pinned Z a) :
    PinnedBudget C Z S c h s := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U s with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · exact pinned_zero C Z S c h hn s hf
    rcases Nat.eq_zero_or_pos (nullity (part h)) with he|he
    · obtain ⟨a,ha,hh⟩ := nonzero_shift h (by omega) he
      apply pinned_pair C Z S c h s ha (hz a (root_ambient h hh))
      have := shifted_rank h a
      have := paired_rank h ha
      exact ih (finrank ℂ ((U.map (factor A a)).map (factor A (-a)))) (by omega) _ _ rfl
    apply pinned_self C Z S c h
    have := restricted_rank h
    exact ih (finrank ℂ (U.map A)) (by omega) _ _ rfl

end TerminalGeometry.Terminal.Quadrics

end

end PinnedBudget

section PinnedMatrix

/-!
# A matrix parameter bound with a shared record of the spectrum
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem ambient_pinned (A : Module.End ℂ V) {Z : Set ℂ} (S : Finset ℂ) (c : ℂ)
    (hf : Z.Finite) (hz : ∀ a, Root A a → pinned Z a) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A ⊤ Y ∧
      Y.ncard + 2*size A false + loss S (spectrumAt A c) c ≤
        Z.ncard + (finrank ℂ V)^2 + nullity A := by
  obtain ⟨Y,hy,hs,hr,hb⟩ := pinned_budget C Z S c (stable_top A) false hf hz
  refine ⟨Y,hy,hs,hr,?_⟩
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  have he : spectrumAt (part (stable_top A)) c = spectrumAt A c := by
    funext x
    rw [spectrumAt,spectrumAt,shifted_nullity,top_inf_eq]
    rfl
  rw [he,restricted_nullity,top_inf_eq,finrank_top,if_neg Bool.false_ne_true] at hb
  unfold nullity
  omega

variable {n : ℕ} {T : Square n}

theorem pinned_entries (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite) (hp : pinned Z a)
    (hr : (vectorTransport n).records (letters T - a • 1) ⊤ Z) :
    trSize k (Flow.entries T) ≤ Z.ncard := by
  have hs : Flow.entries T ⊆ fieldOf k Z := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have hf : ∀ z ∈ Z, σ z = z := fun z h ↦ hσ.1 z (subset_fieldOf k _ h)
    have he := hr σ (fun _ _ ↦ trivial) hf
    have hb := Transport.onPlane.unshift (vectorTransport n) he (hp σ hf) (basisVector i)
      Submodule.mem_top
    have hi : (vectorTransport n).act σ (basisVector i) = basisVector i := by
      funext l
      simp only [vectorTransport,Function.comp_apply,basisVector,Pi.single_apply]
      split <;> simp
    rw [hi,letters_basis] at hb
    exact congrFun hb j
  exact (trSize_le_of_subset k hz hs).trans (trSize_le k hz)

theorem pinned_shift (T : Square n) {c : ℂ} {Z : Set ℂ} (hp : c ∈ Z)
    (hz : ∀ z, 0 < mult T z → pinned Z z) (a : ℂ)
    (hr : Root (letters T - (c/2) • 1) a) : pinned Z a := by
  have he : 0 < mult T (c+2*a) := by
    unfold mult
    rw [← shift_plus T c,show (c+2*a-c)/2 = a by ring]
    exact hr
  intro σ hσ
  have ht := hz _ he σ hσ
  have h₂ : σ 2 = 2 := by rw [one_add_one_eq_two.symm,map_add,map_one]
  rw [map_add,map_mul,hσ c hp,h₂] at ht
  exact mul_left_cancel₀ two_ne_zero (add_left_cancel ht)

theorem pinned_cost (k : Subfield ℂ) (T : Square n) (S : Finset ℂ)
    {c : ℂ} {Z : Set ℂ} (hf : Z.Finite) (hp : c ∈ Z)
    (hz : ∀ z, 0 < mult T z → pinned Z z) :
    trSize k (Flow.entries T) + 2*size (letters T - (c/2) • 1) false + loss S (mult T) c ≤
      Z.ncard + n^2 + mult T c := by
  obtain ⟨Y,hy,hs,hr,hb⟩ := ambient_pinned (vectorTransport n) _ S c hf
    (pinned_shift T hp hz)
  have ha : pinned Y (c/2) := by
    intro σ hσ
    have h₂ : σ 2 = 2 := by rw [one_add_one_eq_two.symm,map_add,map_one]
    rw [map_div₀,hσ _ (hs hp),h₂]
  have he := pinned_entries k hy ha hr
  have hm : spectrumAt (letters T - (c/2) • 1) c = mult T := by
    funext z
    rw [spectrumAt,shift_plus]
    rfl
  rw [hm,Module.finrank_pi,Fintype.card_fin] at hb
  exact (Nat.add_le_add_right (Nat.add_le_add_right he _) _).trans hb

end TerminalGeometry.Terminal.Quadrics

end

end PinnedMatrix

section TwoQuadrics

/-!
# Joint parameter bound for two distinct weights on quadrics

The two matrix estimates use one common set of scalar parameters.
Their reflection losses pay for all of those parameters beyond the
two centers, including the corrections at the centers themselves.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {n : ℕ}

theorem distinct_matrix (k : Subfield ℂ) (T : Square n) {t s : ℂ} (h : t ≠ s) :
    trSize k (Flow.entries T) + size (letters T - (t/2) • 1) false +
      size (letters T - (s/2) • 1) false ≤ n^2 + 2 := by
  let S := (finite_weights T).toFinset
  have hs : ∀ x, x ∈ S ↔ 0 < mult T x := fun _ ↦ Set.Finite.mem_toFinset _
  obtain ⟨Z,hz,ht,hu,hp,hb⟩ := loss_record S (mult T) hs h n
    (fun x ↦ by have := mult_rank T x; omega)
  have he : ∀ z, 0 < mult T z → pinned Z z := fun z h ↦ hp z ((hs z).mpr h)
  have := pinned_cost k T S hz ht he
  have := pinned_cost k T S hz hu he
  omega

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem distinct_cost (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (he : t ≠ s) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      finrank ℂ ((induced h T).eigenspace s) ≤ (embDim H)^2 + 2 := by
  have := distinct_matrix k T he
  have := eigenspace_size hd T t h
  have := eigenspace_size hd T s h
  omega

end TerminalGeometry.Terminal.Quadrics

end

end TwoQuadrics
