import HilbertModality.RowTail
import HilbertModality.RowNonzero

/-! Homogeneous rows given by evaluation at a covector. -/
noncomputable section
namespace HilbertModality.Rows
open TopLayer
abbrev Point := ℕ → ℂ

def ev (p : Point) : Row := fun a ↦ (a.map p).prod
def atDeg (k : ℕ) (f : Row) : Row := fun a ↦ if a.card = k then f a else 0
def point (p : Point) (k : ℕ) := atDeg k (ev p)
def axis (j : ℕ) : Point := fun i ↦ if i = j then 1 else 0
abbrev pure (i k : ℕ) : W := Multiset.replicate k i

variable {j i k n : ℕ}
@[simp] theorem pure_card (i k : ℕ) : (pure i k).card = k :=
  Multiset.card_replicate _ _

theorem pure_ne (hk : 0 < k) (hi : i ≠ j) : pure i k ≠ pure j k := by
  intro h
  have hh : i ∈ pure i k := Multiset.mem_replicate.mpr ⟨hk.ne',rfl⟩
  exact hi (Multiset.mem_replicate.mp (h ▸ hh : i ∈ pure j k)).2

theorem ev_cons (p : Point) (i : ℕ) (a : W) : ev p (i ::ₘ a) = p i * ev p a := by
  simp [ev]

theorem ev_add (p : Point) (a b : W) : ev p (a+b) = ev p a * ev p b := by
  simp [ev]

@[simp] theorem ev_pure (p : Point) (i k : ℕ) : ev p (pure i k) = p i ^ k := by
  simp [ev,pure]

theorem ev_axis (i : ℕ) (a : W) : ev (axis i) a = if a = pure i a.card then 1 else 0 := by
  by_cases h : a = pure i a.card
  · rw [if_pos h]
    conv_lhs => rw [h,ev_pure]
    simp [axis]
  rw [if_neg h]
  unfold pure at h
  rw [Multiset.eq_replicate_card] at h
  push_neg at h
  obtain ⟨j,hj,hn⟩ := h
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hj
  rw [ev_cons];simp [axis,hn]

theorem point_axis (i k : ℕ) : point (axis i) k = delta (pure i k) := by
  funext a
  by_cases h : a.card = k
  · simp [point,atDeg,h,ev_axis,delta]
  simp [point,atDeg,h,delta,show a ≠ pure i k from fun e ↦ h (by rw [e,pure_card])]

theorem point_at (p : Point) {a : W} (ha : a.card = k) : point p k a = ev p a :=
  if_pos ha

theorem point_support (p : Point) (k : ℕ) : Supported k (point p k) :=
  fun _ h ↦ if_neg h

theorem point_shift (p : Point) (hk : 0 < k) (i : ℕ) :
    shift i (point p (k+1)) = p i • point p k := by
  funext a
  by_cases hz : a = 0
  · simp [hz,shift_eval,point,atDeg,Ne.symm hk.ne']
  by_cases he : a.card = k <;> simp [shift_eval,hz,point,atDeg,ev_cons,he]

def act (A : Subst n) (p : Point) : Point := fun i ↦ ∑ j, A i j * p j.val

theorem pull_ev (A : Subst n) (a : W) (p : Point) :
    pull A a (ev p) = ev (act A p) a := by
  induction a using Multiset.induction_on with
  | empty => simp [ev]
  | cons i a ih =>
    rw [pull_cons,ev_cons,act,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have h := pull_map A (ev p) (p j.val • LinearMap.id) a
    simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul] at h
    simp_rw [ev_cons,← h,ih,smul_eq_mul,mul_assoc]

theorem pull_point (A : Subst n) {a : W} (p : Point) (h : a.card = k) :
    pull A a (point p k) = ev (act A p) a := by
  rw [← pull_ev]
  exact pull_congr _ _ fun _ he _ ↦ point_at p (he.trans h)

theorem act_axis (A : Subst n) (j : Fin n) (i : ℕ) :
    act A (axis j.val) i = A i j := by simp [act,axis,Fin.val_inj]

end HilbertModality.Rows

/-! A collection of homogeneous inverse systems can be joined across one layer. -/
namespace HilbertModality.Rows
open Lex

def hull (R : System) (k : ℕ) := Submodule.span ℂ (R k)

structure Layered (H : HF) (d : ℕ) (R : System) : Prop where
  size : ∀ k, 0 < k → k ≤ d → Sized k (coeff H k) (R k)
  homogeneous : ∀ k, 0 < k → k ≤ d → ∀ f ∈ R k, Supported k f
  step : ∀ k, 0 < k → k+1 ≤ d → ∀ f ∈ R (k+1), ∀ i, shift i f ∈ hull R k

def stop (H : HF) (R : System) (k : ℕ) : Set Row :=
  if k ≤ lastDegree H then R k else ∅

def place (R : System) (d : ℕ) (T : Set Row) (k : ℕ) : Set Row :=
  if k = d then T else R k

variable {H : HF} {d k n : ℕ} {R : System}

theorem hull_read (hk : 0 < k) : hull R k ≤ reads R :=
  Submodule.span_le.mpr fun _ hf ↦ read hk hf

theorem Layered.valid (h : Layered H (lastDegree H) R) (hw : wellFormed H) :
    Valid H (stop H R) where
  wf := hw
  size := fun k hk he ↦ by rw [stop,if_pos he];exact h.size k hk he
  cut := fun k _ he ↦ if_neg he.not_ge
  support := by
    intro k hk f hf a ha
    rw [stop] at hf
    split at hf
    · exact h.homogeneous _ hk (by assumption) _ hf a ha.ne'
    contradiction
  step := by
    intro k hk f hf i
    rw [stop] at hf
    split at hf
    · rename_i he
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      by_cases hj : j = 0
      · subst j;rw [(h.homogeneous _ hk he _ hf).first];simp
      apply hull_read (k := j) (by omega)
      rw [hull,stop,if_pos (by omega)]
      exact h.step _ (by omega) he _ hf _
    contradiction

theorem Layered.insert {T : Set Row} (h : Layered H d R)
    (hs : Sized (d+1) (coeff H (d+1)) T)
    (ho : ∀ f ∈ T, Supported (d+1) f)
    (ht : ∀ f ∈ T, ∀ i, shift i f ∈ hull R d) :
    Layered H (d+1) (place R (d+1) T) := by
  constructor
  · intro k hk he
    rw [place]
    split
    · subst k;exact hs
    exact h.size _ hk (by omega)
  · intro k hk he
    rw [place]
    split
    · subst k;exact ho
    exact h.homogeneous _ hk (by omega)
  intro k hk he f hf i
  rw [hull,place,if_neg (by omega)]
  rw [place] at hf
  split at hf
  · have : k = d := by omega
    subst k; exact ht f hf i
  exact h.step k hk (by omega) f hf i

def lex (H : HF) (k : ℕ) := plain (seg k (coeff H k))

theorem seg_full (hk : 0 < k) : seg k (monomialCount n k) = box n k := by
  rw [monomialCount,← Nat.multichoose_eq]
  apply Finset.eq_of_subset_of_card_le (seg_bounded le_rfl)
  rw [box_card,seg_card _ _ (by omega)]

theorem lex_cover (hk : 0 < k) (hh : monomialCount n k ≤ coeff H k) :
    plain (box n k) ⊆ lex H k := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := plain_mem hf
  rw [← seg_full hk] at ha
  exact delta_mem (seg_mono _ hh ha)

theorem lex_first (H : HF) : lex H 1 = plain (box (embDim H) 1) := by
  have h : monomialCount (embDim H) 1 = coeff H 1 := by simp [monomialCount,embDim]
  exact congrArg plain (h ▸ seg_full (n := embDim H) (k := 1) (by decide))

theorem lex_layered (h : Admissible H) (d : ℕ) : Layered H d (lex H) := by
  constructor
  · intro k hk _
    have hs := plain_size (s := seg k (coeff H k)) fun _ ht ↦ degree ht
    rw [seg_card _ _ (by omega)] at hs
    exact hs
  · intro k _ _ f hf
    obtain ⟨a,ha,rfl⟩ := plain_mem hf
    exact (degree ha) ▸ delta_support a
  intro k hk _ f hf i
  obtain ⟨b,hb,rfl⟩ := plain_mem hf
  apply show ∀ {f}, (∀ a ∉ seg k (coeff H k), f a = (0:ℂ)) → f ∈ hull (lex H) k from ?_
  · intro a ha
    rw [shift_eval];split
    · rfl
    exact if_neg (fun he : i ::ₘ a = b ↦ by
      subst b
      have ha' : a.card = k := Nat.succ.inj ((Multiset.card_cons i a).symm.trans (degree hb))
      have hb' : i ::ₘ a ∈ standard H := mem_standard.mpr (by rwa [degree hb])
      have htt := mem_standard.mp (erase_letter h i a hb')
      rw [ha'] at htt
      exact ha htt)
  intro f hf
  have he : f = ∑ a ∈ seg k (coeff H k), f a • delta a := by
    funext a
    by_cases ha : a ∈ seg k (coeff H k) <;> simp [Finset.sum_apply,delta,ha,hf]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (delta_mem ha))

end HilbertModality.Rows
