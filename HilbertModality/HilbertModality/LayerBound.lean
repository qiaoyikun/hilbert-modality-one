import HilbertModality.LayerOrbit

/-!
# A uniform lower bound for the last coefficient

Suppose a Hilbert function with embedding dimension n and last entry q
stays admissible when that entry is increased to m. Varying quotients
of the m-dimensional top power gives at least q(m-q) - n² + 1 parameters.
No assumption of maximal growth in the earlier degrees is needed.
-/
noncomputable section
namespace HilbertModality.TopLayer
open Module

abbrev seq (n : ℕ) (L : HF) (q : ℕ) : HF := [1,n] ++ L ++ [q]

variable {n q m : ℕ} {L : HF}

theorem degree (n : ℕ) (L : HF) (q : ℕ) :
    lastDegree (seq n L q) = L.length+1+1 := by
  simp [seq,lastDegree]

theorem size (n : ℕ) (L : HF) (q : ℕ) :
    radicalDim (seq n L q) = n + L.sum + q := by
  simp [seq,radicalDim,add_assoc]

theorem tail (n : ℕ) (L : HF) (q i : ℕ) (hi : i ≤ L.length+1+1) :
    ((seq n L q).drop i).sum = (([1,n] ++ L).drop i).sum + q := by
  have h : i ≤ ([1,n] ++ L).length := by simp; omega
  rw [seq,List.drop_append_of_le_length h,List.sum_append,List.sum_singleton]

theorem top_rank {β : Law (radicalDim (seq n L q))} (hb : β ∈ X (seq n L q)) :
    finrank ℂ (powerFromOne β (L.length+1)) = q := by
  rw [hb.2.2.2.2 _ (by rw [degree];omega),tail _ _ _ _ le_rfl,
    List.drop_eq_nil_of_le (by simp),List.sum_nil,zero_add]

theorem split_first {β : Law (radicalDim (seq n L q))} (hb : β ∈ X (seq n L q)) :
    ∃ U : Vec (radicalDim (seq n L q)) ≃ₗ[ℂ] Vec n × Vec (L.sum + q),
      ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1 := by
  apply decomposition
  · rw [hb.2.2.2.2 _ (by rw [degree];omega)]
    simp [seq]
  · rw [size,add_assoc]

theorem split_last {β : Law (radicalDim (seq n L q))} (hb : β ∈ X (seq n L q)) :
    ∃ E : Vec (radicalDim (seq n L q)) ≃ₗ[ℂ] Vec (n + L.sum) × Vec q,
      ∀ x, (E x).1 = 0 ↔ x ∈ powerFromOne β (L.length+1) :=
  decomposition _ (top_rank hb) (size n L q)

theorem lower {r : ℕ} (ha : Admissible (seq n L m)) (hw : wellFormed (seq n L q) = true)
    (hq : 0 < q) (hle : q ≤ m) (hd : r + (n*n + q*q - 1) ≤ m*q) :
    ModalityAtLeast (seq n L q) r := by
  obtain ⟨β,hb⟩ := ha.nonempty_X
  obtain ⟨U,hU⟩ := split_first hb
  obtain ⟨E,hE⟩ := split_last hb
  have hn := hb.2.2.2.1
  rw [degree] at hn
  let D : Vec (radicalDim (seq n L q)) ≃ₗ[ℂ] Vec (n+L.sum) × Vec q :=
    LinearEquiv.ofFinrankEq _ _ (by rw [size]; simp [Vec,finrank_prod])
  have hX (c : Mat m q) (hc : c ∈ full m q) : law E D β c ∈ X (seq n L q) := by
    obtain ⟨hs,ht,hz,hr⟩ := quotient_law (D := D) hE hb.2.1 hb.2.2.1 hn hc
    refine ⟨hw,hs,ht,by rw [degree];exact hz,?_⟩
    intro t ht'
    rw [degree] at ht'
    rcases ht'.eq_or_lt with he | he
    · rw [he,hz,finrank_bot,List.drop_eq_nil_of_le (by simp [seq]),List.sum_nil]
    · have h := hr t (by omega)
      rw [hb.2.2.2.2 _ (by rw [degree];omega),tail _ _ _ _ (by omega)] at h
      have h1 := size n L m
      have h2 := size n L q
      rw [tail _ _ _ _ (by omega)]
      omega
  have hp : ConstructibleSet (full m q) := by
    simpa only [compl_compl] using (bad m q).constructible.compl
  refine FamilyComparison.modality_of_parameters (k := n*n+q*q-1)
    (f := law E D β) hp hX ?_ ?_ ?_
  · intro i
    obtain ⟨p,hp'⟩ := poly E D β i
    exact ⟨p,fun x _ ↦ hp' x⟩
  · intro γ hg
    obtain ⟨V,hV⟩ := split_first hg
    obtain ⟨T,hT⟩ := split_last hg
    have hz := hg.2.2.2.1
    rw [degree] at hz
    exact bound hU hV hE hT hb.2.1 hn hg.2.2.1 hz D hq
  · rw [full_dim hle,natDim_le_natDim]
    exact hd

def capacity (H : HF) := macaulay (lastDegree H - 1) (coeff H (lastDegree H - 1))

theorem last_coeff (n : ℕ) (L : HF) (q : ℕ) :
    coeff (seq n L q) (L.length+2) = q := by
  have h : ([1,n] ++ L).length = L.length+2 := by simp
  unfold coeff seq
  rw [← h,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl]
  simp

theorem early (n : ℕ) (L : HF) (q m i : ℕ) (hi : i < L.length+2) :
    coeff (seq n L q) i = coeff (seq n L m) i := by
  have h : i < ([1,n] ++ L).length := by simp;omega
  simp only [coeff,seq,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem raise (ha : Admissible (seq n L q)) :
    0 < q ∧ q ≤ capacity (seq n L q) ∧ Admissible (seq n L (capacity (seq n L q))) := by
  let M := capacity (seq n L q)
  have hc : M = macaulay (L.length+1) (coeff (seq n L q) (L.length+1)) := by
    unfold M capacity
    rw [degree,Nat.add_sub_cancel]
  have hm : q ≤ M := by
    have h := ha.growth L.length
    rw [last_coeff] at h
    exact h.trans hc.ge
  have hw := ha.wellFormed
  simp [seq,wellFormed] at hw
  have hq : 0 < q := by tauto
  refine ⟨hq,hm,?_⟩
  change Admissible (seq n L M)
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩
  · simp [seq,wellFormed,hq.trans_le hm]
    tauto
  intro i hi
  rw [decide_eq_true_eq]
  have hl := List.mem_range.mp hi
  rw [degree] at hl
  rw [early n L M q (i+1) (by omega)]
  by_cases h : i = L.length
  · subst i
    rw [last_coeff, hc]
  · rw [early n L M q (i+2) (by omega)]
    exact ha.growth i


theorem shape {H : HF} (hw : wellFormed H = true) (he : 2 ≤ lastDegree H) :
    ∃ n L q, H = seq n L q := by
  match H with
  | [] | [_] => simp [lastDegree] at he
  | a :: n :: R =>
    have ha : a = 1 := by simpa using (Bool.and_eq_true_iff.mp hw).1
    subst a
    cases h : R.reverse with
    | nil =>
      have hr := congrArg List.reverse h
      simp at hr
      simp [hr,lastDegree] at he
    | cons q L =>
      have hr := congrArg List.reverse h
      simp only [List.reverse_reverse,List.reverse_cons] at hr
      exact ⟨n,L.reverse,q,by rw [hr];rfl⟩

end HilbertModality.TopLayer

namespace HilbertModality
open TopLayer

/-- The number of parameters obtained by varying the last layer. -/
def lastLayerBound (H : HF) : ℕ :=
  let q := coeff H (lastDegree H)
  capacity H * q - (embDim H * embDim H + q*q - 1)

theorem Admissible.lastLayer {H : HF} (ha : Admissible H) :
    ModalityAtLeast H (lastLayerBound H) := by
  by_cases he : 2 ≤ lastDegree H
  · obtain ⟨n,L,q,rfl⟩ := shape ha.wellFormed he
    obtain ⟨hq,hm,ha'⟩ := raise ha
    by_cases h : lastLayerBound (seq n L q) = 0
    · rw [h]
      exact ha.modality_ge_zero
    refine lower ha' ha.wellFormed hq hm ?_
    simp only [lastLayerBound,degree,last_coeff,show embDim (seq n L q) = n from rfl] at h ⊢
    omega
  · have h : lastLayerBound H = 0 := by
      have hd : lastDegree H - 1 = 0 := by omega
      simp [lastLayerBound,capacity,hd,macaulay]
    rw [h]
    exact ha.modality_ge_zero

theorem lastLayer_lower {H : HF} {r : ℕ} (ha : Admissible H) (hr : r ≤ lastLayerBound H) :
    ModalityAtLeast H r := modalityAtLeast_mono hr ha.lastLayer

end HilbertModality
