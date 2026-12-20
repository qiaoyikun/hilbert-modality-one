import HilbertModality.TwinRows

/-! The two-dimensional layers through degree t, with cutoff at most 2t-2.
At the endpoint the fourth power of y contributes to the pure row. -/
noncomputable section
namespace HilbertModality.Rows.Twins.Near
open Jets TopLayer Lex
variable {H : HF} {t s k j : ℕ}

structure Case (H : HF) (t : ℕ) : Prop extends Shape H t where
  depth : 4 ≤ t
  cut : lastDegree H ≤ 2*t-2

def P (t s k : ℕ) : Row :=
  delta (xy k 0) + ((if t ≤ k then delta (xy (k-t+1) 2) else 0) +
    if k = 2*t-2 then (s:ℂ) • delta (xy 0 4) else 0)

def M (t s j : ℕ) : Row :=
  delta (xy j 1) + if j+1 = t then (s:ℂ) • delta (xy 0 3) else 0

def rows (H : HF) (t s : ℕ) := system H (data (P t s) (M t s))

section
variable (h : Case H t)
include h

theorem before (s) (hk : k < t) : P t s k = delta (xy k 0) := by
  have := h.depth
  simp [P,hk.not_ge,show k ≠ 2*t-2 by omega]

omit h in
theorem beforeM (s) (hj : j+1 < t) : M t s j = delta (xy j 1) := by
  simp [M,hj.ne]

theorem extraP (s k) : Extra k (P t s k - delta (xy k 0)) := by
  have := h.depth
  rw [P,add_sub_cancel_left]
  apply Extra.add
  · split
    · exact Extra.delta (by omega) (by omega)
    exact Extra.zero _
  split
  · exact Extra.smul _ (Extra.delta (by omega) (by omega))
  exact Extra.zero _

theorem extraM (s j) : Extra (j+1) (M t s j - delta (xy j 1)) := by
  have := h.depth
  rw [M,add_sub_cancel_left]
  split
  · exact Extra.smul _ (Extra.delta (by omega) (by omega))
  exact Extra.zero _

theorem pure (s) (hk : 0 < k) (he : k ≤ lastDegree H) :
    P t s k ∈ reads (rows H t s) := pure_mem h.toShape _ _ hk he

theorem mix (s) (hj : j < t) : M t s j ∈ reads (rows H t s) :=
  mix_mem h.toShape _ _ hj

theorem z (s) : Z ∈ reads (rows H t s) := z_mem h.toShape _ _

end

section
variable (h : Case H t)
include h

theorem p_step (s) (hk : 0 < k) (he : k ≤ lastDegree H) :
    Closed (rows H t s) (P t s k) := by
  have := h.depth;have := h.cut
  by_cases h1 : k = 1
  · subst k;rw [before h _ (by omega)];exact cl1 _ _ (by simp)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · have hp := pure h s (by omega : 0 < j) (by omega)
    by_cases hl : t ≤ j
    · have hh : shift 0 (P t s (j+1)) = P t s j := by
        rw [P,if_pos (by omega),map_add,map_add,dx (by omega),dx (by omega),
          show j+1-t = j-t+1 by omega,P,if_pos hl,if_neg (by omega : j ≠ 2*t-2)]
        split <;> simp [dx0]
      rwa [hh]
    by_cases ht : j+1 = t
    · rw [before h _ (by omega)] at hp
      rw [P,if_pos ht.ge,if_neg (by omega),add_zero,map_add,dx (by omega),dx (by omega),
        show j+1-t = 0 by omega]
      exact Submodule.add_mem _ hp (z h s)
    rw [before h _ (by omega),dx (by omega),← before h _ (by omega)]
    exact hp
  by_cases ht : t ≤ j+1
  · have hh : shift 1 (P t s (j+1)) = M t s (j+1-t+1) := by
      rw [P,if_pos ht,map_add,map_add,dy0,zero_add,dy (by omega : 0 < j+1-t+1+1),M]
      split_ifs <;> first | omega | simp [dy (by decide : 0 < 0+3)]
    rw [hh]
    exact mix h s (by omega)
  rw [before h _ (by omega),dy0]
  exact Submodule.zero_mem _

theorem m_step (s) (hj : j < t) : Closed (rows H t s) (M t s j) := by
  have := h.depth;have := h.high
  by_cases h0 : j = 0
  · subst j
    rw [M,if_neg (by omega),add_zero];exact cl1 _ _ (by simp)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  constructor
  · have hm := mix h s (by omega : k < t)
    rw [M,if_neg (by omega),add_zero] at hm
    rw [M,map_add,dx (by omega)]
    split <;> simpa [dx0] using hm
  have hp := pure h s (by omega : 0 < k+1) (by omega)
  rw [before h _ hj] at hp
  rw [M,map_add,dy (by omega : 0 < k+1+0)]
  split
  · rw [map_smul,dy (by decide : 0 < 0+2)]
    exact Submodule.add_mem _ hp (Submodule.smul_mem _ _ (z h s))
  simpa using hp

theorem chart (s) : Chart H t (P t s) (M t s) := by
  have := h.depth
  exact ⟨fun _ _ _ ↦ extraP h s _,fun _ _ ↦ extraM h s _,fun _ ↦ p_step h s,fun _ ↦ m_step h s,
    zstep h.toShape _ (by rw [M,if_neg (by omega),add_zero])⟩

end

variable (h : Case H t)
include h

theorem square (B : Model H (rows H t s)) : B.val (xy 1 2) = B.val (xy t 0) := by
  have := h.depth
  apply test h.toShape B
  · intro k _ _ L hL
    rw [hL _ (by simp),hL _ (by simp;omega),P]
    split_ifs <;> simp [delta] <;> first | omega | (split_ifs <;> first | rfl | omega)
  · intro j _ L hL
    rw [hL _ (by simp),hL _ (by simp;omega),M]
    split <;> simp [delta]
  intro L hL
  rw [hL _ (by simp),hL _ (by simp;omega)]
  simp [Z,delta]

theorem cube (B : Model H (rows H t s)) :
    B.val (xy 0 3) = (s:ℂ) • B.val (xy (t-1) 1) := by
  have := h.depth
  apply test h.toShape B
  · intro k _ _ L hL
    rw [map_smul,hL _ (by simp),hL _ (by simp),P]
    split_ifs <;> simp [delta]
  · intro j _ L hL
    rw [map_smul,hL _ (by simp),hL _ (by simp),M]
    split
    · simp [delta,show t-1 = j by omega]
    simp [delta,show t-1 ≠ j by omega]
  intro L hL
  rw [map_smul,hL _ (by simp),hL _ (by simp)]
  simp [Z,delta]

theorem endP (s) : P t s t = delta (xy t 0) + delta (xy 1 2) := by
  have := h.depth
  simp [P,show t ≠ 2*t-2 by omega]

theorem endM (s) : M t s (t-1) = delta (xy (t-1) 1) + (s:ℂ) • delta (xy 0 3) := by
  have := h.depth
  simp [M,Nat.sub_add_cancel (by omega : 1 ≤ t)]

theorem caps (s) :
    Cap 2 (t-1) 3 (2*t) (P t s t) ∧
    Cap 2 (t-1) 3 (t-1+(t-1)+(t-1)) (M t s (t-1)) := by
  have := h.depth
  rw [endP h,endM h]
  exact ⟨(Cap.single (by omega)).add (Cap.single (by omega)),
    (Cap.single (by omega)).add ((Cap.single (by omega)).smul _)⟩
end HilbertModality.Rows.Twins.Near
