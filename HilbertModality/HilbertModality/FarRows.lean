import HilbertModality.TwinRows

/-! A long one-dimensional tail. The case t = 3 has cutoff six and a
different coefficient in the mixed chain. -/
noncomputable section
namespace HilbertModality.Rows.Twins.Far
open Jets TopLayer Lex
variable {H : HF} {e t s k j : ℕ}

structure Case (H : HF) (t : ℕ) : Prop extends Shape H t where
  cut : 2*t-1 ≤ lastDegree H
  special : t = 3 → lastDegree H = 6

def c (t : ℕ) : ℂ := if 4 ≤ t then 1 else 0
def P (e s k : ℕ) : Row :=
  delta (xy k 0) + if k = e then delta (xy 2 2) + (s:ℂ) • delta (xy 0 3)
    else if k+1 = e then delta (xy 1 2) else 0

def M (t j : ℕ) : Row :=
  delta (xy j 1) + if j+1 = t then c t • delta (xy 1 2) else 0

def rows (H : HF) (t s : ℕ) := system H (data (P (lastDegree H) s) (M t))

theorem before (s) (hk : k+1 < e) : P e s k = delta (xy k 0) := by
  simp [P,hk.ne,show k ≠ e by omega]

theorem endP (s) (he : 1 ≤ e) : P e s (e-1) = delta (xy (e-1) 0) + delta (xy 1 2) := by
  simp [P,Nat.sub_add_cancel he,show e-1 ≠ e by omega]

theorem top (e s) : P e s e = delta (xy e 0) + (delta (xy 2 2) + (s:ℂ) • delta (xy 0 3)) := by
  simp [P]

theorem beforeM (hj : j+1 < t ∨ t = 3) : M t j = delta (xy j 1) := by
  rcases hj with hj|rfl
  · simp [M,hj.ne]
  simp [M,c]

theorem endM (ht : 1 ≤ t) : M t (t-1) = delta (xy (t-1) 1) + c t • delta (xy 1 2) := by
  simp [M,Nat.sub_add_cancel ht]

section
variable (h : Case H t)
include h

theorem lengths : 6 ≤ lastDegree H ∧ t+2 < lastDegree H := by
  have := h.low;have := h.cut;have := h.special;omega

theorem extraP (s k) : Extra k (P (lastDegree H) s k - delta (xy k 0)) := by
  have := lengths h
  rw [P,add_sub_cancel_left]
  split
  · exact (Extra.delta (by omega) (by omega)).add
      (Extra.smul _ (Extra.delta (by omega) (by omega)))
  split
  · exact Extra.delta (by omega) (by omega)
  exact Extra.zero _

omit h in
theorem extraM (j) : Extra (j+1) (M t j - delta (xy j 1)) := by
  rw [M,add_sub_cancel_left]
  split
  · unfold c
    split
    · exact Extra.smul _ (Extra.delta (by omega) (by omega))
    simp [Extra.zero]
  exact Extra.zero _

theorem pure (s) (hk : 0 < k) (he : k ≤ lastDegree H) :
    P (lastDegree H) s k ∈ reads (rows H t s) := pure_mem h.toShape _ _ hk he

theorem mix (s) (hj : j < t) : M t j ∈ reads (rows H t s) :=
  mix_mem h.toShape _ _ hj

theorem z (s) : Z ∈ reads (rows H t s) := z_mem h.toShape _ _

end

section
variable (h : Case H t)
include h

theorem firstMix (s) (hj : j ≤ 2) : delta (xy j 1) ∈ reads (rows H t s) := by
  have := h.low
  rw [← beforeM (show j+1 < t ∨ t = 3 by omega)]
  exact mix h s (by omega)

theorem p_step (s) (hk : 0 < k) (he : k ≤ lastDegree H) :
    Closed (rows H t s) (P (lastDegree H) s k) := by
  have := lengths h
  by_cases h1 : k = 1
  · subst k;rw [before _ (by omega)];exact cl1 _ _ (by simp)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := pure h s (by omega : 0 < j) (by omega)
  by_cases ht : j+1 = lastDegree H
  · rw [P,if_pos ht]
    constructor
    · rw [map_add,map_add,dx (by omega),dx (by decide : 0 < 1+2),map_smul,dx0,smul_zero,add_zero]
      rw [P,if_neg (by omega),if_pos ht] at hp
      exact hp
    rw [map_add,map_add,dy0,zero_add,dy (by decide : 0 < 2+1),map_smul,
      dy (by decide : 0 < 0+2)]
    exact Submodule.add_mem _ (firstMix h s le_rfl) (Submodule.smul_mem _ _ (z h s))
  rw [before _ (by omega)] at hp
  by_cases hx : j+1+1 = lastDegree H
  · rw [P,if_neg ht,if_pos hx]
    constructor
    · rw [map_add,dx (by omega),dx (by decide : 0 < 0+2)]
      exact Submodule.add_mem _ hp (z h s)
    rw [map_add,dy0,zero_add,dy (by decide : 0 < 1+1)]
    exact firstMix h s (by decide)
  rw [before _ (by omega),Closed,dx (by omega),dy0]
  exact ⟨hp,Submodule.zero_mem _⟩

theorem m_step (s) (hj : j < t) : Closed (rows H t s) (M t j) := by
  have := h.low;have := lengths h
  by_cases h0 : j = 0
  · subst j;rw [beforeM (by omega)];exact cl1 _ _ (by simp)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hm := mix h s (by omega : k < t)
  rw [beforeM (by omega)] at hm
  have hp := pure h s (by omega : 0 < k+1) (by omega)
  rw [before _ (by omega)] at hp
  constructor
  · rw [M,map_add,dx (by omega)]
    split
    · rw [map_smul,dx (by decide : 0 < 0+2)]
      exact Submodule.add_mem _ hm (Submodule.smul_mem _ _ (z h s))
    simpa using hm
  rw [M,map_add,dy (by omega : 0 < k+1+0)]
  split
  · rw [map_smul,dy (by decide : 0 < 1+1)]
    exact Submodule.add_mem _ hp (Submodule.smul_mem _ _ (firstMix h s (by decide)))
  simpa using hp

theorem chart (s) : Chart H t (P (lastDegree H) s) (M t) := by
  have := h.low
  exact ⟨fun _ _ _ ↦ extraP h s _,fun _ _ ↦ extraM _,fun _ ↦ p_step h s,fun _ ↦ m_step h s,
    zstep h.toShape _ (beforeM (by omega))⟩

end

variable (h : Case H t)
include h

theorem vanish (B : Model H (rows H t s)) : B.val (xy t 1) = 0 := by
  have := h.low
  apply test h.toShape B
  · intro k _ _ L hL
    rw [hL _ (by simp),P,map_zero]
    split_ifs <;> simp [delta]
  · intro j hj L hL
    rw [hL _ (by simp),M,map_zero]
    split <;> simp [delta,hj.ne.symm]
  intro L hL
  rw [hL _ (by simp),map_zero]
  simp [Z,delta]

theorem cube (B : Model H (rows H t s)) :
    B.val (xy 0 3) = (s:ℂ) • B.val (xy (lastDegree H) 0) := by
  have := lengths h
  apply test h.toShape B
  · intro k _ _ L hL
    rw [map_smul,hL _ (by simp),hL _ (by simp;omega),P]
    split_ifs <;> simp [delta, *] <;> omega
  · intro j hj L hL
    rw [map_smul,hL _ (by simp),hL _ (by simp;omega),M]
    split <;> simp [delta]
  intro L hL
  rw [map_smul,hL _ (by simp),hL _ (by simp;omega)]
  simp [Z,delta]

theorem square (B : Model H (rows H t s)) :
    B.val (xy 1 2) = c t • B.val (xy (t-1) 1) + B.val (xy (lastDegree H-1) 0) := by
  have := h.low;have := lengths h
  apply test h.toShape B
  · intro k _ _ L hL
    rw [map_add,map_smul,hL _ (by simp),hL _ (by simp),hL _ (by simp;omega),P]
    split_ifs <;> simp [delta] <;> omega
  · intro j _ L hL
    rw [map_add,map_smul,hL _ (by simp),hL _ (by simp),hL _ (by simp;omega),M]
    split
    · simp [delta,show t-1 = j by omega]
    simp [delta,show t-1 ≠ j by omega]
  intro L hL
  rw [map_add,map_smul,hL _ (by simp),hL _ (by simp),hL _ (by simp;omega)]
  simp [Z,delta]
end HilbertModality.Rows.Twins.Far
