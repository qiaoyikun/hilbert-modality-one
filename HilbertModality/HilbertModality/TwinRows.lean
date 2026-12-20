import HilbertModality.JetPack
import HilbertModality.StemRows
import HilbertModality.FanScale

/-! A pure chain, a mixed chain, and y². All corrections are in lower degrees. -/
noncomputable section
namespace HilbertModality.Rows.Twins
open Jets TopLayer Lex
variable {H : HF} {t k i j a b : ℕ} {P M : ℕ → Row}

structure Shape (H : HF) (t : ℕ) : Prop where
  adm : Admissible H
  dim : embDim H = 2
  second : coeff H 2 = 3
  low : 3 ≤ t
  high : t ≤ lastDegree H
  tail : ∀ k, 3 ≤ k → k ≤ lastDegree H → coeff H k = if k ≤ t then 2 else 1

def Z := delta (xy 0 2)
def data (P M : ℕ → Row) : Pack :=
  fun k j ↦ if j = 0 then P k else if j = 1 then M (k-1) else Z

def Extra (k : ℕ) (f : Row) : Prop :=
  ∀ w : W, f w ≠ 0 → fits 2 w ∧ 2 ≤ w.card ∧ w.card < k

section
variable {f g : Row}

theorem Extra.zero (k) : Extra k 0 := fun _ h ↦ (h rfl).elim

theorem Extra.delta (hl : 2 ≤ a+b) (hh : a+b < k) : Extra k (delta (xy a b)) := by
  intro w hw
  by_cases he : w = xy a b
  · subst w;exact ⟨fits_xy _ _,by simpa using hl,by simpa using hh⟩
  exact (hw (if_neg he)).elim

theorem Extra.add (hf : Extra k f) (hg : Extra k g) : Extra k (f+g) := by
  intro w hw
  by_cases he : f w = 0
  · exact hg _ (by simpa [he] using hw)
  exact hf _ he

theorem Extra.smul (c : ℂ) (hf : Extra k f) : Extra k (c • f) :=
  fun w hw ↦ hf w (fun e ↦ hw (by simp [e]))

theorem Extra.at (hf : Extra k f) {w} (hw : ¬ (fits 2 w ∧ 2 ≤ w.card ∧ w.card < k)) :
    f w = 0 := by_contra fun h ↦ hw (hf _ h)

variable (h : Shape H t)
include h
theorem size (hk : 0 < k) (he : k ≤ lastDegree H) :
    coeff H k = if k = 2 then 3 else if k ≤ t then 2 else 1 := by
  have hd : coeff H 1 = 2 := h.dim
  have := h.low
  by_cases h1 : k = 1
  · subst k;rw [hd,if_neg (by decide),if_pos (by omega)]
  by_cases h2 : k = 2
  · subst k;rw [h.second,if_pos rfl]
  rw [if_neg h2,h.tail _ (by omega) he]

theorem third : coeff H 3 = 2 := by
  have := h.low;have := h.high
  rw [h.tail 3 le_rfl (by omega),if_pos (by omega)]

theorem pure_mem (P M) (hk : 0 < k) (he : k ≤ lastDegree H) :
    P k ∈ reads (system H (data P M)) :=
  listed (P := data P M) hk (pos h.adm.wellFormed hk he)

theorem mix_mem (P M) (hi : i < t) : M i ∈ reads (system H (data P M)) := by
  have := h.high
  have ht : 1 < coeff H (i+1) := by
    rw [size h (by omega) (by omega)]
    split_ifs <;> omega
  exact listed (P := data P M) (Nat.succ_pos _) ht

theorem z_mem (P M) : Z ∈ reads (system H (data P M)) :=
  listed (P := data P M) (by decide : 0 < 2) (by rw [h.second];decide : 2 < coeff H 2)

end

def Closed (R : System) (f : Row) :=
  shift 0 f ∈ reads R ∧ shift 1 f ∈ reads R

structure Chart (H : HF) (t : ℕ) (P M : ℕ → Row) : Prop where
  p : ∀ k, 0 < k → k ≤ lastDegree H → Extra k (P k - delta (xy k 0))
  m : ∀ j, j < t → Extra (j+1) (M j - delta (xy j 1))
  pstep : ∀ k, 0 < k → k ≤ lastDegree H → Closed (system H (data P M)) (P k)
  mstep : ∀ j, j < t → Closed (system H (data P M)) (M j)
  zstep : Closed (system H (data P M)) Z

section
variable (h : Shape H t)
include h

theorem width (hk : 0 < k) (hj : j < coeff H k) :
    k ≤ lastDegree H ∧ j ≤ k ∧ (j = 0 ∨ j = 1 ∧ k ≤ t ∨ j = 2 ∧ k = 2) := by
  have he : k ≤ lastDegree H := by by_contra! hx;rw [beyond hx] at hj;omega
  have := h.low
  rw [size h hk he] at hj
  split_ifs at hj <;> omega

variable (g : Chart H t P M)
include g

theorem basis (hk : 0 < k) (hj : j < coeff H k) :
    Extra k (data P M k j - delta (xy (k-j) j)) ∧
      Closed (system H (data P M)) (data P M k j) := by
  obtain ⟨he,_,rfl|⟨rfl,hl⟩|⟨rfl,rfl⟩⟩ := width h hk hj
  · exact ⟨g.p _ hk he,g.pstep _ hk he⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨g.m i (by omega),g.mstep i (by omega)⟩
  exact ⟨by simp [data,Z,Extra.zero],g.zstep⟩

theorem coeff_at (hk : 0 < k) (hj : j < coeff H k) {w : W}
    (hw : ¬ (fits 2 w ∧ 2 ≤ w.card ∧ w.card < k)) :
    data P M k j w = delta (xy (k-j) j) w :=
  sub_eq_zero.mp ((basis h g hk hj).1.at hw)

theorem pack : PackOK H (data P M) := by
  refine ⟨h.adm,h.dim,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    by_cases he : k ≤ lastDegree H
    · rw [size h hk he];split_ifs <;> omega
    rw [beyond (by omega)];omega
  · intro k hk j hj w hw
    rw [coeff_at h g hk hj (by tauto),delta,if_neg]
    exact fun he ↦ hw (he ▸ fits_xy _ _)
  · intro k hk j hj a b he
    have := (width h hk hj).2.1
    rw [coeff_at h g hk hj (by rw [xy_card];omega),delta]
    simp only [xy_eq]
    split_ifs <;> first | rfl | omega
  · intro k hk j hj
    rw [coeff_at h g hk hj (by simp),delta,if_neg]
    intro he
    have hh := congrArg Multiset.card he
    rw [Multiset.card_zero,xy_card] at hh
    omega
  · intro k hk j hj i
    rw [coeff_at h g (by omega) hj (by simp),delta,if_neg]
    intro he
    have hh := congrArg Multiset.card he
    rw [Multiset.card_singleton,xy_card] at hh
    omega
  intro k hk j hj i hi
  have hs := (basis h g hk hj).2
  interval_cases i
  · exact hs.1
  exact hs.2

end

theorem dx (hp : 0 < i+j) : shift 0 (delta (xy (i+1) j)) = delta (xy i j) := by
  have he : xy (i+1) j = 0 ::ₘ xy i j := by rw [← Multiset.singleton_add,← x_word,xy_add,
    zero_add,add_comm 1]
  rw [he,Stem.shift_delta (by simpa using hp)]

theorem dy (hp : 0 < i+j) : shift 1 (delta (xy i (j+1))) = delta (xy i j) := by
  have he : xy i (j+1) = 1 ::ₘ xy i j := by rw [← Multiset.singleton_add,← y_word,xy_add,
    zero_add,add_comm 1]
  rw [he,Stem.shift_delta (by simpa using hp)]

theorem dx0 (j) : shift 0 (delta (xy 0 j)) = 0 := by
  funext w
  rw [shift_eval]
  split
  · rfl
  apply if_neg
  intro he
  have hh := congrArg xd he
  rw [← Multiset.singleton_add,← x_word,xd_add,xy_x,xy_x] at hh
  omega

theorem dy0 (i) : shift 1 (delta (xy i 0)) = 0 := by
  funext w
  rw [shift_eval]
  split
  · rfl
  apply if_neg
  intro he
  have hh := congrArg yd he
  rw [← Multiset.singleton_add,← y_word,yd_add,xy_y,xy_y] at hh
  omega

theorem cl1 (R : System) (w : W) (hw : w.card = 1) : Closed R (delta w) := by
  have hs : Supported 1 (delta w) := hw ▸ delta_support w
  exact ⟨by rw [hs.first];simp,by rw [hs.first];simp⟩

variable (h : Shape H t)
include h

theorem zstep (P) (hm : M 0 = delta (xy 0 1)) : Closed (system H (data P M)) Z := by
  rw [Closed,Z,dx0,dy (by decide : 0 < 0+1),← hm]
  have := h.low
  exact ⟨Submodule.zero_mem _,mix_mem h _ _ (by omega)⟩

theorem test (B : Model H (system H (data P M))) {x y : Space H}
    (hp : ∀ k, 0 < k → k ≤ lastDegree H → ∀ L, B.Records L (P k) → L x = L y)
    (hm : ∀ j, j < t → ∀ L, B.Records L (M j) → L x = L y)
    (hz : ∀ L, B.Records L Z → L x = L y) : x = y := by
  apply B.test
  rintro k hk _ ⟨j,rfl⟩ L hL
  have hh := width h hk j.isLt
  dsimp only at hL
  generalize j.val = l at hL hh
  rcases hh with ⟨he,_,rfl|⟨rfl,hl⟩|⟨rfl,_⟩⟩
  · exact hp _ hk he _ hL
  · exact hm (k-1) (by omega) _ hL
  exact hz _ hL
end HilbertModality.Rows.Twins
