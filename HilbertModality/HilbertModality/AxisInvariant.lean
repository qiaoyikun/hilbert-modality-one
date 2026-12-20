import HilbertModality.AxisPatch
import HilbertModality.RowGraph
import HilbertModality.RowChoice

noncomputable section
namespace HilbertModality.Rows.AxisPatch
open TopLayer
variable {H : HF} {R : System} {d k : ℕ} {f g : Row}
variable {B : Model H (system H d R f)} {C : Model H (system H d R g)}
variable (h : Seed H d R)
include h
variable {u : Arrow B C} {A : Subst (embDim H)}
variable (hf : Allowed d R f) (hg : Allowed d R g) (hu : u.Has A)

theorem top_le (j : Top H) : j.val < coeff H d :=
  j.isLt.trans_le (tail h.adm (by have := h.depth;omega) h.cap h.len.le)

def idx (h : Seed H d R) (j : Top H) : Fin (embDim H) :=
  ⟨j.val,(top_le h j).trans_le h.width⟩

include hf hg hu in
theorem reader : ∃ j : Top H, ∃ L, C.Records L (atTop H g j) ∧
    L (u.g (B.val (pure 0 (lastDegree H)))) ≠ 0 ∧
    ∀ i, i ≠ 0 → act A (axis j.val) i = 0 := by
  have he := h.len
  let a := pure 0 (lastDegree H)
  have ha : 0 < a.card := by simp [a];omega
  have hn : u.g (B.val a) ≠ 0 := by
    rw [map_ne_zero_iff _ u.g.injective]
    let i : Top H := ⟨0,top_index h⟩
    have hm : atTop H f i ∈ system H d R f (lastDegree H) := by
      rw [top_rows];exact ⟨i,rfl⟩
    obtain ⟨L,hl⟩ := B.pick (by omega) hm
    intro hz
    have hh := hl a ha
    rw [hz,map_zero,top_pure h hf i,if_pos rfl] at hh
    exact zero_ne_one hh
  obtain ⟨p,hp,L,hl,hn⟩ := Model.detect (valid h hg) hn
    (u.mem (B.positive (by simp [a];omega)))
  rw [top_rows] at hp
  obtain ⟨j,rfl⟩ := hp
  refine ⟨j,L,hl,hn,?_⟩
  have ht : A 0 (idx h j) ≠ 0 := by
    rw [Arrow.high hu (pure_card _ _) ha,Model.record_pull hl _ ha] at hn
    have hh : pull A a (atTop H g j) = ev (act A (axis (idx h j).val)) a := by
      rw [← pull_point A _ (pure_card 0 (lastDegree H))]
      exact pull_congr _ _ fun b hb _ ↦ top_hi hg _ (by simp [a] at hb;omega)
    rw [hh,ev_pure,act_axis] at hn
    exact fun hz ↦ hn (by rw [hz,zero_pow (by omega)])
  intro i hi
  change act A (axis (idx h j).val) i = 0
  rw [act_axis]
  exact not_ne_iff.mp (fun hn ↦ hi (Arrow.marked hu (valid h hf) h.depth (mid h f)
    (mid h g) (l := idx h j) (top_le h j) hn ht).1)

theorem vanish {a : W} (ha : a.card = d) (hx : a ∉ pureSet (coeff H d) d)
    {k} (hk : 0 < k) (he : k < lastDegree H) {p} (hp : p ∈ system H d R f k) : p a = 0 := by
  by_cases hd : k = d
  · subst k;rw [mid h] at hp
    obtain ⟨i,rfl⟩ := hp
    change point (axis i.val) d a = 0
    rw [point_axis]
    exact if_neg fun he : a = pure i.val d ↦ hx (he.symm ▸ pure_mem i.isLt)
  exact original h hk he hp a (by omega)

include hf in
theorem relation (B : Model H (system H d R f)) {a : W} (ha : a.card = d)
    (hx : a ∉ pureSet (coeff H d) d) :
    B.val a = f a • B.val (pure 0 (lastDegree H)) := by
  have he := h.len
  have ht := h.depth
  apply B.test
  intro k hk p hp L hl
  rw [map_smul,smul_eq_mul,hl _ (by omega),hl _ (by rw [pure_card];omega)]
  rcases lt_trichotomy k (lastDegree H) with hl|rfl|hl
  · rw [vanish h ha hx hk hl hp,original h hk hl hp _ (by rw [pure_card];omega),mul_zero]
  · rw [top_rows] at hp
    obtain ⟨i,rfl⟩ := hp
    rw [top_lo h hf i ha,top_pure h hf];split <;> simp
  rw [(valid h hf).cut _ hk hl] at hp
  contradiction

include hf hg hu in
theorem leading_rel {a : W} (ha : a.card = d) (hx : a ∉ pureSet (coeff H d) d) :
    pull A a C.val = pull A a g • C.val (pure 0 (lastDegree H)) := by
  have he := h.len
  have ht := h.depth
  apply C.test
  intro k hk p hp L hl
  rw [map_smul,smul_eq_mul,hl _ (by rw [pure_card];omega)]
  rcases lt_trichotomy k (lastDegree H) with hk'|rfl|hk'
  · have hs := original h hk hk' hp
    rw [hs _ (by rw [pure_card];omega),mul_zero]
    by_cases hm : k = d
    · subst k
      have hz (b : W) (hb : d < b.card) : L (C.val b) = 0 :=
        (hl b (by omega)).trans (hs _ hb.ne')
      have hh := u.leading hu (show 0 < a.card by omega)
      rw [ha] at hh
      rw [← C.component hz hh,relation h hf B ha hx,map_smul,map_smul,
        C.kills hz (u.mem (B.positive (by rw [pure_card];omega))),smul_zero]
    rw [Model.record_pull hl A (by omega)]
    apply pull_vanish
    exact fun b hb _ ↦ hs b (by omega)
  · rw [top_rows] at hp
    obtain ⟨i,rfl⟩ := hp
    rw [top_pure h hg,Model.record_pull hl A (by omega)]
    split
    · rename_i hi
      rw [mul_one]
      apply pull_congr
      intro b hb _
      rw [top_lo h hg i (by omega),if_pos hi]
    rename_i hi
    rw [mul_zero]
    apply pull_vanish
    intro b hb _
    rw [top_lo h hg i (by omega),if_neg hi]
  rw [(valid h hg).cut _ hk hk'] at hp
  contradiction

def Good (q d : ℕ) (a : W) : Prop :=
  a.card = d ∧ a ∉ pureSet q d ∧
    ∃ (i : ℕ) (b : W), a = i ::ₘ b ∧ i ≠ 0 ∧ ∃ j ∈ b, j ≠ 0

include hf hg hu in
theorem invariant : ∃ c : ℂ, ∀ a, Good (coeff H d) d a →
    f a = c^d * pull A a g := by
  have he := h.len
  have ht := h.depth
  obtain ⟨l,L,hL,hn,hz⟩ := reader h hf hg hu
  let t := L (u.g (B.val (pure 0 (lastDegree H))))
  let s := L (C.val (pure 0 (lastDegree H)))
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (s/t) (show 0 < d by omega)
  obtain ⟨J,hJ,hF⟩ := u.functional (change h hf B) L (by
    intro z hz
    rw [C.mem.2.2.2.1,Submodule.mem_bot] at hz
    rw [hz,map_zero])
  refine ⟨c,?_⟩
  rintro _ ⟨ha,hx,i,b,rfl,hi,j,hj,hj'⟩
  rw [Multiset.card_cons] at ha
  have hb : 0 < b.card := by omega
  have hv (w : W) (hw : d < w.card) : atTop H g l w = point (axis l.val) (lastDegree H) w :=
    top_hi hg _ hw.ne'
  have hy : Invisible C L (pull A b C.val) (0+1) := by
    apply invisible_point hL hv A hb (by omega)
    exact not_ne_iff.mp fun h' ↦ ev_ne h' hj (hz j hj')
  have hu' := u.leading hu hb
  have hxx : Invisible C L (C.lin (A i)) b.card := by
    rw [← pull_one]
    apply invisible_point hL hv A (by simp) (by simp;omega)
    exact not_ne_iff.mp fun h' ↦ ev_ne h' (Multiset.mem_singleton_self _) (hz i hi)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [hk] at hu' hxx
  have hh := hF {i} b 0 k _ _ (by simp) hk (by omega) (hu i) hu' hy hxx
  rw [← C.pull_mul _ _ _ hb,leading_rel h hf hg hu (by rw [Multiset.card_cons];omega) hx,
    map_smul,hJ _ (C.positive (by rw [pure_card];omega)),Multiset.singleton_add,correction,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  have hr : (lastDegree H:ℂ)-d ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast he.ne')
  rw [hc]
  apply mul_right_cancel₀ (show t ≠ 0 from hn)
  rw [mul_right_comm,div_mul_cancel₀ _ (show t ≠ 0 from hn)]
  apply mul_left_cancel₀ hr
  unfold s t
  linear_combination -hh
end HilbertModality.Rows.AxisPatch
