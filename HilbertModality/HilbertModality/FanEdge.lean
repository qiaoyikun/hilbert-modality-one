import HilbertModality.FanRows

noncomputable section
namespace HilbertModality.Rows
open Lex TopLayer
variable {H : HF} {R : System} {r d b k i j n : ℕ} {p : ℕ → Point} {f g : ℕ → Row}

theorem eval_scale (q : Point) (c : ℂ) (a : W) : ev (c • q) a = c^a.card * ev q a := by
  induction a using Multiset.induction_on with
  | empty => simp [ev]
  | cons x a ih =>
    rw [ev_cons,ev_cons,ih,Multiset.card_cons,pow_succ,Pi.smul_apply,smul_eq_mul]
    ring

def Model.byWord {H : HF} {R : System} (B : Model H R) (a : W) : Space H →ₗ[ℂ] Space H :=
  if a = 0 then LinearMap.id else B.law (B.val a)

@[simp] theorem Model.byZero (B : Model H R) (x) : B.byWord 0 x = x := by simp [byWord]

theorem Model.byWord_val (B : Model H R) (a : W) {y : W} (hy : 0 < y.card) :
    B.byWord a (B.val y) = B.val (a+y) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [byWord,if_neg ha,B.tab _ _ (Multiset.card_pos.mpr ha) hy]

theorem ev_select (p : ℕ → Point) (_hi : i < b)
    (hh : Full k (fun j : Fin b ↦ point (p j.val) k)) :
    ∃ (t : Finset W) (_ : ∀ a ∈ t, a.card = k) (c : t → ℂ),
      ∀ j, j < b → ∑ a : t, c a * ev (p j) a.val = if j = i then 1 else 0 := by
  let v : Fin b → ℂ := fun j ↦ if j.val = i then 1 else 0
  have hv : v ∈ Submodule.span ℂ ((fun a (j : Fin b) ↦ point (p j.val) k a) ''
      {a : W | a.card = k}) := hh.symm ▸ Submodule.mem_top
  obtain ⟨t,ht,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hv
  have he (a : t) : a.val.card = k := ht a.property
  refine ⟨t,fun _ ha ↦ ht ha,c,?_⟩
  intro j hj
  have h' := congrFun hc ⟨j,hj⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun a _ ↦ by rw [point_at _ (he a)]

namespace Fan
variable (h : Fan H R r d b p)
variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)
variable (hf : Edit R d b f)

section
include h

omit h in
theorem evaluate (hf : Edit R d b f) (B : Model H (rays H R r p f))
    (hj : j < b) {L} (hL : B.Records L (tip H p f k j)) {a : W} (ha : d < a.card) :
    L (B.val a) = if k = a.card then ev (p j) a else 0 := by
  rw [hL _ (by omega),outside hf hj ha.ne',point,atDeg]
  split_ifs <;> first | rfl | omega

theorem test (B : Model H (rays H R r p f)) {x y}
    (hl : ∀ k, 0 < k → k ≤ r → ∀ v ∈ R k, ∀ L, B.Records L v → L x = L y)
    (ht : ∀ k, r < k → ∀ j, j < coeff H k → j < b →
      ∀ L, B.Records L (tip H p f k j) → L x = L y) : x = y := by
  apply B.test
  intro k hk v hv L hL
  rw [rays] at hv
  split at hv
  · exact hl _ hk (by assumption) v hv _ hL
  obtain ⟨i,rfl⟩ := hv
  exact ht _ (by omega) _ i.isLt (i.isLt.trans_le (h.bound (by omega))) _ hL

end

include h hf

theorem select (B : Model H (rays H R r p f)) (hi : i < b) (hk : d ≤ k) :
    ∃ y : Space H, y ∈ powerFromOne B.law (k-1) ∧
      ∀ a : W, d < k + a.card →
        (∀ l, 0 < l → l ≤ r → ∀ v ∈ R l, ∀ L, B.Records L v → L (B.byWord a y) = 0) ∧
        (∀ l j, j < b → ∀ L, B.Records L (tip H p f l j) →
          L (B.byWord a y) = if j = i ∧ l = k + a.card then ev (p j) a else 0) := by
  have := h.depth;have := h.low
  obtain ⟨t,ht,c,hc⟩ := ev_select p hi (h.full (h.low.trans hk) le_rfl)
  have he (w : t) : w.val.card = k := ht _ w.property
  refine ⟨∑ w : t, c w • B.val w.val,Submodule.sum_mem _ ?_,?_⟩
  · intro w _
    exact Submodule.smul_mem _ _ (B.positive (by rw [he];omega))
  intro a ha
  rw [map_sum]
  constructor
  · intro l _ hl v hv L hL
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro w _
    rw [map_smul,map_smul,B.byWord_val _ (by rw [he];omega),hL _ (by simp [he];omega),
      h.base.homogeneous _ (by omega) hl _ hv _ (by simp [he];omega),smul_zero]
  intro l j hj L hL
  rw [map_sum]
  have hw (w : t) : L (B.byWord a (c w • B.val w.val)) =
      if l = k + a.card then ev (p j) a * (c w * ev (p j) w.val) else 0 := by
    rw [map_smul,map_smul,B.byWord_val _ (by rw [he];omega),
      evaluate hf B hj hL (by simp [he];omega),Multiset.card_add,he,add_comm a.card,ev_add]
    split <;> simp
    ring
  simp_rw [hw]
  by_cases hx : l = k + a.card
  · simp only [hx,ite_true,← Finset.mul_sum,hc j hj,and_true]
    split <;> simp
  simp [hx]
end Fan

def Short (B : Model H R) (y : Space H) : Prop :=
  ∀ x ∈ powerFromOne B.law 1, B.law x y = 0

theorem Model.short (B : Model H R) {y : Space H}
    (hh : ∀ a : W, 1 < a.card → B.law (B.val a) y = 0) : Short B y := by
  intro x hx
  rw [B.powers,words] at hx
  induction hx using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨a,ha,rfl⟩ := hm
    exact hh a ha
  | zero => simp
  | add x z _ _ hx hz => simp [hx,hz]
  | smul c x _ hx => simp [hx]

theorem Model.antitone (B : Model H R) {j k} (h : j ≤ k) :
    powerFromOne B.law k ≤ powerFromOne B.law j := by
  rw [B.powers,B.powers]
  exact Submodule.span_mono (Set.image_mono fun _ ha ↦ le_trans (Nat.succ_le_succ h) ha)

structure Edge (B : Model H (rays H R r p f)) (d i : ℕ) (z : Space H) : Prop where
  high : z ∈ powerFromOne B.law (height H i - 1)
  low : ∀ l, 0 < l → l ≤ r → ∀ v ∈ R l, ∀ L, B.Records L v → L z = 0
  read : ∀ l j, j < b → ∀ L, B.Records L (tip H p f l j) →
    L z = if j = i ∧ l = height H i then 1 else 0
  lift : ∃ y ∈ powerFromOne B.law (d-1), Short B y ∧
    ∀ a : ℕ, B.law (B.val {a}) y = p i a • z

namespace Fan
variable (h : Fan H R r d b p)
variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)

variable (hf : Edit R d b f)
include h hf

theorem edge (B : Model H (rays H R r p f)) (hi : i < b) :
    ∃ z, Edge (b := b) B d i z := by
  have := h.level hi
  have := h.depth
  obtain ⟨z,hz,hZ⟩ := h.select hf B hi (h.level hi).le
  have h0 := hZ 0 (by simp;assumption)
  simp only [Model.byZero,Multiset.card_zero,add_zero,show ∀ q, ev q 0 = 1 from fun _ ↦ rfl] at h0
  refine ⟨z,hz,h0.1,h0.2,?_⟩
  obtain ⟨y,hy,hY⟩ := h.select (k := height H i - 1) hf B hi (by omega)
  refine ⟨y,B.antitone (by omega) hy,B.short ?_,?_⟩
  · intro a ha
    have hh := hY a (by omega)
    rw [Model.byWord,if_neg (Multiset.card_pos.mp (by omega))] at hh
    apply h.test B
    · intro l hl hr v hv L hL;rw [map_zero,hh.1 l hl hr v hv L hL]
    intro l _ j hj hb L hL
    rw [map_zero,hh.2 l j hb L hL,if_neg]
    rintro ⟨rfl,rfl⟩
    have := le_height hj
    omega
  intro a
  have hh := hY {a} (by simp;omega)
  rw [Model.byWord,if_neg (by simp)] at hh
  apply h.test B
  · intro l hl hr v hv L hL
    rw [map_smul,hh.1 l hl hr v hv L hL,h0.1 l hl hr v hv L hL,smul_zero]
  intro l _ j _ hb L hL
  rw [map_smul,hh.2 l j hb L hL,h0.2 l j hb L hL,Multiset.card_singleton,
    Nat.sub_add_cancel (by omega)]
  split
  · rename_i hji;simp [hji.1,ev]
  simp

end Fan
end HilbertModality.Rows
