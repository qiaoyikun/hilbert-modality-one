import HilbertModality.FanImage
import HilbertModality.RowDiagonal

noncomputable section
namespace HilbertModality.Rows.Fan
open Lex TopLayer
variable {H : HF} {R : System} {r d b i j n : ℕ} {p : ℕ → Point} {f g : ℕ → Row}
variable (h : Fan H R r d b p)
variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)
variable (hf : Edit R d b f) {c : ℂ} {L : Space H →ₗ[ℂ] ℂ}
variable (hL : C.Records L (tip H p g (height H i) i))
variable (hi : i < b) (hu : u.Has A) (hc : act A (p i) = c • p i)
variable {w v : W} {e : ℂ}
variable (hw : w.card = d-1) (hv : v.card = d-1)
variable (he : ∀ j, j < b → ev (p j) w = e * ev (p j) v)

section
include h hf hw hv he

theorem annihilate (B : Model H (rays H R r p f)) :
    Short B (B.val w - e • B.val v) := by
  apply B.short
  intro a ha
  have := h.depth;have := h.low
  rw [map_sub,map_smul,B.tab _ _ (by omega) (by omega),B.tab _ _ (by omega) (by omega)]
  apply h.test B
  · intro l hl hr x hx M hM
    rw [map_sub,map_smul,hM _ (by simp;omega),hM _ (by simp;omega),
      h.base.homogeneous l hl hr _ hx _ (by simp;omega),
      h.base.homogeneous l hl hr _ hx _ (by simp;omega),smul_zero,sub_zero,map_zero]
  intro l _ j _ hj M hM
  rw [map_sub,map_smul,map_zero,evaluate hf B hj hM (by simp;omega),
    evaluate hf B hj hM (by simp;omega),Multiset.card_add,Multiset.card_add,hw,hv,ev_add,ev_add,
    he j hj,smul_eq_mul]
  split <;> ring

omit hf hw hv he in
theorem topValue {a : W} (ha : a.card = d) (hi : i < b) (f) :
    tip H p f (height H i) i a = f i a := by
  have := h.level hi
  rw [tip,Pi.add_apply,point_support _ _ _ (by omega),zero_add,if_pos rfl]

include hg hi hL hu hc
theorem source (j : ℕ)
    (hl : d ≤ r → ∀ x ∈ R d, x (j ::ₘ w) = e * x (j ::ₘ v)) :
    L (u.g (B.law (B.val {j}) (B.val w - e • B.val v))) =
      c ^ height H i * (f i (j ::ₘ w) - e * f i (j ::ₘ v)) := by
  have := h.depth
  have ha : (j ::ₘ w).card = d := by simp;omega
  have hb : (j ::ₘ v).card = d := by simp;omega
  obtain ⟨M,hM⟩ := h.reader B hi
  rw [map_sub (B.law _),map_smul (B.law _),B.tab _ _ (by simp) (by omega),
    B.tab _ _ (by simp) (by omega),Multiset.singleton_add,Multiset.singleton_add]
  rw [h.terminal hg hf hL hi hu hc _ _ hM,map_sub,map_smul,hM _ (by omega),hM _ (by omega),
    h.topValue ha hi,h.topValue hb hi,smul_eq_mul]
  · intro k hk hr x hx N hN
    rw [map_sub,map_smul,hN _ (by omega),hN _ (by omega),smul_eq_mul]
    by_cases hd : k = d
    · subst k;rw [hl hr _ hx,sub_self]
    rw [h.base.homogeneous k hk hr _ hx _ (by omega),
      h.base.homogeneous k hk hr _ hx _ (by omega),mul_zero,sub_zero]
  intro k _ l _ hb' hn N hN
  rw [map_sub,map_smul,hN _ (by omega),hN _ (by omega),tip,if_neg hn,add_zero,smul_eq_mul,
    point,atDeg,atDeg,ha,hb,ev_cons,ev_cons,he _ hb']
  split <;> ring

end

include h hi hL

theorem part (A : Subst n) (j) (hw : w.card = d-1) :
    L (C.law (C.lin (A j)) (pull A w C.val)) = pull A (j ::ₘ w) (g i) := by
  have := h.depth
  rw [← C.pull_mul _ _ _ (by omega),Model.record_pull hL _ (by simp)]
  exact pull_congr _ _ fun _ ha _ ↦ h.topValue (by simp at ha;omega) hi _

omit hL in
theorem compare (hu : u.Has A) (hc : act A (p i) = c • p i)
    (hg : Edit R d b g) (hf : Edit R d b f) (hw : w.card = d-1) (hv : v.card = d-1)
    (he : ∀ j, j < b → ev (p j) w = e * ev (p j) v) :
    ∃ z : ℂ, ∀ j : ℕ, (d ≤ r → ∀ x ∈ R d, x (j ::ₘ w) = e * x (j ::ₘ v)) →
      c ^ height H i * (f i (j ::ₘ w) - e * f i (j ::ₘ v)) =
        pull A (j ::ₘ w) (g i) - e * pull A (j ::ₘ v) (g i) + p i j * z := by
  have := h.depth
  obtain ⟨L,hL⟩ := h.reader C hi
  let y := B.val w - e • B.val v
  let x := pull A w C.val - e • pull A v C.val
  have hy : u.g y - x ∈ powerFromOne C.law (d-1) := by
    have ha := u.leading hu (a := w) (by omega)
    have hb := u.leading hu (a := v) (by omega)
    rw [hw] at ha
    rw [hv] at hb
    unfold y x
    rw [map_sub,map_smul,sub_sub_sub_comm,← smul_sub]
    exact Submodule.sub_mem _ ha (Submodule.smul_mem _ _ hb)
  obtain ⟨z,hz⟩ := rank hg hL hi h.depth A hy
  refine ⟨c*z,fun j hj ↦ ?_⟩
  have hs := h.annihilate hf hw hv he B
  rw [← h.source hg hf hL hi hu hc hw hv he j hj,Arrow.lift hu hs]
  specialize hz j
  unfold x y at hz
  rw [map_sub,map_sub,map_sub (C.law _),map_smul (C.law _),map_sub L,map_smul L,
    h.part hL hi A j hw,h.part hL hi A j hv,hc,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hz
  linear_combination hz
end HilbertModality.Rows.Fan
