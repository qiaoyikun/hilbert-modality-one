import HilbertModality.FanEdge

noncomputable section
namespace HilbertModality.Rows
open Lex TopLayer
variable {H : HF} {R : System} {r d b i j n : ℕ} {p : ℕ → Point} {f g : ℕ → Row}

theorem Arrow.short {S : System} {B : Model H R} {C : Model H S} (u : Arrow B C)
    {y : Space H} (hy : Short B y) : Short C (u.g y) := by
  intro x hx
  have hh := congrArg u.g (hy _ (u.inv.mem hx))
  change u.g (B.law (u.g.symm x) y) = u.g 0 at hh
  rwa [u.mult,u.g.apply_symm_apply,map_zero] at hh

theorem Arrow.lift {S : System} {B : Model H R} {C : Model H S} {u : Arrow B C}
    {A : Subst n} (hu : u.Has A) {y : Space H} (hy : Short B y) (a : ℕ) :
    u.g (B.law (B.val {a}) y) = C.law (C.lin (A a)) (u.g y) := by
  have h := u.short hy _ (hu a)
  rw [map_sub,LinearMap.sub_apply] at h
  rw [u.mult]
  exact sub_eq_zero.mp h

namespace Fan
variable (h : Fan H R r d b p)
variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)
variable (hf : Edit R d b f) {c : ℂ} {L : Space H →ₗ[ℂ] ℂ}
variable (hL : C.Records L (tip H p g (height H i) i))
variable (hi : i < b) (hu : u.Has A) (hc : act A (p i) = c • p i)

section
include hg hL hi

theorem rank (hd : 2 ≤ d) (A : Subst n)
    {y} (hy : y ∈ powerFromOne C.law (d-1)) :
    ∃ v : ℂ, ∀ a, L (C.law (C.lin (A a)) y) = act A (p i) a * v := by
  rw [C.powers,words] at hy
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w,fun a ↦ by rw [map_add,map_add,hv,hw,mul_add]⟩
  | smul c x _ hx =>
    obtain ⟨v,hv⟩ := hx
    refine ⟨c*v,fun a ↦ ?_⟩
    rw [map_smul,map_smul,hv,smul_eq_mul];ring
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    change d-1+1 ≤ w.card at hw
    refine ⟨if height H i = 1 + w.card then ev (p i) w else 0,fun a ↦ ?_⟩
    rw [Model.lin,map_sum,LinearMap.sum_apply,map_sum,act,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,
      C.tab _ _ (by simp) (by omega),evaluate hg C hi hL (by simp;omega),ev_add,
      Multiset.card_add,Multiset.card_singleton]
    split <;> simp [ev,mul_assoc]

end

include h hg hL hi hu hc

theorem off (hj : j < b) (hn : j ≠ i) {z} (hz : Edge (b := b) B d j z) :
    L (u.g z) = 0 := by
  obtain ⟨y,hy,hs,he⟩ := hz.lift
  obtain ⟨v,hv⟩ := rank hg hL hi h.depth A (u.mem hy)
  have hr (a : ℕ) : p j a * L (u.g z) = c * p i a * v := by
    have hh := Arrow.lift hu hs a
    rw [he,map_smul] at hh
    rw [← smul_eq_mul,← map_smul,hh,hv,hc,Pi.smul_apply,smul_eq_mul]
  obtain ⟨a,a',ha⟩ := (h.diff b le_rfl).apart ⟨j,hj⟩ ⟨i,hi⟩
    (fun e ↦ hn (congrArg Fin.val e))
  change p j a * p i a' ≠ p j a' * p i a at ha
  apply (mul_eq_zero.mp (show (p j a * p i a' - p j a' * p i a) * L (u.g z) = 0 by
    linear_combination p i a' * hr a - p i a * hr a')).resolve_left (sub_ne_zero.mpr ha)

include hf
theorem diagonal {z} (hz : Edge (b := b) B d i z) :
    L (u.g z) = c ^ height H i := by
  obtain ⟨M,hM⟩ := h.reader B hi
  have hm := hz.read _ _ hi M hM
  rw [if_pos ⟨rfl,rfl⟩] at hm
  have hh := h.level hi
  have hr := h.low
  have h0 : 0 < height H i := by omega
  have hk (a : W) (ha : height H i < a.card) : L (C.val a) = 0 :=
    (hL _ (by omega)).trans (h.support hg (by omega) hi ha)
  have hv : (L.comp u.g.toLinearMap - c ^ height H i • M) z = 0 := by
    apply B.kills _ hz.high
    intro a ha
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.smul_apply,
      smul_eq_mul]
    apply sub_eq_zero.mpr
    have ht := u.leading hu (a := a) (by omega)
    rw [C.component hk (C.antitone (by omega) ht),Model.record_pull hL _ (by omega),hM _ (by omega)]
    by_cases he : a.card = height H i
    · rw [h.lead hf hi he,point_at _ he,
        pull_congr A _ (g := point (p i) (height H i))
          (fun _ h' _ ↦ h.lead hg hi (h'.trans he)),pull_point _ _ he,hc,eval_scale,he]
    rw [h.support hf (by omega) hi (by omega),mul_zero]
    have ht : pull A a (tip H p g (height H i) i) = pull A a (0 : Row) :=
      pull_congr _ _ fun _ hs _ ↦ h.support hg (by omega) hi (by omega)
    rw [ht]
    simpa using pull_coeff A a 0 (0 : Row)
  simpa [hm,sub_eq_zero] using hv

theorem image {z} (hj : j < b) (hz : Edge (b := b) B d j z) :
    L (u.g z) = if j = i then c ^ height H i else 0 := by
  by_cases he : j = i
  · subst j;rw [if_pos rfl,h.diagonal hg hf hL hi hu hc hz]
  rw [if_neg he,h.off hg hL hi hu hc hj he hz]
end Fan

theorem Model.records_unique (B : Model H R) {L M} {v : Row}
    (hL : B.Records L v) (hM : B.Records M v) : L = M := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply B.kills (L := L-M) (t := 0) _ (show x ∈ ⊤ from Submodule.mem_top)
  intro a ha
  rw [LinearMap.sub_apply,hL _ ha,hM _ ha,sub_self]

namespace Fan
variable (h : Fan H R r d b p)
variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)
variable (hf : Edit R d b f) {c : ℂ} {L : Space H →ₗ[ℂ] ℂ}
variable (hL : C.Records L (tip H p g (height H i) i))
variable (hi : i < b) (hu : u.Has A) (hc : act A (p i) = c • p i)

include h hf hg hi hL hu hc

theorem terminal {x : Space H}
    (hl : ∀ k, 0 < k → k ≤ r → ∀ v ∈ R k, ∀ M, B.Records M v → M x = 0)
    (ht : ∀ k, r < k → ∀ j, j < coeff H k → j < b → k ≠ height H j →
      ∀ M, B.Records M (tip H p f k j) → M x = 0) {M}
    (hM : B.Records M (tip H p f (height H i) i)) :
    L (u.g x) = c ^ height H i * M x := by
  choose z hz using fun j : Fin b ↦ h.edge hf B j.isLt
  choose N hN using fun j : Fin b ↦ h.reader B j.isLt
  have he : x = ∑ j : Fin b, N j x • z j := by
    apply h.test B
    · intro k hk hr v hv U hU
      rw [hl _ hk hr _ hv _ hU,map_sum]
      exact (Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul,(hz j).low _ hk hr _ hv _ hU,smul_zero]).symm
    intro k hk j hj hb U hU
    rw [map_sum,Finset.sum_eq_single_of_mem (⟨j,hb⟩ : Fin b) (Finset.mem_univ _)]
    · rw [map_smul,(hz _).read _ _ hb _ hU]
      by_cases ht' : k = height H j
      · subst k
        rw [if_pos ⟨rfl,rfl⟩,smul_eq_mul,mul_one]
        exact congrArg (fun l : Space H →ₗ[ℂ] ℂ ↦ l x) (B.records_unique hU (hN ⟨j,hb⟩))
      rw [if_neg (fun e ↦ ht' e.2),smul_zero,ht _ hk _ hj hb ht' _ hU]
    intro l _ hn
    rw [map_smul,(hz l).read _ _ hb _ hU,if_neg (fun e ↦ hn (Fin.ext e.1.symm)),smul_zero]
  conv_lhs => rw [he,map_sum,map_sum]
  rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : Fin b) (Finset.mem_univ _)]
  · rw [map_smul,map_smul,h.image hg hf hL hi hu hc hi (hz ⟨i,hi⟩),if_pos rfl,smul_eq_mul,
      mul_comm,B.records_unique (hN ⟨i,hi⟩) hM]
  intro j _ hn
  rw [map_smul,map_smul,h.image hg hf hL hi hu hc j.isLt (hz j),
    if_neg (fun e ↦ hn (Fin.ext e)),smul_zero]

end Fan
end HilbertModality.Rows
