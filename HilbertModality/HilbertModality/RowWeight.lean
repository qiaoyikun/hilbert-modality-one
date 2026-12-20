import HilbertModality.RowTangent

/-! The degree operator on an algebra with a relation changed in the socle.
Its failure to be a derivation records the relation change. -/
noncomputable section
namespace HilbertModality.Rows
open Module

section
variable {H : HF} {R : System} {d r : ℕ} {B : Model H R}

/-- The single exceptional degree is d. The correction takes values in the
socle in degree at least r. Its coefficient includes the difference r - d. -/
structure Change (B : Model H R) (d r : ℕ) (F : W → Space H) : Prop where
  depth : d < r
  zero : ∀ a : W, a.card ≠ d → F a = 0
  high : ∀ a, F a ∈ powerFromOne B.law (r-1)
  socle : ∀ a y, B.law (F a) y = 0
  row : ∀ k, 0 < k → ∀ f ∈ R k, ∀ L, B.Records L f →
    ∀ a : W, 0 < a.card → L (F a) = ((k:ℂ) - a.card) * f a

def Euler (B : Model H R) (F : W → Space H) (E : Module.End ℂ (Space H)) : Prop :=
  ∀ a : W, 0 < a.card → E (B.val a) = (a.card:ℂ) • B.val a + F a

variable {F : W → Space H} {E : Module.End ℂ (Space H)}

theorem Change.operator (h : Change B d r F) : ∃ E, Euler B F E := by
  let w := fun a : W ↦ (a.card:ℂ) • B.val a + F a
  have step (f) (hf : f ∈ reads R) (L) (hL : B.Records L f) :
      ∃ N : Space H →ₗ[ℂ] ℂ, ∀ a : W, 0 < a.card → N (B.val a) = L (w a) := by
    induction hf using Submodule.span_induction generalizing L with
    | mem f hf =>
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hf
      refine ⟨((k+1:ℕ):ℂ) • L,fun a ha ↦ ?_⟩
      simp only [w,map_add,map_smul,LinearMap.smul_apply,hL _ ha,h.row _ (by omega) _ hk L hL _ ha,
        smul_eq_mul]
      ring
    | zero =>
      have : L = 0 := linear_eq B.gen (fun a ha ↦ hL a ha)
      exact ⟨0,by simp [this]⟩
    | add f g hf hg ih ig =>
      obtain ⟨P,hP⟩ := B.observer hf
      obtain ⟨Q,hQ⟩ := B.observer hg
      obtain ⟨M,hM⟩ := ih P hP
      obtain ⟨N,hN⟩ := ig Q hQ
      have : L = P+Q := linear_eq B.gen fun a ha ↦ by simp [hL a ha,hP a ha,hQ a ha]
      exact ⟨M+N,fun a ha ↦ by simp [this,hM a ha,hN a ha]⟩
    | smul c f hf ih =>
      obtain ⟨P,hP⟩ := B.observer hf
      obtain ⟨M,hM⟩ := ih P hP
      have : L = c • P := linear_eq B.gen fun a ha ↦ by simp [hL a ha,hP a ha]
      exact ⟨c • M,fun a ha ↦ by simp [this,hM a ha]⟩
  choose f hf he using fun i : Fin (radicalDim H) ↦ B.coords.complete (LinearMap.proj i)
  choose N hN using fun i ↦ step _ (hf i) _ (fun a _ ↦ he i a)
  exact ⟨LinearMap.pi N,fun a ha ↦ funext fun i ↦ hN i a ha⟩

theorem Change.weight (h : Change B d r F) (he : Euler B F E) {k : ℕ}
    {x} (hx : x ∈ powerFromOne B.law k) :
    E x - ((k+1:ℕ):ℂ) • x ∈ powerFromOne B.law (k+1) := by
  rw [B.powers] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,ha,rfl⟩ := hy
    change k+1 ≤ a.card at ha
    rw [he _ (by omega),add_sub_right_comm]
    apply Submodule.add_mem
    · rcases ha.eq_or_lt with hh|hh
      · rw [hh,sub_self];simp
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (B.positive hh))
        (Submodule.smul_mem _ _ (B.positive hh))
    · by_cases hd : a.card = d
      · have hm := h.high a
        rw [B.powers] at hm ⊢
        exact less _ (by have := h.depth; omega) hm
      rw [h.zero _ hd];simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,smul_comm _ c,← smul_sub]
    exact Submodule.smul_mem _ _ hx

end

variable {H : HF} {R S : System} {d r : ℕ}
variable {B : Model H R} {C : Model H S}
variable {F : W → Space H} {E : Module.End ℂ (Space H)}

def bracket {m : ℕ} (b : Law m) (D : Module.End ℂ (Vec m)) : Law m :=
  LinearMap.mk₂ ℂ (fun x y ↦ D (b x y) - b (D x) y - b x (D y))
    (by intros; simp only [map_add,LinearMap.add_apply];abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_sub])
    (by intros; simp only [map_add];abel)
    (by intros; simp only [map_smul,smul_sub])

theorem bracket_eq {m : ℕ} (b : Law m) (D : Module.End ℂ (Vec m)) (x y : Vec m) :
    bracket b D x y = D (b x y) - b (D x) y - b x (D y) := rfl

theorem Change.bracket_val (h : Change B d r F) (he : Euler B F E)
    (a b : W) (ha : 0 < a.card) (hb : 0 < b.card) :
    bracket B.law E (B.val a) (B.val b) = F (a+b) := by
  rw [bracket_eq,B.tab a b ha hb,he _ (by rw [Multiset.card_add];omega),he _ ha,he _ hb]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.socle,
    B.mem.2.1 (B.val a) (F b),B.tab a b ha hb,Multiset.card_add,Nat.cast_add,add_smul]
  abel

theorem Change.vanish (h : Change B d r F) (he : Euler B F E) {i j : ℕ} (hn : d ≤ i+j+1)
    {x y} (hx : x ∈ powerFromOne B.law i) (hy : y ∈ powerFromOne B.law j) :
    bracket B.law E x y = 0 := by
  rw [B.powers] at hx hy
  suffices words B.val i ≤ LinearMap.ker (LinearMap.flip (bracket B.law E) y) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  suffices words B.val j ≤ LinearMap.ker (bracket B.law E (B.val a)) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change i+1 ≤ a.card at ha
  change j+1 ≤ b.card at hb
  apply LinearMap.mem_ker.mpr
  rw [h.bracket_val he _ _ (by omega) (by omega),h.zero _ (by rw [Multiset.card_add];omega)]

namespace Arrow
variable (u : Arrow B C)

def conjugate (E : Module.End ℂ (Space H)) : Module.End ℂ (Space H) :=
  u.g.toLinearMap.comp (E.comp u.g.symm.toLinearMap)

theorem weight (h : Change B d r F) (he : Euler B F E) {k : ℕ} {x}
    (hx : x ∈ powerFromOne C.law k) :
    u.conjugate E x - ((k+1:ℕ):ℂ) • x ∈ powerFromOne C.law (k+1) := by
  have hh := u.mem (h.weight he (u.inv.mem hx))
  change u.g (E (u.g.symm x) - _ • u.g.symm x) ∈ _ at hh
  rw [map_sub,map_smul,u.g.apply_symm_apply] at hh
  exact hh

theorem compare (h : Change B d r F) (he : Euler B F E)
    {i j : ℕ} (hd : d = i+j+2) {x y X Y : Space H}
    (hx : x ∈ powerFromOne B.law i) (hy : y ∈ powerFromOne B.law j)
    (hX : u.g x - X ∈ powerFromOne C.law (i+1))
    (hY : u.g y - Y ∈ powerFromOne C.law (j+1)) :
    bracket C.law (u.conjugate E) X Y = u.g (bracket B.law E x y) := by
  have hx' := u.inv.mem hX
  have hy' := u.inv.mem hY
  change u.g.symm (u.g x - X) ∈ _ at hx'
  change u.g.symm (u.g y - Y) ∈ _ at hy'
  rw [map_sub,LinearEquiv.symm_apply_apply] at hx' hy'
  have h₁ := h.vanish he (by omega) hx' hy
  have h₂ := h.vanish he (by omega) (show u.g.symm X ∈ powerFromOne B.law i by
    simpa using Submodule.sub_mem _ hx (powerFromOne_succ_le _ _ hx')) hy'
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h₁
  rw [map_sub,sub_eq_zero] at h₂
  rw [h₁,h₂,bracket_eq,bracket_eq,map_sub,map_sub,u.mult,u.mult,
    u.g.apply_symm_apply,u.g.apply_symm_apply]
  have hxy : B.law (u.g.symm X) (u.g.symm Y) = u.g.symm (C.law X Y) := (u.inv.mult X Y).symm
  rw [hxy]
  rfl

end Arrow
end HilbertModality.Rows

/-! Reading a relation change in a socle direction. A single linear functional J
accounts for all relations, so it can also be used on linear combinations. -/
namespace HilbertModality.Rows
open Module

variable {H : HF} {R S : System} {d r : ℕ} {B : Model H R} {C : Model H S}
variable {F : W → Space H}

def Invisible (C : Model H S) (L : Space H →ₗ[ℂ] ℂ) (X : Space H) (j : ℕ) :=
  ∀ y ∈ powerFromOne C.law j, L (C.law X y) = 0

theorem invisible {L : Space H →ₗ[ℂ] ℂ} {X : Space H} {j : ℕ}
    (h : ∀ a : W, j < a.card → L (C.law X (C.val a)) = 0) : Invisible C L X j := by
  intro y hy
  exact C.kills (L := L.comp (C.law X)) h hy

theorem Arrow.functional (u : Arrow B C) (h : Change B d r F)
    (L : Space H →ₗ[ℂ] ℂ) (hl : ∀ z ∈ powerFromOne C.law r, L z = 0) :
    ∃ J : Space H →ₗ[ℂ] ℂ,
      (∀ z ∈ powerFromOne C.law (r-1), J z = ((r:ℂ)-d) * L z) ∧
      ∀ (a b : W) (i j : ℕ) (X Y : Space H),
        a.card = i+1 → b.card = j+1 → d = i+j+2 →
        u.g (B.val a) - X ∈ powerFromOne C.law (i+1) →
        u.g (B.val b) - Y ∈ powerFromOne C.law (j+1) →
        Invisible C L Y (i+1) → Invisible C L X (j+1) →
        J (C.law X Y) = L (u.g (F (a+b))) := by
  obtain ⟨E,he⟩ := h.operator
  let D := u.conjugate E
  refine ⟨L.comp D - (d:ℂ) • L,?_,?_⟩
  · intro z hz
    have hz' := u.weight h he hz
    rw [Nat.sub_add_cancel (show 1 ≤ r by have := h.depth; omega)] at hz'
    have hn := hl _ hz'
    rw [map_sub,map_smul,sub_eq_zero] at hn
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,D,hn,
      smul_eq_mul,sub_mul]
  intro a b i j X Y ha hb hd hx hy hY hX
  have hx' := B.positive (show i < a.card by omega)
  have hy' := B.positive (show j < b.card by omega)
  have h₁ : X ∈ powerFromOne C.law i := by
    simpa using Submodule.sub_mem _ (u.mem hx') (powerFromOne_succ_le _ _ hx)
  have h₂ : Y ∈ powerFromOne C.law j := by
    simpa using Submodule.sub_mem _ (u.mem hy') (powerFromOne_succ_le _ _ hy)
  have hp := hY _ (u.weight h he h₁)
  have hq := hX _ (u.weight h he h₂)
  rw [map_sub,map_smul,map_sub,map_smul,C.mem.2.1 Y,C.mem.2.1 Y X] at hp
  rw [map_sub,map_smul,map_sub,map_smul] at hq
  have hm := u.compare h he hd hx' hy' hx hy
  rw [bracket_eq,h.bracket_val he a b (by omega) (by omega)] at hm
  rw [← hm,map_sub,map_sub]
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,D,smul_eq_mul,hd,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hp hq ⊢
  linear_combination hp + hq

end HilbertModality.Rows
