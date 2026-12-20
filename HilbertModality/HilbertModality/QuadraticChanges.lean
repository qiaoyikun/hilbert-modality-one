import HilbertModality.TopCorrections

/-! The quadratic part of a generator change on rows of order at most four. -/
noncomputable section
namespace HilbertModality.Rows.Motion
open Module Fibers TopLayer Lex
variable {H : HF} {k n : ℕ} {R S : System} {m i j : ℕ} {A : Subst n}
variable {B : Model H R} {C : Model H S} {u : Arrow B C}
variable {L : Space H →ₗ[ℂ] ℂ} {p : Row} {a : W}

abbrev Quadratic (m : ℕ) := Box m 2 → ℂ

def Coefficients (C : Model H S) (v : Space H) (z : Quadratic m) : Prop :=
  ∀ L : Space H →ₗ[ℂ] ℂ, ∀ p, C.Records L p → Bounded m p →
    (∀ a : W, 2 < a.card → p a = 0) → L v = ∑ a : Box m 2, z a * p a.val

theorem coefficients {v : Space H} (hv : v ∈ powerFromOne C.law 1) (m) :
    ∃ z : Quadratic m, Coefficients C v z := by
  rw [C.powers] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    change 1 < a.card at ha
    by_cases hh : a ∈ box m 2
    · let i : Box m 2 := ⟨a,hh⟩
      refine ⟨fun j ↦ if j = i then 1 else 0,fun L p hl _ _ ↦ ?_⟩
      simp [hl _ (by omega : 0 < a.card),i]
    refine ⟨0,fun L p hl hp he ↦ ?_⟩
    simp only [hl a (by omega),Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    by_cases h : 2 < a.card
    · exact he a h
    exact hp a fun h' ↦ hh (mem_box.mpr ⟨by omega,h'⟩)
  | zero => exact ⟨0,fun _ _ _ _ _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z,hz⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨z+w,fun L p hl hp he ↦ ?_⟩
    simp [hz L p hl hp he,hw L p hl hp he,add_mul,Finset.sum_add_distrib]
  | smul c x _ hx =>
    obtain ⟨z,hz⟩ := hx
    refine ⟨c • z,fun L p hl hp he ↦ ?_⟩
    simp [hz L p hl hp he,Finset.mul_sum,mul_assoc]

theorem fix_eval (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (ha : 0 < a.card)
    (hl : C.Records L p) (hp : Bounded m p) (ha' : fits m a)
    (he : ∀ b : W, a.card < b.card → p b = 0) : L (u.g (B.val a)) = p a := by
  rw [C.component (t := a.card) (L := L) (fun b hb ↦ by rw [hl b (by omega),he _ hb])
      (u.leading hu ha),Model.record_pull hl A ha,hf.pull hm ha' hp]

def expansion (u : Arrow B C) (A : Subst n) (D : ℕ → Quadratic m) :=
  ∀ i, Coefficients C (u.g (B.val {i}) - C.lin (A i)) (D i)

theorem expand (hu : u.Has A) (m) : ∃ D : ℕ → Quadratic m, expansion u A D := by
  choose D hD using fun i ↦ coefficients (hu i) m
  exact ⟨D,hD⟩

variable {D : ℕ → Quadratic m}

theorem Fix.letter (hf : Fix A m) (hm : m ≤ n) (hl : C.Records L p)
    (hp : Bounded m p) (hi : i < m) : L (C.lin (A i)) = p {i} := by
  rw [← pull_one C A i,Model.record_pull hl A (by simp),hf.pull hm (by simp [fits,hi]) hp]

theorem single (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hl : C.Records L p) (hp : Bounded m p) (hi : i < m)
    (he : ∀ b : W, 2 < b.card → p b = 0) :
    L (u.g (B.val {i})) = p {i} + ∑ b : Box m 2, D i b * p b.val := by
  have hh := hD i L p hl hp he
  rw [map_sub,hf.letter hm hl hp hi] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem shifted {Z : Space H} (hl : C.Records L p)
    (hp : Bounded m p) (he : ∀ b : W, a.card+2 < b.card → p b = 0)
    (hz : Z - pull A a C.val ∈ powerFromOne C.law a.card)
    (hf : Fix A m) (hm : m ≤ n) (ha : 0 < a.card) (ha' : fits m a) :
    ∀ b : W, 1 < b.card → L (C.law Z (C.val b)) = p (a+b) := by
  intro b hb
  have hb' : 0 < b.card := by omega
  let M := L.comp (C.law (C.val b))
  have hM : C.Records M (fun x ↦ p (b+x)) := by
    intro x hx
    unfold M
    rw [LinearMap.comp_apply,C.tab _ _ hb' hx,hl _ (by simp;omega)]
  have hM' : Bounded m (fun x ↦ p (b+x)) :=
    fun x hx ↦ hp _ (fun h ↦ hx fun _ hi ↦ h _ (Multiset.mem_add.mpr (.inr hi)))
  rw [C.mem.2.1,add_comm a]
  change M Z = _
  have he' (x : W) (hx : a.card < x.card) : M (C.val x) = 0 := by
    rw [hM _ (by omega)]
    exact he (b+x) (by simp;omega)
  rw [C.component he' hz,Model.record_pull hM A ha,hf.pull hm ha' hM']

theorem times_bounded (hl : C.Records L p) (hp : Bounded m p)
    (Z : Space H) : Bounded m (fun b ↦ L (C.law Z (C.val b))) := by
  intro b hb
  have hb' : 0 < b.card := by
    by_contra! hz
    have : b = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [this,fits] at hb
  dsimp only
  rw [C.mem.2.1]
  exact C.kills (L := L.comp (C.law (C.val b))) (t := 0)
    (fun a ha ↦ by
      rw [LinearMap.comp_apply,C.tab _ _ hb' ha,hl _ (by simp;omega)]
      exact hp _ fun h ↦ hb fun _ hi ↦ h _ (Multiset.mem_add.mpr (.inl hi))) (by trivial)

theorem cons (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hl : C.Records L p) (hp : Bounded m p) (hi : i < m)
    (ha : 0 < a.card) (ha' : fits m a) (he : ∀ b : W, a.card+2 < b.card → p b = 0) :
    L (u.g (B.val (i ::ₘ a))) = L (C.law (C.val {i}) (u.g (B.val a))) +
      ∑ b : Box m 2, D i b * p (a+b.val) := by
  let Z := u.g (B.val a)
  let M := L.comp (C.law Z)
  let q := fun b ↦ L (C.law Z (C.val b))
  have hM : C.Records M q := fun _ _ ↦ rfl
  have hq := times_bounded hl hp Z
  have hz := shifted hl hp he (u.leading hu ha) hf hm ha ha'
  have ht : ∀ b : W, 2 < b.card → q b = 0 := by
    intro b hb
    exact (hz b (by omega)).trans (he _ (by simp;omega))
  have hs := single hf hm hD hM hq hi ht
  rw [← Multiset.singleton_add,← B.tab _ _ (by simp) ha,u.mult,
    C.mem.2.1 _ (u.g (B.val a)),C.mem.2.1 (C.val {i})]
  refine hs.trans (congrArg (_ + ·) (Finset.sum_congr rfl (fun b _ ↦ ?_)))
  exact congrArg (D i b * ·) (hz b.val (by rw [(mem_box.mp b.property).1];decide))

theorem next (hl : C.Records L p) (i : ℕ) :
    C.Records (L.comp (C.law (C.val {i}))) (fun b ↦ p (i ::ₘ b)) := by
  intro b hb
  rw [LinearMap.comp_apply,C.tab _ _ (by simp) hb,Multiset.singleton_add,hl _ (by simp)]

theorem boundCons (hp : Bounded m p) (i : ℕ) : Bounded m (fun b ↦ p (i ::ₘ b)) :=
  fun _ h ↦ hp _ (fun h' ↦ h fun _ hi ↦ h' _ (Multiset.mem_cons_of_mem hi))

theorem pair (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hl : C.Records L p) (hp : Bounded m p) (hi : i < m) (hj : j < m)
    (he : ∀ b : W, 3 < b.card → p b = 0) :
    L (u.g (B.val (i ::ₘ {j}))) = p (i ::ₘ {j}) +
      (∑ b : Box m 2, D j b * p (i ::ₘ b.val)) +
      ∑ b : Box m 2, D i b * p (j ::ₘ b.val) := by
  have hs := single hf hm hD (next hl i) (boundCons hp i) hj
    (fun _ hb ↦ he _ (by simp;omega))
  rw [cons hu hf hm hD hl hp hi (by simp) (by simp [fits,hj]) (by simpa using he)]
  simpa only [LinearMap.comp_apply,Multiset.singleton_add] using
    congrArg (· + ∑ b : Box m 2, D i b * p (j ::ₘ b.val)) hs

theorem triple (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hl : C.Records L p) (hp : Bounded m p) (hi : i < m) (hj : j < m) (hk : k < m)
    (he : ∀ b : W, 4 < b.card → p b = 0) :
    L (u.g (B.val (i ::ₘ j ::ₘ {k}))) = p (i ::ₘ j ::ₘ {k}) +
      (∑ b : Box m 2, D k b * p (i ::ₘ j ::ₘ b.val)) +
      (∑ b : Box m 2, D j b * p (i ::ₘ k ::ₘ b.val)) +
      ∑ b : Box m 2, D i b * p (j ::ₘ k ::ₘ b.val) := by
  have hs := pair hu hf hm hD (next hl i) (boundCons hp i) hj hk
    (fun _ hb ↦ he _ (by simp;omega))
  rw [cons hu hf hm hD hl hp hi (by simp) (by simp [fits,hj,hk]) (by simpa using he)]
  simpa only [LinearMap.comp_apply,Multiset.cons_add,Multiset.singleton_add] using
    congrArg (· + ∑ b : Box m 2, D i b * p (j ::ₘ k ::ₘ b.val)) hs
end HilbertModality.Rows.Motion
