import HilbertModality.RowDual

noncomputable section
namespace HilbertModality.Rows
open TopLayer

variable {H : HF} {R S : System} {n : ℕ}

namespace Model
variable (B : Model H R)

def letters (n : ℕ) := ∀ i : ℕ, n ≤ i → B.val {i} = 0

def lin (x : Vec n) : Space H := ∑ i, x i • B.val {i.val}

theorem split (hb : B.letters n) (x : Space H) :
    ∃ a : Vec n, x - B.lin a ∈ powerFromOne B.law 1 := by
  have hx : x ∈ words B.val 0 := by rw [B.gen]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    change 1 ≤ w.card at hw
    rcases hw.eq_or_lt with h|h
    · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h.symm
      by_cases hi : i < n
      · refine ⟨basisVector ⟨i,hi⟩,?_⟩
        simp [lin,basisVector,Pi.single_apply,ite_smul]
      · exact ⟨0, by simp [lin,hb i (le_of_not_gt hi)]⟩
    · exact ⟨0, by simpa [lin] using B.positive h⟩
  | zero => exact ⟨0, by simp [lin]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    simpa only [lin,Pi.add_apply,add_smul,Finset.sum_add_distrib,sub_add_sub_comm] using
      Submodule.add_mem _ ha hb
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨c • a,?_⟩
    simpa only [lin,Pi.smul_apply,smul_eq_mul,smul_sub,Finset.smul_sum,smul_smul] using
      Submodule.smul_mem _ c ha

theorem pull_mul (A : Subst n) (i : ℕ) (w : W) (hw : 0 < w.card) :
    pull A (i ::ₘ w) B.val = B.law (B.lin (A i)) (pull A w B.val) := by
  rw [pull_cons,lin,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,pull_map]
  apply congrArg (A i j • ·)
  apply pull_congr
  intro a ha _
  rw [B.tab _ _ (by simp) (by omega),Multiset.singleton_add]

end Model

structure Arrow {H : HF} {R S : System} (B : Model H R) (C : Model H S) where
  g : Space H ≃ₗ[ℂ] Space H
  mult : ∀ x y, g (B.law x y) = C.law (g x) (g y)

namespace Arrow
variable {B : Model H R} {C : Model H S} (u : Arrow B C)

def inv : Arrow C B := ⟨u.g.symm,by
  intro x y
  apply u.g.injective
  rw [LinearEquiv.apply_symm_apply,u.mult,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]⟩

theorem mem {t : ℕ} {x : Space H} (hx : x ∈ powerFromOne B.law t) :
    u.g x ∈ powerFromOne C.law t := by
  have h : Respects B.law C.law u.g.toLinearMap := u.mult
  rw [← h.powers u.g.surjective t]
  exact ⟨x,hx,rfl⟩

def Has (A : Subst n) : Prop :=
  ∀ i : ℕ, u.g (B.val {i}) - C.lin (A i) ∈ powerFromOne C.law 1

theorem matrix (hb : B.letters n) (hc : C.letters n) :
    ∃ A : Mat n n, u.Has (sub A) := by
  choose a ha using fun i ↦ C.split hc (u.g (B.val {i}))
  refine ⟨fun p ↦ a p.1.val p.2, fun i ↦ ?_⟩
  by_cases hi : i < n
  · rw [show sub (fun p : Fin n × Fin n ↦ a p.1.val p.2) i = a i by
      funext j; simp [sub,hi]]
    exact ha i
  · simp [hb i (le_of_not_gt hi),Model.lin,sub,hi]

theorem leading {A : Subst n} (h : u.Has A) {a : W} (ha : 0 < a.card) :
    u.g (B.val a) - pull A a C.val ∈ powerFromOne C.law a.card := by
  induction a using Multiset.induction_on with
  | empty => simp at ha
  | @cons i w ih =>
    by_cases hw : w = 0
    · subst w
      simpa only [pull_cons,pull_zero,Multiset.card_cons,Multiset.card_zero] using h i
    have hw' := Multiset.card_pos.mpr hw
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw'.ne'
    have h₁ := square_mul C.mem.2.2.1 (h i) (u.mem (B.positive (show k < w.card by omega)))
    have h₂ := law_mul_mem (C.lin (A i)) (ih hw')
    rw [show k+1 = w.card from hk.symm] at h₁
    have hh := Submodule.add_mem _ h₁ h₂
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel,← u.mult,
      B.tab _ _ (by simp) hw',Multiset.singleton_add,← C.pull_mul _ _ _ hw'] at hh
    rwa [Multiset.card_cons]

end Arrow
end HilbertModality.Rows

/-! A functional zero on higher powers is read by rows of the same or lower order. -/
namespace HilbertModality.Rows
open Module
variable {R S : System} {H : HF} {k n : ℕ}

def through (R : System) (k : ℕ) :=
  Submodule.span ℂ {f | ∃ j, 0 < j ∧ j ≤ k ∧ f ∈ R j}

theorem split_through (R : System) (k : ℕ) :
    through R (k+1) = through R k ⊔ Submodule.span ℂ (R (k+1)) := by
  unfold through
  rw [← Submodule.span_union]
  congr 1
  ext f
  constructor
  · rintro ⟨j,hj,ht,hf⟩
    rcases ht.eq_or_lt with rfl|h
    · exact Or.inr hf
    · exact Or.inl ⟨j,hj,by omega,hf⟩
  · rintro (⟨j,hj,ht,hf⟩|h)
    · exact ⟨j,hj,by omega,hf⟩
    · exact ⟨k+1,by omega,le_rfl,h⟩

theorem late (h : Valid H R) {f} (hf : f ∈ through R k) (a : W) (ha : k < a.card) :
    f a = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,hj,ht,hu⟩ := hu
    exact h.support j hj u hu a (by omega)
  | zero => rfl
  | add f g _ _ hf hg => simp [hf,hg]
  | smul c f _ hf => simp [hf]

theorem leading_zero (h : Valid H R) (hk : 0 < k) {f} (hf : f ∈ Submodule.span ℂ (R k))
    (he : ∀ a : W, a.card = k → f a = 0) : f = 0 := by
  by_cases hu : lastDegree H < k
  · rwa [h.cut _ hk hu, Submodule.span_empty,Submodule.mem_bot] at hf
  obtain ⟨u,hr,hfull⟩ := h.size k hk (by omega)
  rw [← hr,Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c,rfl⟩ := hf
  let L : Vec (coeff H k) →ₗ[ℂ] ℂ := ∑ i, c i • LinearMap.proj i
  have ht : ⊤ ≤ LinearMap.ker L := by
    rw [← hfull]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,Finset.sum_apply,
      Pi.smul_apply] using he a ha
  have hc (i) : c i = 0 := by
    have hz := LinearMap.mem_ker.mp (ht (Submodule.mem_top (x := basisVector i)))
    simpa [L,basisVector,Pi.single_apply,LinearMap.sum_apply] using hz
  simp [hc]

theorem trim (h : Valid H R) {f : Row} (hf : f ∈ reads R)
    (hz : ∀ a : W, k < a.card → f a = 0) : f ∈ through R k := by
  have hb : reads R ≤ through R (lastDegree H) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    by_cases hu : j+1 ≤ lastDegree H
    · exact Submodule.subset_span ⟨_,Nat.succ_pos j,hu,hj⟩
    rw [h.cut _ (by omega) (by omega)] at hj
    contradiction
  suffices ∀ m, f ∈ through R m → f ∈ through R k from this _ (hb hf)
  intro m hm
  induction m with
  | zero =>
    have h0 : through R 0 ≤ through R k := Submodule.span_mono (by
      rintro _ ⟨j,hj,ht,_⟩;omega)
    exact h0 hm
  | succ m ih =>
    by_cases he : m+1 ≤ k
    · exact (Submodule.span_mono (by
        rintro u ⟨j,hj,ht,hu⟩; exact ⟨j,hj,ht.trans he,hu⟩) :
        through R (m+1) ≤ through R k) hm
    rw [split_through, Submodule.mem_sup] at hm
    obtain ⟨u,hu,w,hw,rfl⟩ := hm
    have hw' : w = 0 := by
      apply leading_zero h (by omega) hw
      intro a ha
      simpa [late h hu a (by omega)] using hz a (by omega)
    apply ih
    rwa [hw',add_zero]

theorem Arrow.transport {B : Model H R} {C : Model H S} (u : Arrow B C)
    {A : Subst n} (h : u.Has A) (hr : Valid H R) (hk : 0 < k)
    {f : Row} (hf : f ∈ reads S) (hz : ∀ a : W, k < a.card → f a = 0) :
    ∃ p ∈ Submodule.span ℂ (R k), ∀ a : W, a.card = k → pull A a f = p a := by
  obtain ⟨L,hL⟩ := C.observer hf
  obtain ⟨g,hg,he⟩ := B.coords.complete (L.comp u.g.toLinearMap)
  have h0 (a : W) (ha : k < a.card) : L (C.val a) = 0 := (hL a (by omega)).trans (hz a ha)
  have ht : g ∈ through R k := by
    apply trim hr hg
    intro a ha
    rw [← he]
    exact C.kills h0 (u.mem (B.positive ha))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [split_through,Submodule.mem_sup] at ht
  obtain ⟨b,hb,p,hp,rfl⟩ := ht
  refine ⟨p,hp,fun a ha ↦ ?_⟩
  have hm := u.leading h (show 0 < a.card by omega)
  rw [ha] at hm
  have hl := C.component h0 hm
  rw [pull_map] at hl
  have hq := he a
  change L (u.g (B.val a)) = _ at hq
  rw [hq,Pi.add_apply,late hr hb a (by omega),zero_add] at hl
  exact (pull_congr A f (fun c hc _ ↦ (hL c (by omega)).symm)).trans hl.symm

end HilbertModality.Rows
