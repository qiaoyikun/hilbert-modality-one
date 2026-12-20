import HilbertModality.RowTypes

noncomputable section
namespace HilbertModality.Rows
open Module

variable {H : HF} {R : System} {d : ℕ}

def tab (v : W → Vec d) : Submodule ℂ Row where
  carrier := {f | Observes v f}
  zero_mem' := ⟨0,fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨L,hL⟩ ⟨N,hN⟩
    exact ⟨L+N,fun a ha ↦ by simp [hL a ha,hN a ha]⟩
  smul_mem' := by
    rintro c f ⟨L,hL⟩
    exact ⟨c • L,fun a ha ↦ by simp [hL a ha]⟩

structure Coordinates {H : HF} (R : System) (v : W → Space H) : Prop where
  observed : ∀ f ∈ reads R, Observes v f
  complete : ∀ L : Space H →ₗ[ℂ] ℂ, ∃ f ∈ reads R, ∀ a, L (v a) = f a

theorem coordinates (h : Valid H R) : ∃ v : W → Space H, Coordinates (H := H) R v := by
  let E : Space H ≃ₗ[ℂ] Blocks H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [total];simp [Space,Vec])
  choose f hf _ using fun i : Fin (lastDegree H) ↦ h.size (i.val+1) (by omega) i.isLt
  let v := fun a ↦ E.symm (fun i j ↦ f i j a)
  have hv (a i j) : E (v a) i j = f i j a := by simp [v]
  refine ⟨v,?_,?_⟩
  · have ht : reads R ≤ tab v := by
      apply Submodule.span_le.mpr
      rintro u hu
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hu
      by_cases hk' : k < lastDegree H
      · rw [← hf ⟨k,hk'⟩] at hk
        obtain ⟨j,rfl⟩ := hk
        exact ⟨(LinearMap.proj j).comp ((LinearMap.proj ⟨k,hk'⟩).comp E.toLinearMap),
          fun a _ ↦ hv a _ j⟩
      · rw [h.cut _ (by omega) (by omega)] at hk
        contradiction
    exact fun _ hu ↦ ht hu
  · intro L
    let b := fun i : Fin (lastDegree H) ↦ fun j : Fin (coeff H (i.val+1)) ↦
      E.symm (Pi.single i (basisVector j))
    refine ⟨∑ i, ∑ j, L (b i j) • f i j,?_,?_⟩
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (read (k := i.val+1) (by omega) ?_)
      rw [← hf i]; exact Set.mem_range_self _
    · intro a
      have he : v a = ∑ i, ∑ j, f i j a • b i j := by
        apply E.injective
        funext k
        simp only [b,map_sum,map_smul,LinearEquiv.apply_symm_apply,Finset.sum_apply,
          Pi.smul_apply]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same]
          rw [TopLayer.expand]
          exact funext (hv a k)
        · intro i _ hi
          simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · simp
      rw [he]
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp only [mul_comm]

end HilbertModality.Rows

/-! Contractions give a commutative associative multiplication on the word images. -/
namespace HilbertModality.Rows
open Module

section
variable {H : HF} {R : System} {d : ℕ} {v : W → Space H}

theorem closed (h : Valid H R) (i : ℕ) : reads R ≤ (reads R).comap (shift i) := by
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hf
  exact h.step (k+1) (by omega) f hk i

theorem operator (h : Valid H R) (hv : Coordinates R v) (a : W) :
    ∃ M : Space H →ₗ[ℂ] Space H, ∀ b : W, 0 < b.card → M (v b) = v (a+b) := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨LinearMap.id,fun b _ ↦ by simp⟩
  | @cons i a ih =>
    obtain ⟨M,hM⟩ := ih
    choose f hf hL using fun j : Fin (radicalDim H) ↦ hv.complete (LinearMap.proj j)
    choose L hp using fun j ↦ hv.observed (shift i (f j)) (closed h i (hf j))
    refine ⟨(LinearMap.pi L).comp M,fun b hb ↦ ?_⟩
    have ha : 0 < (a+b).card := by rw [Multiset.card_add];omega
    have hn : a+b ≠ 0 := Multiset.card_pos.mp ha
    rw [LinearMap.comp_apply,hM b hb,Multiset.cons_add]
    funext j
    exact (hp j (a+b) ha).trans ((if_neg hn).trans (hL j _).symm)

def Table (v : W → Vec d) (m : Law d) : Prop :=
  ∀ a b : W, 0 < a.card → 0 < b.card → m (v a) (v b) = v (a+b)

theorem product (h : Valid H R) (hv : Coordinates R v) :
    ∃ m : Law (radicalDim H), Table v m := by
  choose M hm using operator h hv
  have rep (y : Space H) : ∃ L : Space H →ₗ[ℂ] Space H,
      ∀ a : W, 0 < a.card → L (v a) = M a y := by
    have hy : y ∈ words v 0 := by rw [generates h hv.observed]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,hb,rfl⟩ := hz
      exact ⟨M b,fun a ha ↦ by rw [hm _ _ ha,hm _ _ hb,add_comm]⟩
    | zero => exact ⟨0,fun _ _ ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨L,hL⟩ := hx
      obtain ⟨N,hN⟩ := hy
      exact ⟨L+N,fun a ha ↦ by simp [hL a ha,hN a ha]⟩
    | smul c x _ hx =>
      obtain ⟨L,hL⟩ := hx
      exact ⟨c • L,fun a ha ↦ by simp [hL a ha]⟩
  let B := Pi.basisFun ℂ (Fin (radicalDim H))
  choose L hL using fun i ↦ rep (B i)
  let m := LinearMap.flip (B.constr ℂ L)
  refine ⟨m,fun a b ha hb ↦ ?_⟩
  have he : m (v a) = M a := by
    apply B.ext
    intro i
    change B.constr ℂ L (B i) (v a) = _
    rw [Basis.constr_basis,hL _ _ ha]
  rw [he,hm _ _ hb]

theorem on_words {v : W → Vec d} (ht : words v 0 = ⊤)
    {l p : Vec d →ₗ[ℂ] Vec d} (h : ∀ a : W, 0 < a.card → l (v a) = p (v a)) : l = p := by
  have hb : words v 0 ≤ LinearMap.ker (l - p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact sub_eq_zero.mpr (h a ha)
  rw [ht,top_le_iff,LinearMap.ker_eq_top] at hb
  exact sub_eq_zero.mp hb

end

variable {H : HF} {R : System} {d : ℕ} {v : W → Vec d} {m : Law d}

theorem Table.comm (hm : Table v m) (ht : words v 0 = ⊤) (x y : Vec d) :
    m x y = m y x := by
  have hc (a : W) (ha : 0 < a.card) : m (v a) = LinearMap.flip m (v a) := by
    apply on_words ht
    intro b hb
    change m (v a) (v b) = m (v b) (v a)
    rw [hm _ _ ha hb,hm _ _ hb ha,add_comm]
  exact DFunLike.congr_fun (on_words ht (l := LinearMap.flip m y) (p := m y)
    (fun a ha ↦ DFunLike.congr_fun (hc a ha) y)) x

theorem Table.assoc (hm : Table v m) (ht : words v 0 = ⊤) (x y z : Vec d) :
    m (m x y) z = m x (m y z) := by
  have h₁ (a b : W) (ha : 0 < a.card) (hb : 0 < b.card) :
      m (m (v a) (v b)) = (m (v a)).comp (m (v b)) := by
    apply on_words ht
    intro c hc
    rw [LinearMap.comp_apply,hm _ _ ha hb,hm _ _ hb hc,
      hm _ _ (by rw [Multiset.card_add];omega) hc,
      hm _ _ ha (by rw [Multiset.card_add];omega),add_assoc]
  have h₂ (a : W) (ha : 0 < a.card) :
      (LinearMap.flip m z).comp (m (v a)) = (m (v a)).comp (LinearMap.flip m z) :=
    on_words ht fun b hb ↦ DFunLike.congr_fun (h₁ a b ha hb) z
  have h₃ : (LinearMap.flip m z).comp (LinearMap.flip m y) = LinearMap.flip m (m y z) :=
    on_words ht fun a ha ↦ DFunLike.congr_fun (h₂ a ha) y
  exact DFunLike.congr_fun h₃ x

theorem Table.powers (hm : Table v m) (ht : words v 0 = ⊤) (t : ℕ) :
    powerFromOne m t = words v t := by
  induction t with
  | zero => exact ht.symm
  | succ t ih =>
    rw [powerFromOne,ih]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,y,hy,rfl⟩
      have hb : words v 0 ≤ (words v (t+1)).comap (LinearMap.flip m y) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a,ha,rfl⟩
        suffices words v t ≤ (words v (t+1)).comap (m (v a)) from this hy
        apply Submodule.span_le.mpr
        rintro _ ⟨b,hb,rfl⟩
        change t+1 ≤ b.card at hb
        change 0+1 ≤ a.card at ha
        change m (v a) (v b) ∈ words v (t+1)
        rw [hm _ _ ha (by omega)]
        exact word_mem v (by rw [Multiset.card_add];omega)
      rw [ht] at hb
      exact hb (Submodule.mem_top (x := x))
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      change t+1+1 ≤ a.card at ha
      obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < a.card by omega)
      obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hi
      rw [Multiset.card_cons] at ha
      exact Submodule.subset_span ⟨v {i},v b,word_mem v (by omega),
        by rw [hm _ _ (by simp) (by omega),Multiset.singleton_add]⟩

structure Model (H : HF) (R : System) where
  law : Law (radicalDim H)
  mem : law ∈ X H
  val : W → Space H
  tab : Table val law
  coords : Coordinates R val
  powers : ∀ t, powerFromOne law t = words val t

theorem Valid.model (h : Valid H R) : Nonempty (Model H R) := by
  obtain ⟨v,hv⟩ := coordinates h
  obtain ⟨m,hm⟩ := product h hv
  have ht := generates h hv.observed
  refine ⟨m,⟨h.wf,hm.comm ht,hm.assoc ht,?_,?_⟩,v,hm,hv,hm.powers ht⟩
  · rw [← Submodule.finrank_eq_zero,hm.powers ht,ranks h hv.observed _ le_rfl,
      List.drop_eq_nil_of_le (by unfold lastDegree;omega),List.sum_nil]
  · intro t ht'
    rw [hm.powers ht,ranks h hv.observed _ ht']
end HilbertModality.Rows
