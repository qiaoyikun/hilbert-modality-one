import HilbertModality.LayerProducts

/-! A finite inverse system on positive words. The rows need not be homogeneous.
The leading rows of order k are tested only on words of length k. -/
noncomputable section
namespace HilbertModality.Rows
open Module

abbrev W := Multiset ℕ
abbrev Row := W → ℂ
abbrev System := ℕ → Set Row
abbrev Space (H : HF) := Vec (radicalDim H)

def reads (R : System) := Submodule.span ℂ (⋃ k : ℕ, R (k+1))

def shift (i : ℕ) : Row →ₗ[ℂ] Row where
  toFun f a := if a = 0 then 0 else f (i ::ₘ a)
  map_add' f g := by funext a; by_cases h : a = 0 <;> simp [h]
  map_smul' c f := by funext a; by_cases h : a = 0 <;> simp [h]

def Full {ι : Type} (k : ℕ) (f : ι → Row) : Prop :=
  Submodule.span ℂ ((fun a j ↦ f j a) '' {a : W | a.card = k}) = ⊤

def Sized (k m : ℕ) (S : Set Row) : Prop :=
  ∃ f : Fin m → Row, Set.range f = S ∧ Full k f

structure Valid (H : HF) (R : System) : Prop where
  wf : wellFormed H
  size : ∀ k, 0 < k → k ≤ lastDegree H → Sized k (coeff H k) (R k)
  cut : ∀ k, 0 < k → lastDegree H < k → R k = ∅
  support : ∀ k, 0 < k → ∀ f ∈ R k, ∀ a, k < a.card → f a = 0
  step : ∀ k, 0 < k → ∀ f ∈ R k, ∀ i, shift i f ∈ reads R

section
variable {R : System} {H : HF} {k m : ℕ}

theorem read {f : Row} (hk : 0 < k) (h : f ∈ R k) : f ∈ reads R := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,h⟩)

theorem sized {ι : Type} [Fintype ι] (f : ι → Row)
    (h : Fintype.card ι = m) (hf : Full k f) : Sized k m (Set.range f) := by
  let e := Fintype.equivFinOfCardEq h
  refine ⟨f ∘ e.symm, by rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ], ?_⟩
  let g : (ι → ℂ) →ₗ[ℂ] Vec m := LinearMap.pi fun i ↦ LinearMap.proj (e.symm i)
  have hg : Function.Surjective g :=
    fun y ↦ ⟨y ∘ e, funext fun i ↦ congrArg y (e.apply_symm_apply i)⟩
  have hh := congrArg (Submodule.map g) hf
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hg, Set.image_image] at hh
  exact hh

theorem full_by_test {ι : Type} {f : ι → Row}
    (h : ∀ l : (ι → ℂ) →ₗ[ℂ] ℂ, (∀ a : W, a.card = k → l (fun j ↦ f j a) = 0) → l = 0) :
    Full k f := by
  by_contra hn
  obtain ⟨l,hl,hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn)
    inferInstance
  apply hl
  apply h
  intro a ha
  change l _ ∈ (⊥ : Submodule ℂ ℂ)
  rw [← hz]
  exact ⟨_,Submodule.subset_span ⟨a,ha,rfl⟩,rfl⟩

end

section
variable {H : HF} {R : System} {d : ℕ}

abbrev Blocks (H : HF) := (i : Fin (lastDegree H)) → Vec (coeff H (i.val+1))

theorem total (H : HF) : finrank ℂ (Blocks H) = radicalDim H := by
  have h (t : ℕ) : (∑ i ∈ Finset.range t, coeff H (i+1)) + (H.drop (t+1)).sum =
      radicalDim H := by
    induction t with
    | zero => simp [radicalDim]
    | succ t ih =>
      rw [Finset.sum_range_succ, add_assoc, ← drop_sum_eq]
      exact ih
  have hi := h (lastDegree H)
  rw [List.drop_eq_nil_of_le (by unfold lastDegree; omega),List.sum_nil,add_zero] at hi
  unfold Blocks
  rw [finrank_pi_fintype]
  simp only [Vec,finrank_pi,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ coeff H (i+1))]
  exact hi

def words (v : W → Vec d) (t : ℕ) := Submodule.span ℂ (v '' {a | t+1 ≤ a.card})

theorem word_mem (v : W → Vec d) {a : W} {t : ℕ} (h : t+1 ≤ a.card) :
    v a ∈ words v t := Submodule.subset_span ⟨a,h,rfl⟩

theorem less (v : W → Vec d) {t u : ℕ} (h : t ≤ u) : words v u ≤ words v t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact word_mem v (le_trans (Nat.succ_le_succ h) ha)

def Observes (v : W → Vec d) (f : Row) : Prop :=
  ∃ L : Vec d →ₗ[ℂ] ℂ, ∀ a : W, 0 < a.card → L (v a) = f a

theorem Observes.zero {v : W → Vec d} {L : Vec d →ₗ[ℂ] ℂ} {t : ℕ}
    (h : ∀ a : W, t < a.card → L (v a) = 0) :
    words v t ≤ LinearMap.ker L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact h a ha

theorem gain (h : Valid H R) {v : W → Space H}
    (hr : ∀ f ∈ reads R, Observes v f) (t : Fin (lastDegree H)) :
    coeff H (t.val+1) + finrank ℂ (words v (t.val+1)) ≤ finrank ℂ (words v t.val) := by
  obtain ⟨f,hf,hfull⟩ := h.size (t.val+1) (by omega) t.isLt
  have hmem (j) : f j ∈ R (t.val+1) := hf ▸ Set.mem_range_self j
  choose L hL using fun j ↦ hr (f j) (read (by omega) (hmem j))
  let p := LinearMap.pi L
  let A := words v t.val
  let B := words v (t.val+1)
  have hn : B ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change t.val+1+1 ≤ a.card at ha
    apply LinearMap.mem_ker.mpr
    exact funext fun j ↦ (hL j a (by omega)).trans (h.support _ (by omega) _ (hmem j) a ha)
  have ht : A.map p = ⊤ := by
    apply top_unique
    rw [← hfull]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a.card = t.val+1 at ha
    exact ⟨_,word_mem v ha.ge,funext fun j ↦ hL j a (by omega)⟩
  have hh := LinearMap.finrank_range_add_finrank_ker (p.comp A.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,ht,finrank_top,finrank_pi,
    Fintype.card_fin,LinearMap.ker_comp] at hh
  have hb := less v (Nat.le_succ t.val)
  have hle := Submodule.finrank_mono (Submodule.comap_mono (f := A.subtype) hn)
  rw [(Submodule.comapSubtypeEquivOfLe hb).finrank_eq] at hle
  exact (Nat.add_le_add_left hle _).trans_eq hh

end

variable {H : HF} {R : System} {v : W → Space H}

theorem ranks (h : Valid H R) (hr : ∀ f ∈ reads R, Observes v f)
    (t : ℕ) (ht : t ≤ lastDegree H) :
    finrank ℂ (words v t) = (H.drop (t+1)).sum := by
  have lower (k : ℕ) (hk : k ≤ lastDegree H) :
      (H.drop (k+1)).sum ≤ finrank ℂ (words v k) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [List.drop_eq_nil_of_le (by unfold lastDegree; omega),List.sum_nil]
      exact Nat.zero_le _
    | of_succ k hk ih =>
      rw [drop_sum_eq]
      exact (Nat.add_le_add_left ih _).trans (gain h hr ⟨k,hk⟩)
  apply le_antisymm _ (lower t ht)
  induction t with
  | zero =>
    simpa [Space,Vec,radicalDim] using (words v 0).finrank_le
  | succ t ih =>
    have he := gain h hr ⟨t,ht⟩
    have hb := ih (by omega)
    rw [drop_sum_eq] at hb
    exact Nat.le_of_add_le_add_left (he.trans hb)

theorem generates (h : Valid H R) (hr : ∀ f ∈ reads R, Observes v f) : words v 0 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [ranks h hr 0 (Nat.zero_le _)]
  simp [Space,Vec,radicalDim]
end HilbertModality.Rows
