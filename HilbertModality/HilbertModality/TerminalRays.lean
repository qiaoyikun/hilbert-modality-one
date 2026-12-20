import HilbertModality.RowSplice

/-! Individual endpoint corrections, including those in the first degree of the rays. -/
noncomputable section
namespace HilbertModality.Rows.Tangent
open Module Fibers TopLayer Infinitesimal
variable {H : HF} {ι : Type} {r k : ℕ} {R : System} {g : Row} {i j : ℕ}
variable {p : ℕ → Point} {F : ℕ → Row} {b : ℕ}

structure Base (H : HF) (R : System) (r : ℕ) : Prop where
  size : ∀ k, 0 < k → k ≤ r → Sized k (coeff H k) (R k)
  support : ∀ k, 0 < k → k ≤ r → ∀ f ∈ R k, ∀ a : W, k < a.card → f a = 0
  step : ∀ k, 0 < k → k ≤ r → ∀ f ∈ R k, ∀ i, shift i f ∈ through R r

theorem incl (hk : 0 < k) (he : k ≤ r) : hull R k ≤ through R r :=
  Submodule.span_mono (fun _ hf ↦ ⟨k,hk,he,hf⟩)

theorem lowerLayers (h : Layered H r R) : Base H R r := by
  refine ⟨h.size,fun k hk he f hf a ha ↦ h.homogeneous k hk he f hf a ha.ne',?_⟩
  intro k hk he f hf i
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_cases h0 : k = 0
  · subst k
    rw [(h.homogeneous _ hk he _ hf).first]
    exact Submodule.zero_mem _
  exact incl (by omega : 0 < k) (by omega) (h.step k (by omega) he f hf i)

structure Branch (H : HF) (R : System) (r b : ℕ) (p : ℕ → Point) (F : ℕ → Row) : Prop where
  adm : Admissible H
  pos : 0 < r
  count : coeff H (r+1) = b
  small : b ≤ r+1
  base : Base H R r
  line : ∀ i, i < b → point (p i) r ∈ through R r
  step : ∀ i, i < b → ∀ j, shift j (F i) ∈ through R r
  supp : ∀ i, i < b → ∀ a : W, r+1 < a.card → F i a = 0
  free : ∀ k, r < k → k ≤ lastDegree H →
    Full k (fun i : Fin (coeff H k) ↦ tip H p F k i.val)

namespace Branch
variable (h : Branch H R r b p F)
include h

theorem bound (hk : r < k) : coeff H k ≤ b :=
  (tail h.adm (Nat.succ_pos r) (h.count.trans_le h.small) hk).trans h.count.le

theorem prev (hk : r < k) : coeff H (k+1) ≤ coeff H k :=
  down h.adm (by omega) ((h.bound hk).trans (h.small.trans hk))

theorem level (hi : i < b) : r < height H i := le_height (hi.trans_eq h.count.symm)

theorem index (hi : i < b) : i < coeff H (height H i) :=
  Nat.findGreatest_spec (P := fun k ↦ i < coeff H k) (m := r+1)
    (by
      have := h.level hi
      exact Nat.le_trans this (show height H i ≤ _ from Nat.findGreatest_le _))
    (hi.trans_eq h.count.symm)

theorem axis_mem (hk : r ≤ k) (hi : i < coeff H (k+1)) :
    point (p i) k ∈ reads (rays H R r p F) := by
  rcases hk.eq_or_lt with e|e
  · subst k
    have ht : through R r ≤ reads (rays H R r p F) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,he,hg⟩
      exact Fan.earlier hj he (Submodule.subset_span hg)
    exact ht (h.line _ (hi.trans_eq h.count))
  apply read (k := k) (by omega)
  rw [rays,if_neg e.not_ge]
  refine ⟨⟨i,hi.trans_le (h.prev e)⟩,?_⟩
  change tip H p F k i = _
  simp [tip,show k ≠ height H i by have := le_height hi;omega]

theorem valid : Valid H (rays H R r p F) := by
  have hp : through R r ≤ reads (rays H R r p F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,he,hg⟩
    exact Fan.earlier hj he (Submodule.subset_span hg)
  refine ⟨h.adm.wellFormed,?_,?_,?_,?_⟩
  · intro k hk he
    rw [rays]
    split
    · exact h.base.size k hk (by assumption)
    exact ⟨_,rfl,h.free _ (by omega) he⟩
  · intro k hk he
    rw [rays]
    split
    · obtain ⟨u,hu,_⟩ := h.base.size k hk (by assumption)
      rw [← hu]
      exact Set.range_eq_empty_iff.mpr (by rw [beyond he];infer_instance)
    exact Set.range_eq_empty_iff.mpr (by rw [beyond he];infer_instance)
  · intro k hk f hf a ha
    rw [rays] at hf
    split at hf
    · exact h.base.support _ hk (by assumption) _ hf _ ha
    obtain ⟨i,rfl⟩ := hf
    have he := i.isLt.trans_le (h.bound (by omega : r < k))
    simp only [tip,Pi.add_apply,point_support _ _ _ ha.ne']
    split <;> simp [h.supp i he a (by omega)]
  intro k hk f hf j
  rw [rays] at hf
  split at hf
  · exact hp (h.base.step _ hk (by assumption) _ hf _)
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := i.isLt.trans_le (h.bound (by omega : r < k+1))
  have := h.pos
  change shift j (tip H p F (k+1) i) ∈ _
  rw [tip,map_add,point_shift _ (by omega : 0 < k)]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h.axis_mem (by omega) i.isLt)) ?_
  split
  · exact hp (h.step _ he _)
  rw [map_zero];exact Submodule.zero_mem _

theorem terminal (hi : i < b) :
    point (p i) (height H i) + F i ∈ reads (rays H R r p F) := by
  have ht := h.level hi
  apply read (by omega : 0 < height H i)
  rw [rays,if_neg ht.not_ge]
  exact ⟨⟨i,h.index hi⟩,by simp [tip]⟩
end Branch

theorem vary {P : Set (ι → ℂ)} {S : (ι → ℂ) → System}
    {p : (ι → ℂ) → ℕ → Point} {F : (ι → ℂ) → ℕ → Row}
    (hs : ∀ k, 0 < k → k ≤ r → Listable P (coeff H k) (fun x ↦ S x k))
    (hp : ∀ i j, PolyOn id (fun x ↦ p x i j))
    (hf : ∀ i a, PolyOn id (fun x ↦ F x i a)) :
    Vary H P (fun x ↦ rays H (S x) r (p x) (F x)) := by
  intro k hk _
  by_cases he : k ≤ r
  · simp only [rays,if_pos he];exact hs _ hk he
  refine ⟨fun x i ↦ tip H (p x) (F x) k i.val,?_,fun _ _ ↦ (if_neg he).symm⟩
  intro i a
  by_cases hu : k = height H i
  · simp only [tip,if_pos hu,Pi.add_apply]
    exact (point_poly (p := fun x ↦ p x i.val) (hp _) k _).add (hf _ _)
  simp only [tip,if_neg hu,add_zero]
  exact point_poly (p := fun x ↦ p x i.val) (hp _) k _

theorem hit (hk : 0 < k)
    (h : ∀ l, l < b → ∀ t, r < t → F l (pure i t) = 0) (_hi : i < b)
    (hj : j < b) (_hr : r < k) (hl : r < height H i) :
    tip H axis F k j (pure i (height H i)) =
      if k = height H i ∧ i = j then 1 else 0 := by
  rw [tip,Pi.add_apply]
  have hx : (if k = height H j then F j else 0) (pure i (height H i)) = 0 := by
    split
    · exact h _ hj _ (by omega)
    rfl
  rw [hx,add_zero]
  by_cases he : k = height H i
  · rw [← he,point_at _ (pure_card _ _),ev_pure]
    by_cases eq : i = j <;> simp [axis,he,eq,hk.ne']
    omega
  simp [point,atDeg,Ne.symm he,he]

theorem Branch.detect (h : Branch H R r b axis F)
    (hg : g ∈ reads (rays H R r axis F))
    (hp : ∀ i, i < b → ∀ j, j < b → ∀ k, r < k → F i (pure j k) = 0)
    {w : W} (hw : r < w.card) (hv : ∀ i, i < b → ev (axis i) w = 0) :
    g w = ∑ j : Fin b, g (pure j.val (height H j.val)) * F j.val w := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hg
    rw [rays] at hk
    split at hk
    · rename_i he
      have ha := h.base.support _ (by omega) he g hk
      rw [ha w (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [ha _ (by rw [pure_card];have := h.level i.isLt;omega),zero_mul]
    obtain ⟨i,rfl⟩ := hk
    have he := i.isLt.trans_le (h.bound (by omega : r < k+1))
    let j : Fin b := ⟨i.val,he⟩
    dsimp only [j]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [hit (Nat.succ_pos k) (fun l hl ↦ hp l hl i he) he he (by omega) (h.level he)]
      simp [j,tip,point,atDeg,hv _ he]
      split <;> simp
    intro l _ hn
    rw [hit (Nat.succ_pos k) (fun t ht ↦ hp t ht l l.isLt) l.isLt he (by omega)
      (h.level l.isLt),if_neg (fun e ↦ hn (Fin.ext e.2)),zero_mul]
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy,add_mul,Finset.sum_add_distrib]
  | smul c _ _ hx => simp [hx,Finset.mul_sum,mul_assoc]
end HilbertModality.Rows.Tangent
