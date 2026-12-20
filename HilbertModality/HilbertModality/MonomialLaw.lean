import HilbertModality.StandardSet
import HilbertModality.LawComparison

/-! Realization by multiplication of a finite order ideal of monomials. -/

noncomputable section
namespace HilbertModality
namespace MonomialLaw

variable {S : Finset (Multiset ℕ)} {H : HF} {d : ℕ}

private def words (S : Finset (Multiset ℕ)) (t : ℕ) :=
  S.filter fun a ↦ t + 1 ≤ a.card

private theorem mem_words {a : Multiset ℕ} {t : ℕ} :
    a ∈ words S t ↔ a ∈ S ∧ t + 1 ≤ a.card :=
  Finset.mem_filter

private def inclusion (S : Finset (Multiset ℕ)) (t : ℕ) (a : words S t) : words S 0 :=
  ⟨a.val, mem_words.mpr ⟨(mem_words.mp a.property).1,
    le_trans (Nat.succ_le_succ (Nat.zero_le t)) (mem_words.mp a.property).2⟩⟩

private theorem degree_pos (a : words S 0) : 1 ≤ a.val.card :=
  (mem_words.mp a.property).2

variable (b : Basis (words S 0) ℂ (Vec d))

private def value (a : Multiset ℕ) : Vec d :=
  if ha : a ∈ words S 0 then b ⟨a, ha⟩ else 0

private theorem value_basis (a : words S 0) : value b a.val = b a := by
  simp [value, a.property]

private def product : Law d :=
  b.constr ℂ (fun a ↦ b.constr ℂ (fun c ↦ value b (a.val + c.val)))

private theorem product_basis (a c : words S 0) :
    product b (b a) (b c) = value b (a.val + c.val) := by
  simp only [product, Basis.constr_basis]

private theorem product_value (hs : StandardSet H S) (a c : Multiset ℕ)
    (ha : 1 ≤ a.card) (hc : 1 ≤ c.card) :
    product b (value b a) (value b c) = value b (a + c) := by
  by_cases ha' : a ∈ words S 0
  · by_cases hc' : c ∈ words S 0
    · rw [show value b a = b ⟨a, ha'⟩ from value_basis b ⟨a, ha'⟩,
          show value b c = b ⟨c, hc'⟩ from value_basis b ⟨c, hc'⟩, product_basis]
    · have hn : a + c ∉ words S 0 := fun h ↦ hc' (mem_words.mpr
        ⟨hs.2.1 c a (by rw [add_comm]; exact (mem_words.mp h).1), hc⟩)
      simp [value, hc', hn]
  · have hn : a + c ∉ words S 0 := fun h ↦ ha' (mem_words.mpr
      ⟨hs.2.1 a c (mem_words.mp h).1, ha⟩)
    simp [value, ha', hn]

private theorem product_comm (u v : Vec d) : product b u v = product b v u := by
  have h : product b = LinearMap.flip (product b) := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change product b (b i) (b j) = product b (b j) (b i)
    rw [product_basis, product_basis, add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

private theorem product_assoc (hs : StandardSet H S) (u v w : Vec d) :
    product b (product b u v) w = product b u (product b v w) := by
  let m := product b
  have h₁ (i j : words S 0) : m (m (b i) (b j)) = (m (b i)).comp (m (b j)) := by
    apply b.ext
    intro k
    change product b (product b (b i) (b j)) (b k) =
      product b (b i) (product b (b j) (b k))
    rw [product_basis, product_basis b j k, ← value_basis b k, ← value_basis b i]
    have hdeg (a c : words S 0) : 1 ≤ (a.val + c.val).card := by
      rw [Multiset.card_add]
      exact le_trans (degree_pos a) (Nat.le_add_right _ _)
    rw [product_value b hs _ _ (hdeg i j) (degree_pos k),
      product_value b hs _ _ (degree_pos i) (hdeg j k), add_assoc]
  have h₂ (i : words S 0) :
      (LinearMap.flip m w).comp (m (b i)) = (m (b i)).comp (LinearMap.flip m w) :=
    b.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : (LinearMap.flip m w).comp (LinearMap.flip m v) = LinearMap.flip m (m v w) :=
    b.ext fun i ↦ DFunLike.congr_fun (h₂ i) v
  exact DFunLike.congr_fun h₃ u

/-- The subspace spanned by the standard words of degree at least t + 1. -/
private def layers (t : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (Set.range (b ∘ inclusion S t))

private theorem value_mem_layers {t : ℕ} (a : Multiset ℕ) (ha : t + 1 ≤ a.card) :
    value b a ∈ layers b t := by
  by_cases hs : a ∈ S
  · let i : words S t := ⟨a, mem_words.mpr ⟨hs, ha⟩⟩
    apply Submodule.subset_span
    exact ⟨i, (value_basis b (inclusion S t i)).symm⟩
  · have hn : a ∉ words S 0 := fun h ↦ hs (mem_words.mp h).1
    simp [value, hn]

private theorem layers_eq (hs : StandardSet H S) (t : ℕ) :
    powerFromOne (product b) t = layers b t := by
  induction t with
  | zero =>
    rw [powerFromOne, layers]
    exact b.span_eq.symm
  | succ t ih =>
    rw [powerFromOne, ih]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, hy, rfl⟩
      have hmul (i : words S 0) :
          layers b t ≤ (layers b (t + 1)).comap (product b (b i)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change product b (b i) (b (inclusion S t j)) ∈ layers b (t + 1)
        rw [product_basis]
        apply value_mem_layers
        change t + 1 + 1 ≤ (i.val + j.val).card
        rw [Multiset.card_add]
        have hi := degree_pos i
        have hj := (mem_words.mp j.property).2
        omega
      have htop : ⊤ ≤ (layers b (t + 1)).comap (LinearMap.flip (product b) y) := by
        rw [← b.span_eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact hmul i hy
      exact htop (Submodule.mem_top (x := x))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hj := (mem_words.mp j.property).2
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp
        (show 0 < j.val.card by omega)
      obtain ⟨c, hc⟩ := Multiset.exists_cons_of_mem ha
      rw [← Multiset.singleton_add] at hc
      have hdeg : t + 1 ≤ c.card := by
        rw [hc, Multiset.card_add, Multiset.card_singleton] at hj
        omega
      apply Submodule.subset_span
      refine ⟨value b {a}, value b c, value_mem_layers b c hdeg, ?_⟩
      rw [product_value b hs _ _ (by simp) (by omega), ← hc]
      exact (value_basis b (inclusion S (t + 1) j)).symm

private theorem rank_layers (t : ℕ) : Module.finrank ℂ (layers b t) = (words S t).card := by
  have hi : Function.Injective (inclusion S t) :=
    fun _ _ he ↦ Subtype.ext (congrArg (fun u : words S 0 ↦ u.val) he)
  rw [layers, finrank_span_eq_card (b.linearIndependent.comp _ hi), Fintype.card_coe]

end MonomialLaw

open MonomialLaw in
/-- Standard monomials model the actual powers of the radical. -/
theorem StandardSet.realizable {H : HF} {S : Finset (Multiset ℕ)}
    (hs : StandardSet H S) (hw : wellFormed H = true) : Realizable H := by
  have hd : Fintype.card (words S 0) = radicalDim H := by
    rw [Fintype.card_coe, words, hs.tail_card]
    simp [radicalDim]
  let e := (Fintype.equivFinOfCardEq hd).symm
  let b : Basis (words S 0) ℂ (Vec (radicalDim H)) :=
    (Pi.basisFun ℂ (Fin (radicalDim H))).reindex e
  have hr (t : ℕ) : Module.finrank ℂ (powerFromOne (product b) t) = (H.drop (t + 1)).sum := by
    rw [layers_eq b hs, rank_layers, words, hs.tail_card]
  apply (realizable_iff_nonempty_X H).mpr
  refine ⟨product b, hw, product_comm b, product_assoc b hs, ?_, fun t _ ↦ hr t⟩
  have hl : H.length ≤ lastDegree H + 1 := by unfold lastDegree; omega
  rw [← Submodule.finrank_eq_zero, hr, List.drop_eq_nil_of_le hl]
  rfl

end HilbertModality
