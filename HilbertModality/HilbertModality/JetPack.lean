import HilbertModality.JetCoeff

noncomputable section
namespace HilbertModality.Rows.Jets
open TopLayer Lex
variable {H : HF} {R S : System} {B : Model H R} {C : Model H S} {k j i a b : ℕ}

abbrev Pack := ℕ → ℕ → Row

def system (H : HF) (P : Pack) (k : ℕ) : Set Row :=
  Set.range fun j : Fin (coeff H k) ↦ P k j.val

section
variable {P : Pack}

structure PackOK (H : HF) (P : Pack) : Prop where
  adm : Admissible H
  dim : embDim H = 2
  limit : ∀ k, 0 < k → coeff H k ≤ k+1
  bound : ∀ k, 0 < k → ∀ j, j < coeff H k → Bounded 2 (P k j)
  pivot : ∀ k, 0 < k → ∀ j, j < coeff H k → ∀ a b, k ≤ a+b →
    P k j (xy a b) = if k = a+b ∧ j = b then 1 else 0
  empty : ∀ k, 0 < k → ∀ j, j < coeff H k → P k j 0 = 0
  lower : ∀ k, 1 < k → ∀ j, j < coeff H k → ∀ i, P k j {i} = 0
  step : ∀ k, 0 < k → ∀ j, j < coeff H k → ∀ i, i < 2 →
    shift i (P k j) ∈ reads (system H P)

theorem entry {P : Pack} (hj : j < coeff H k) : P k j ∈ system H P k :=
  ⟨⟨j,hj⟩,rfl⟩

theorem listed {P : Pack} (hk : 0 < k) (hj : j < coeff H k) :
    P k j ∈ reads (system H P) := Rows.read hk (entry hj)

theorem vanish {f : Row} (hf : Bounded 2 f) (hi : 2 ≤ i) : shift i f = 0 := by
  funext a
  rw [shift_eval]
  split
  · rfl
  exact hf _ fun h ↦ hi.not_gt (h _ (Multiset.mem_cons_self _ _))

namespace PackOK

variable (h : PackOK H P)
include h
theorem valid : Valid H (system H P) := by
  refine ⟨h.adm.wellFormed,?_,?_,?_,?_⟩
  · intro k hk _
    have ht := h.limit _ hk
    refine ⟨_,rfl,full_pivots (fun j ↦ xy (k-j.val) j.val) ?_ ?_⟩
    · intro j;rw [xy_card];omega
    intro i j
    dsimp only
    rw [h.pivot k hk j j.isLt _ _ (by omega),Nat.sub_add_cancel (by omega)]
    simp [Fin.val_inj,eq_comm]
  · intro k _ he
    exact Set.range_eq_empty_iff.mpr (by rw [beyond he];infer_instance)
  · rintro k hk _ ⟨j,rfl⟩ w hw
    by_cases hh : fits 2 w
    · rw [of_fits hh]
      dsimp only
      rw [h.pivot _ hk _ j.isLt _ _ (by rw [deg];omega),deg,if_neg (by omega)]
    exact h.bound _ hk _ j.isLt _ hh
  rintro k hk _ ⟨j,rfl⟩ i
  by_cases hi : i < 2
  · exact h.step _ hk _ j.isLt _ hi
  rw [vanish (h.bound _ hk _ j.isLt) (by omega : 2 ≤ i)]
  exact Submodule.zero_mem _

end PackOK

end

variable {P Q : Pack}

namespace PackOK
variable (h : PackOK H P)
include h

theorem firstRow (hj : j < coeff H 1) : P 1 j = delta {j} := by
  have h2 : coeff H 1 = 2 := h.dim
  have he : ({j} : W) = xy (1-j) j := by
    have : j < 2 := by omega
    interval_cases j
    · exact x_word.symm
    exact y_word.symm
  funext w
  by_cases h0 : w = 0
  · subst w;rw [h.empty _ (by decide) _ hj];simp [delta]
  have hw := Multiset.card_pos.mpr h0
  by_cases hf : fits 2 w
  · rw [he,of_fits hf,h.pivot _ (by decide) _ hj _ _ (by rw [deg];omega),delta]
    simp only [xy_eq]
    split_ifs <;> first | rfl | omega
  rw [h.bound _ (by decide) _ hj _ hf,delta,if_neg]
  exact fun h' ↦ hf (h' ▸ by simp [fits];omega)

theorem first : system H P 1 = plain (box 2 1) := by
  have h2 : coeff H 1 = 2 := h.dim
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    dsimp only
    rw [h.firstRow i.isLt]
    exact delta_box (by simp) (by simp [fits];omega)
  intro hm
  obtain ⟨a,ha,rfl⟩ := plain_mem hm
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (mem_box.mp ha).1
  have hi := (mem_box.mp ha).2 i (by simp)
  have hj : i < coeff H 1 := by omega
  rw [← h.firstRow hj]
  exact entry hj

theorem letters (B : Model H (system H P)) : B.letters 2 := by
  apply letters_box B h.first
  rintro k hk _ ⟨j,rfl⟩ i _
  exact h.lower _ hk _ j.isLt _

theorem orient (hq : PackOK H Q) (h3 : coeff H 3 ≤ 3)
    (hx : delta (xy 3 0) ∈ reads (system H Q)) {B : Model H (system H P)}
    {C : Model H (system H Q)} (u : Arrow B C) : ∃ α β, Tangent u α β := by
  apply tangent u h.valid (h.letters B) (hq.letters C) h.first hq.first _ hx
  rintro _ ⟨j,rfl⟩
  dsimp only
  rw [h.pivot _ (by decide) _ j.isLt _ _ (by decide),if_neg (by omega)]

end PackOK

theorem classify (P : ℕ → Pack) (h : ∀ s, PackOK H (P s))
    (h3 : coeff H 3 ≤ 3) (hx : ∀ s, delta (xy 3 0) ∈ reads (system H (P s)))
    (he : ∀ s t, ∀ B : Model H (system H (P s)), ∀ C : Model H (system H (P t)),
      ∀ u : Arrow B C, ∀ α β, Tangent u α β → s = t) : ModalityAtLeast H 1 := by
  refine distinguish (fun s ↦ system H (P s)) (fun s ↦ (h s).valid) ?_
  intro s t B C u
  obtain ⟨α,β,ht⟩ := (h s).orient (h t) h3 (hx t) u
  exact he s t B C u α β ht
end HilbertModality.Rows.Jets
