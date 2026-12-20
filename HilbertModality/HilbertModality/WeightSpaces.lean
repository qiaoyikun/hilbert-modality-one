import HilbertModality.WeightedLaw

/-! Ordinary and weighted degree filtrations on the radical. -/
noncomputable section
namespace HilbertModality.Binary.Wt
open Module
variable {e b d w n l i j r : ℕ} (B : Frame e b d)

def wt (w : ℕ) : Words e b → ℕ := Sum.elim (fun i ↦ i.val+1) (fun j ↦ j.val+w)
abbrev High (e b w n : ℕ) := {a : Words e b // n ≤ wt w a}
def F (w n : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (Set.range (fun a : High e b w n ↦ B a.val))

theorem basic {a : Words e b} (ha : n ≤ wt w a) : B a ∈ F B w n :=
  Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩

theorem pure_mem (hi : n ≤ i+1) : P B i ∈ F B w n := by
  unfold P
  split
  · exact basic B hi
  · exact Submodule.zero_mem _

theorem mixed_mem (hi : n ≤ i+w) : M B i ∈ F B w n := by
  unfold M
  split
  · exact basic B hi
  · exact Submodule.zero_mem _

theorem anti (hl : l ≤ n) : F B w n ≤ F B w l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact basic B (hl.trans a.property)

theorem first (hw : 1 ≤ w) : F B w 1 = ⊤ := by
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  apply basic
  rcases a with a | a <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] <;> omega

theorem last (hw : b+w ≤ e+1) : F B w (e+1) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  rcases a with a | a <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at ha <;> omega

theorem entry {v : Vec d} (hv : v ∈ F B w n) {a : Words e b} (ha : wt w a < n) :
    B.repr v a = 0 := by
  have hs : v ∈ Submodule.span ℂ (B '' {j | n ≤ wt w j}) := by
    rw [Set.image_eq_range]
    exact hv
  by_contra he
  exact ha.not_ge (B.mem_span_image.mp hs (Finsupp.mem_support_iff.mpr he))

theorem mul (c : ℂ) (h : Fits e b r) (hw : w ≤ r)
    {u v : Vec d} (hu : u ∈ F B w i) (hv : v ∈ F B w j) :
    law B r c u v ∈ F B w (i+j) := by
  suffices hl : Submodule.map₂ (law B r c) (F B w i) (F B w j) ≤ F B w (i+j) from
    hl (Submodule.apply_mem_map₂ _ hu hv)
  rw [F, F, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨⟨a,ha⟩,rfl⟩, _, ⟨⟨b,hb⟩,rfl⟩, rfl⟩
  change law B r c (B a) (B b) ∈ F B w (i+j)
  rw [on_basis]
  have := h.lo
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [wt,Sum.elim_inl,Sum.elim_inr,pair] at ha hb ⊢
  · apply pure_mem;omega
  · apply mixed_mem;omega
  · apply mixed_mem;omega
  · exact Submodule.add_mem _ (mixed_mem B (by omega))
      (Submodule.smul_mem _ _ (pure_mem B (by omega)))

end HilbertModality.Binary.Wt
