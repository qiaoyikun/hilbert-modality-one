import HilbertModality.NarrowBoundary

/-! The one-dimensional upper bound outside the interval and the exact narrow classification. -/
noncomputable section
namespace HilbertModality.Narrow.Drop
open Module Ternary Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {k b t s r j m : ℕ}
local notation (name := phiUEFinalMixed) "φ" => algebraMap ℂ A.carrier
open TrivSqZeroExt
variable {l : Bool} {a c p q : ℂ}

namespace Mixed
variable (h : Mixed A x y z b t r j l p q)
include h

theorem finish (ht : b < t ∧ 2*b < t+4 ∨ t < b ∧ t ≤ 3) : OneDirection A := by
  have he := h.last
  have hh := h.order
  have hi := h.off
  have hn := h.active
  by_cases hl : l = false ∧ b+2*t = 3*r
  · have hr : t < r := by omega
    apply joint p q (6*q) (1+4*p)
    intro D hD hd
    let g := 2*D p/(1+4*p)
    have hp := h.regular
    have hg : 2*D p = (1+4*p)*g := by unfold g;field_simp
    refine h.regularShort (a := 0) hr.le hD hg (.inr hr) ?_
    rw [hl.1,if_neg Bool.false_ne_true,mul_zero,zero_sub]
    apply mul_left_cancel₀ hp
    linear_combination hd - 3*q*hg
  by_cases hu : l = false ∧ 2*r = t+1
  · exact h.shear hu.1 hu.2
  let w : ℂ := if l then b-(t:ℂ) else b+2*(t:ℂ)-3*r
  have hw : w ≠ 0 := by
    unfold w
    split
    · apply sub_ne_zero.mpr
      exact_mod_cast (show b ≠ t by omega)
    · apply sub_ne_zero.mpr
      have hh : l = false := by simp_all only [Bool.not_eq_true]
      exact_mod_cast (show b+2*t ≠ 3*r from fun he ↦ hl ⟨hh,he⟩)
  apply oneParameter p
  intro D hD hp
  let a := D q/(w*q)
  have hq : D q = w*a*q := by unfold a;field_simp;ring
  by_cases hr : b ≤ r
  · exact h.regularLong (a := a) hr hD hp (by cases l <;> simpa [w] using hq)
  by_cases hr' : t ≤ r
  · refine h.regularShort (a := a) (g := 0) hr' hD (by simp [hp]) (.inl rfl) ?_
    cases l <;> simpa [w] using hq
  have hy : l = true := by
    cases l
    · exact (hu ⟨rfl,by omega⟩).elim
    rfl
  have hq' : D q = (b-(t:ℂ))*a*q := by simpa [w,hy] using hq
  rcases ht with ht|ht
  · exact h.longEdge hy (by omega) ht.1 hD hp hq'
  exact h.shortEdge hy (by omega) ht.1 hD hp hq'
end Mixed

theorem Form.finish (h : Form A x y z b t r m l c p q) (hb : 2 ≤ b) (ht : 2 ≤ t)
    (ho : b < t ∧ 2*b < t+4 ∨ t < b ∧ t ≤ 3) : OneDirection A := by
  by_cases hu : p = 0 ∨ 1+4*p = 0 ∨ b+t < 2*r ∨ c = 0 ∨ q = 0
  · exact h.simple hb hu
  push_neg at hu
  obtain ⟨hp,hi,he,hc,hq⟩ := hu
  have h₁ := h.bit.resolve_left hc
  subst c
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (h.later.resolve_left hp).le
  subst m
  exact (show Mixed A x y z b t r j l p q from
    ⟨h,hb,ht,he,by have := h.later.resolve_left hp;omega,hp,hi,hq⟩).finish ho

theorem outside (hk : 3 ≤ k) (he : ¬exactTwoRange k s = true) :
    ModalityAtMost (narrow k s) 1 := by
  by_cases hs : s = 0
  · by_cases hf : FiniteTemplate (narrow k s)
    · intro hl
      exact ((finiteClassification _ (narrow_admissible hk s)).mpr hf).2
        (modalityAtLeast_mono (by decide) hl)
    rw [hs,show narrow k 0 = [1,3] ++ block 2 (k-1) by simp [narrow,block]] at hf ⊢
    exact (TwoPlateau.ternary (by omega) hf).2.2
  rw [exactTwoRange_iff] at he
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  apply intrinsic
  intro A ha
  obtain ⟨x,y,z,r,m,l,c,p,q,h⟩ := obtain_form (n := n) (s := s) ha (by omega)
  exact h.finish (by omega) (by omega) (by omega)

theorem upperRowE {H : HF} (h : rowE H = true) : ModalityAtMost H 1 := by
  simp only [rowE,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hk,hH⟩,hs⟩ := h
  rw [hH]
  apply outside hk
  rw [exactTwoRange_iff]
  rcases hs with hs|hs
  · omega
  exact fun ht ↦ Bool.false_ne_true (hs.2.symm.trans (exactTwoRange_iff.mpr ht))
end HilbertModality.Narrow.Drop

namespace HilbertModality

theorem exactTwoStatement : ExactTwoStatement := by
  intro k s hk
  change ModalityExactly (narrow k s) 2 ↔ _
  rw [← exactTwoRange_iff]
  exact ⟨fun hm ↦ by_contra fun he ↦ Narrow.Drop.outside hk he hm.1,
    Tower.Interior.exact hk⟩

end HilbertModality
