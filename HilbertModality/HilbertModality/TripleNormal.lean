import HilbertModality.TripleShift
import HilbertModality.TripleReduce
import HilbertModality.TripleWeight

/-! Removing the quadratic coefficients by translations and rescaling. -/
noncomputable section
namespace HilbertModality.Ternary
open Module
variable {A : LocalModel} {e : ℕ} {a u v w : ℂ}

def Normal (A : LocalModel) (e : ℕ) : Prop :=
  ∃ a c u v w, Bit a ∧ Bit c ∧ Bit u ∧ Bit v ∧ Bit w ∧ Has A e a 0 c 0 u v w

private theorem factor (s : ℂ) : ∃ t : ℂ, t ≠ 0 ∧ Bit (t*s) := by
  simpa using scale_bit s (by decide : 0 < 1)

private theorem eliminate (h : Has A e a 0 0 0 u v w) (hw : w ≠ 0) :
    ∃ r, Has A e a 0 0 0 r 0 w := by
  have hg := h.mix (-v/w)
  have h0 : v + -v/w*w = 0 := by rw [div_mul_cancel₀ _ hw,add_neg_cancel]
  simp only [mul_zero,add_zero,h0] at hg
  exact ⟨_,hg⟩

private theorem quadratic (h : Has A e 0 0 0 0 u 0 w) : Normal A e := by
  obtain ⟨t,ht,hu⟩ := scale_bit u (by decide : 0 < 2)
  obtain ⟨l,hl,hw⟩ := scale_bit w (by decide : 0 < 2)
  have hg := ((h.scale ht).flip.scale hl).flip
  simp only [mul_zero] at hg
  exact ⟨_,_,_,_,_,Or.inl rfl,Or.inl rfl,hu,Or.inl rfl,hw,hg⟩

private theorem no_cubic (he : 4 ≤ e) (h : Has A e 0 0 0 0 u v w) : Normal A e := by
  by_cases hw : w = 0
  · subst w
    by_cases hu : u = 0
    · subst u
      obtain ⟨t,ht,hv⟩ := factor v
      have hg := h.weight he ht
      simp only [mul_zero] at hg
      exact ⟨_,_,_,_,_,Or.inl rfl,Or.inl rfl,Or.inl rfl,hv,Or.inl rfl,hg⟩
    obtain ⟨_,hg⟩ := eliminate h.flip hu
    exact quadratic hg
  obtain ⟨_,hg⟩ := eliminate h hw
  exact quadratic hg

private theorem cube (hn : maximal A^(e+1) = ⊥) (he : 4 ≤ e)
    (h : Has A e 1 0 0 0 u v w) : Normal A e := by
  by_cases hw : w = 0
  · subst w
    obtain ⟨t,ht,hv⟩ := factor v
    have hg := (h.shift hn he (-u)).weight he ht
    simp only [mul_one,mul_zero,add_zero,add_neg_cancel] at hg
    exact ⟨_,_,_,_,_,Or.inr rfl,Or.inl rfl,Or.inl rfl,hv,Or.inl rfl,hg⟩
  obtain ⟨r,hr⟩ := eliminate h hw
  obtain ⟨t,ht,hw'⟩ := factor w
  have hg := (hr.shift hn he (-r)).weight he ht
  simp only [mul_one,mul_zero,add_zero,add_neg_cancel] at hg
  exact ⟨_,_,_,_,_,Or.inr rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl,hw',hg⟩

theorem normalize (hn : maximal A^(e+1) = ⊥) (he : 4 ≤ e) (h : Reduced A e) :
    Normal A e := by
  obtain ⟨a,c,u,v,w,ha,hc,h⟩ := h
  rcases hc with rfl|rfl
  · rcases ha with rfl|rfl
    · exact no_cubic he h
    · exact cube hn he h
  have hg := ((h.shift hn he (-w)).flip.shift hn he (-v)).flip
  simp only [mul_one,mul_zero,add_zero,add_neg_cancel] at hg
  obtain ⟨t,ht,hu⟩ := factor (u + -w*a)
  have hh := hg.weight he ht
  simp only [mul_zero] at hh
  exact ⟨_,_,_,_,_,ha,Or.inr rfl,hu,Or.inl rfl,Or.inl rfl,hh⟩

end HilbertModality.Ternary
