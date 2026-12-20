import HilbertModality.WeightChange

/-! Compare the coefficients of x^r z and x^(2r) after any isomorphism. -/
noncomputable section
namespace HilbertModality.Binary.Wt
open Module
variable {e b d r : ℕ} {B : Frame e b d} {c c' : ℂ}

theorem invariant (h : Fits e b r) (hc : c ≠ 0) (ho : law B r c' ∈ lawOrbit (law B r c)) :
    c = c' := by
  obtain ⟨g,hg⟩ := ho
  obtain ⟨a,ha,hp⟩ := pure_change h hg
  obtain ⟨z,hz⟩ := mixed_change h hg ha hp
  have hr := h.lo
  have hb := h.mid
  have he := h.end_le
  have h1 := (hp (r-1)).mul hz c' h
  rw [← hg,pm B c h] at h1
  simp only [map_smul,LinearMap.smul_apply,pm B c' h,smul_smul,Nat.add_zero,
    show r-1+1=r by omega] at h1
  have h2 := (hp (2*r-1)).scale c
  rw [show 2*r-1+1=r+r by omega,← two_mul r,smul_smul] at h2
  rw [← two_mul r] at h1
  have h3 := hz.mul hz c' h
  rw [← hg,mm B c h] at h3
  simp only [map_add,map_smul,LinearMap.smul_apply,mm B c' h,smul_smul,Nat.zero_add,
    ← two_mul r] at h3
  have hd := Submodule.sub_mem _ (h1.add h2).2 h3.2
  rw [sub_sub_sub_cancel_left] at hd
  have hm := entry B hd (a := .inr ⟨r,hb⟩) (by simp only [wt,Sum.elim_inr];omega)
  have hl : 2*r-1 < e := by omega
  have hq := entry B hd (a := .inl ⟨2*r-1,hl⟩) (by simp only [wt,Sum.elim_inl];omega)
  rw [show P B (2*r-1) = _ from P_fin B ⟨_,hl⟩,
      show M B r = _ from M_fin B ⟨_,hb⟩] at hm hq
  simp [sub_eq_zero] at hm hq
  have hn : z ≠ 0 := by
    intro hh
    rw [hh,zero_mul,zero_mul] at hq
    exact mul_ne_zero hc (pow_ne_zero _ ha) hq.symm
  have hu := hm.resolve_right hn
  rw [hu,two_mul,pow_add] at hq
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero r ha))
    (hq.symm.trans (mul_comm _ _))

end HilbertModality.Binary.Wt
