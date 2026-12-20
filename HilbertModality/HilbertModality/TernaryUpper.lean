import HilbertModality.PencilLifts
import HilbertModality.PencilDual

/-! The inner lifts, one linear condition on field derivations and all of row G. -/
noncomputable section
namespace HilbertModality.Ternary.Pencil
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {s : ℕ} {D : ℂ →+ ℂ} {a b c d l g : ℂ}
local notation (name := phiUGInnerMove) "φ" => algebraMap ℂ A.carrier

section
open TrivSqZeroExt

theorem in_cube (h : Gen A x y z) (a b c d l : ℂ) :
    cubic φ a b c d x y + φ l*(z*y^2) ∈ maximal A^3 := by
  have hm := Deep.start h.left h.left
  have hn := Deep.start h.mid h.mid
  have hv := Deep.start h.right h.right
  have hD : Leibniz 0 := by intro a b;simp
  exact ((hm.form hn (twisted A hD) a b c d).add
    (Deep.times (twisted A hD l) (hv.mul (hn.pow 2)))).1

set_option maxHeartbeats 700000 in
theorem Inner.move (ha : HasHilbert A Syzygy.H) (h : Inner A a b c d l g)
    (hD : Leibniz D) {s t w u v : ℂ}
    (h₁ : D a = (2*w-3*s)*a) (h₂ : D b = (2*w-2*s-t)*b)
    (h₃ : D c = (2*w-s-2*t)*c) (h₄ : D d = (2*w-3*t)*d)
    (h₅ : D g = (s+w-3*t)*g+u*d) (h₆ : D l = (w-2*t)*l-3*u*c-3*v*d) :
    Lifts A D := by
  obtain ⟨x,y,z,h,hx,hz⟩ := h
  let p := φ (3*g*v-u*l)*y^2
  let q := adjust (A := A) a b c x y
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  have hp : p ∈ maximal A^2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid 2)
  have hq : q ∈ maximal A^2 := adjust_mem h a b c
  have sx : φ s*x+φ u*z+p ∈ maximal A := Submodule.add_mem _
    (Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.left) (Ideal.mul_mem_left _ _ h.right))
    (Ideal.pow_le_self (by decide : 2 ≠ 0) hp)
  have sy : φ t*y+φ v*z ∈ maximal A :=
    Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.mid) (Ideal.mul_mem_left _ _ h.right)
  have sz : φ w*z+φ u*q ∈ maximal A := Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.right)
    (Ideal.mul_mem_left _ _ (Ideal.pow_le_self (by decide : 2 ≠ 0) hq))
  refine lift (a := a) (b := b) (c := c) (d := d) (g := g) (l := l) h ha hD
    sx sy sz (.inl ⟨rfl,rfl⟩) ?_ ?_
  · refine TrivSqZeroExt.ext hx ?_
    simp only [p,q,adjust,twisted,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
      fst_add,fst_mul,fst_pow,snd_add,snd_mul,snd_pow,tau_fst,tau_snd,
      smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,
      h₅,map_add,map_sub,map_mul,map_ofNat]
    unfold cubic at hz
    norm_num
    linear_combination (φ s+φ w)*hx+φ u*hz
  have hyy := vanish hn h.mid (hz.symm ▸ in_cube h a b c d l)
  obtain ⟨hh,hi⟩ := links hn h hx
  have hm : x*y ∈ maximal A^2 := by rw [sq];exact Ideal.mul_mem_mul h.left h.mid
  refine TrivSqZeroExt.ext hz ?_
  simp only [cubic,twisted,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    fst_add,fst_mul,fst_pow,snd_add,snd_mul,snd_pow,tau_fst,tau_snd,
    smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,
    h₁,h₂,h₃,h₄,h₆,map_add,map_sub,map_mul,map_ofNat]
  unfold cubic at hz
  norm_num
  have H := Defect.vanish hn hq (Ideal.pow_mem_pow h.mid 2)
  unfold q adjust at H ⊢
  linear_combination 2*φ w*hz-(5*φ a*φ u+φ b*φ v)*hh-(4*φ b*φ u+2*φ c*φ v)*hi -
    φ l*φ u*H - 2*φ l*φ v*hyy - 3*φ a*Defect.vanish hn hp (Ideal.pow_mem_pow h.left 2) -
    2*φ b*Defect.vanish hn hp hm - φ c*Defect.vanish hn hp (Ideal.pow_mem_pow h.mid 2)

end

abbrev Constraint := (ℂ →+ ℂ) →ₗ[ℂ] ℂ

theorem equation (F : Constraint)
    (h : ∀ D : ℂ →+ ℂ, Leibniz D → F D = 0 → Lifts A D) : OneDirection A := by
  intro D E hD hE
  by_cases hd : F D = 0
  · exact ⟨1,0,.inl one_ne_zero,h _ (hD.linear hE _ _) (by simpa)⟩
  refine ⟨-F E,F D,.inr hd,h _ (hD.linear hE _ _) ?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

def rate (a : ℂ) : Constraint where
  toFun D := D a / a
  map_add' _ _ := add_div _ _ _
  map_smul' _ _ := mul_div_assoc _ _ _

theorem recover (D : ℂ →+ ℂ) (a : ℂ) : rate a D * a = D a := Quartet.Tail.slope _ _

theorem Outer.finish (ha : HasHilbert A Syzygy.H) (h : Outer A a b c d)
    (hc : c = 0 ∨ d = 0) : OneDirection A := by
  let S := rate b-rate a
  let F := if d = 0 then S+rate b-rate c else S+S+rate b-rate d
  apply equation F
  intro D hD hh
  let s := S D
  refine h.move ha hD (s := s) (t := 0) (w := rate b D+2*s) ?_ ?_ ?_ ?_
  · rw [show 0+(rate b D+2*s)-3*s = rate a D by simp [s,S];ring,recover]
  · rw [add_sub_cancel_right,recover]
  · rcases hc with hc|hd
    · simp [hc]
    simp only [F,if_pos hd,LinearMap.sub_apply,LinearMap.add_apply] at hh
    rw [show rate b D+2*s-s-0 = rate c D by unfold s;linear_combination hh,recover]
  by_cases hd : d = 0
  · simp [hd]
  simp only [F,if_neg hd,LinearMap.sub_apply,LinearMap.add_apply] at hh
  rw [show rate b D+2*s-2*0 = rate d D by unfold s;linear_combination hh,recover]

theorem Inner.finish (ha : HasHilbert A Syzygy.H) (h : Inner A a b c d l g)
    (hc : c = 0 ∨ d = 0) : OneDirection A := by
  let F := if d ≠ 0 then (3:ℂ) • rate b - (2:ℂ) • rate a - rate d else
    if c ≠ 0 then rate b + rate b - rate a - rate c else rate g + rate a - rate b - rate l
  apply equation F
  intro D hD hh
  let s := 6*rate b D-5*rate a D-2*rate g D
  let t := rate a D+s-rate b D
  let w := (rate a D+3*s)/2
  have h₁ : D a = (2*w-3*s)*a := by rw [show 2*w-3*s = rate a D by unfold w;ring,recover]
  have h₂ : D b = (2*w-2*s-t)*b := by
    rw [show 2*w-2*s-t = rate b D by unfold w t;ring,recover]
  have h₃ : D c = (2*w-s-2*t)*c := by
    by_cases he : c = 0
    · simp [he]
    have hd := hc.resolve_left he
    simp only [F,hd,ne_eq,not_true_eq_false,if_false,if_pos he,
      LinearMap.sub_apply,LinearMap.add_apply] at hh
    rw [show 2*w-s-2*t = rate c D by unfold w t;linear_combination hh,recover]
  have h₄ : D d = (2*w-3*t)*d := by
    by_cases hd : d = 0
    · simp [hd]
    simp only [F,if_pos hd,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
    rw [show 2*w-3*t = rate d D by unfold w t;linear_combination hh,recover]
  have h₅ : D g = (s+w-3*t)*g := by
    rw [show s+w-3*t = rate g D by unfold w t s;ring,recover]
  let r := (w-2*t)*l-D l
  by_cases hd : d = 0
  · by_cases he : c = 0
    · refine h.move ha hD (u := 0) (v := 0) h₁ h₂ h₃ h₄ (by simpa) ?_
      simp only [F,hd,he,ne_eq,not_true_eq_false,if_false,
        LinearMap.sub_apply,LinearMap.add_apply] at hh
      simp only [show w-2*t = rate l D by unfold w t s;linear_combination hh,recover]
      ring
    refine h.move ha hD (u := r/(3*c)) (v := 0) h₁ h₂ h₃ h₄ (by simpa [hd]) ?_
    unfold r
    field_simp
    ring
  refine h.move ha hD (u := 0) (v := r/(3*d)) h₁ h₂ h₃ h₄ (by simpa) ?_
  unfold r
  field_simp
  ring

theorem upper : ModalityAtMost [1,3,4,5] 1 := by
  apply intrinsic
  intro A ha
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  obtain ⟨x,y,z,h,hx,hy|hz⟩ := Syzygy.initial ha
  · obtain ⟨a,b,c,d,hh⟩ := outer hn (exterior hn h hx hy)
    by_cases hd : d = 0
    · exact hh.finish ha (.inr hd)
    exact (hh.slide (c/(3*d))).finish ha (.inl (by field_simp;ring))
  obtain ⟨a,b,c,d,l,g,hh⟩ := inner hn h hx hz
  by_cases hd : d = 0
  · exact hh.finish ha (.inr hd)
  exact (hh.slide hn (c/(3*d))).finish ha (.inl (by field_simp;ring))

theorem upperRowG {H : HF} (h : rowG H = true) : ModalityAtMost H 1 := by
  simp [rowG] at h
  rcases h with h | h | h | h | h | h | h
  · rw [h]
    cases H.length-3 with
    | zero => exact Net.Extension.short
    | succ s => exact Net.positive s
  · exact h.symm ▸ upper
  · exact h.symm ▸ Hypersurface.three_variables
  · exact h.symm ▸ PlaneCubic.one
  · exact h.symm ▸ PlaneCubic.nine
  · exact h.symm ▸ Pencil4.dualUpper
  exact h.symm ▸ Hypersurface.four_variables
end HilbertModality.Ternary.Pencil
