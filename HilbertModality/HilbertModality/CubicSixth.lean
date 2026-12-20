import HilbertModality.BinaryColumns
import HilbertModality.SevenFinite

/-! A single parameter in the degree-six exception to F7. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y z : A.carrier} {D : ℂ →+ ℂ} {a b c d : ℂ}
local notation (name := phiBSSix) "φ" => algebraMap ℂ A.carrier

namespace Sixth
open Ternary Middle

theorem size {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y W : R}
    {f g j u v : ℂ}
    (hx : X^7 = 0) (h1 : X^2*Y = ψ a*W)
    (h2 : X*Y^2 = ψ b*W+ψ c*X^5+ψ d*X^6)
    (h3 : Y^3 = ψ f*W+ψ g*X^5+ψ j*X^6)
    (h4 : X*W = ψ u*X^6) (h5 : Y*W = ψ v*X^6) :
    BoundSize ψ {X,Y} 11 := by
  let len : Fin 4 → ℕ := ![7,2,1,1]
  let col : Fin 4 → R := ![1,Y,Y^2,W]
  have hh : Known ψ X len col W := .start 3 (by unfold len;decide)
  have hg : Known ψ X len col (X^5) := .pure 0 rfl (by unfold len;decide)
  have ht : Known ψ X len col (X^6) := .pure 0 rfl (by unfold len;decide)
  refine columns ψ X Y len col (by unfold len;decide) (.start 0 (by unfold len;decide)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^7*1);rw [hx,zero_mul];exact .zero
    · change Known _ _ _ _ (X^2*Y);rw [h1];exact .mul _ hh
    · change Known _ _ _ _ (X^1*Y^2);rw [pow_one,h2]
      exact .add (.add (.mul _ hh) (.mul _ hg)) (.mul _ ht)
    change Known _ _ _ _ (X^1*W);rw [pow_one,h4];exact .mul _ ht
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1)
    rw [mul_one];exact .start 1 (by unfold len;decide)
  · change Known _ _ _ _ (Y*Y)
    rw [← sq];exact .start 2 (by unfold len;decide)
  · change Known _ _ _ _ (Y*Y^2);rw [← pow_succ',h3]
    exact .add (.add (.mul _ hh) (.mul _ hg)) (.mul _ ht)
  change Known _ _ _ _ (Y*W);rw [h5];exact .mul _ ht

theorem fixed (A : LocalModel) (hD : Leibniz D) (ha : D a = 0) :
    twisted A hD a =
      inlHom A.carrier A.carrier (algebraMap ℂ A.carrier a) := by
  change tau A _ (algebraMap ℂ A.carrier (D a)) = _
  rw [ha,map_zero];rfl

theorem lift {f g j u v : ℂ} (h : Gen A x y) (hn : maximal A^7 = ⊥)
    (hd : finrank ℂ A.carrier = 11)
    (h1 : x^2*y = φ a*z)
    (h2 : x*y^2 = φ b*z+φ c*x^5+φ d*x^6)
    (h3 : y^3 = φ f*z+φ g*x^5+φ j*x^6)
    (h4 : x*z = φ u*x^6) (h5 : y*z = φ v*x^6) (hD : Leibniz D)
    (da : D a = 0) (db : D b = 0) (dc : D c = 0) (dd : D d = 0)
    (df : D f = 0) (dg : D g = 0) (dj : D j = 0) (du : D u = 0) (dv : D v = 0) :
    Lifts A D := by
  let ι := inlHom A.carrier A.carrier
  apply binary h hn hd hD 0 0
  change BoundSize _ {ι x,ι y} _
  apply size _ (W := ι z) (a := a) (b := b) (c := c) (d := d) (f := f) (g := g) (j := j)
    (u := u) (v := v)
  all_goals
    simp only [ι,fixed _ hD da,fixed _ hD db,fixed _ hD dc,fixed _ hD dd,
      fixed _ hD df,fixed _ hD dg,fixed _ hD dj,fixed _ hD du,fixed _ hD dv,
      ← map_pow,← map_mul,← map_add,h1,h2,h3,h4,h5,
      (h.vanish (e := 6) hn).1,map_zero]

theorem bit (hD : Leibniz D) (hb : Bit b) : D b = 0 := by
  rcases hb with rfl|rfl
  · exact map_zero _
  exact hD.one

section
variable (hn : maximal A^7 = ⊥) (hd : finrank ℂ A.carrier = 11)
include hn hd

theorem first (h : Seven.R A 6 b c) : OneDirection A := by
  obtain ⟨s,t,u,v,hs,ht,hu,hv,hb,hc⟩ := weights b c (by decide : 3*6 ≠ 5*3)
  obtain ⟨x,y,h,h1,h2⟩ := h.scale hs ht hb hc
  have hz := Seven.times h (e := 6) hn (by decide) h2
  apply oneParameter 0
  intro D hD _
  apply lift h hn hd (z := x*y^2) (a := 0) (b := 1) (c := 0) (d := 0)
    (f := 0) (g := u) (j := v) (u := 0) (v := u) _ _ _ _ _ hD
  all_goals first | exact bit hD hu | exact bit hD hv | try simp [hD.one,h1]
  · exact h2
  · linear_combination y*h1
  linear_combination hz

theorem second (h : Seven.D A 6 d b c) : OneDirection A := by
  have hs : ∃ d b c, Bit b ∧ Bit c ∧ Seven.D A 6 d b c := by
    by_cases hb : b = 0
    · subst b
      obtain ⟨s,t,w,v,hs,ht,_,hv,h1,h2⟩ := weights d c (by decide : 3*5 ≠ 6*2)
      exact ⟨w,0,v,.inl rfl,hv,h.scale (by decide) hs ht h1 (by simp) h2⟩
    obtain ⟨t,u,ht,hu,hb'⟩ := one_weight b (by decide : 2 ≠ 4)
    exact ⟨_,u,0,hu,.inl rfl,(h.clean hn (by decide) hb).scale (w := t^3*d/t^6)
      (by decide) ht ht (by field_simp) hb' (by simp)⟩
  obtain ⟨d,b,c,hb,hc,x,y,h,h1,h2,h3⟩ := hs
  have hz := Seven.times h (e := 6) hn (by decide) h3
  apply oneParameter d
  intro D hD he
  apply lift h hn hd (z := x^2*y) (a := 1) (b := 0) (c := b) (d := c)
    (f := 0) (g := 0) (j := d) (u := 0) (v := b) _ _ _ _ _ hD
  all_goals first | exact bit hD hb | exact bit hD hc | try simp [hD.one,he,h2]
  · exact h3
  · linear_combination h1
  linear_combination hz

end

theorem third (hn : maximal A^7 = ⊥) (hd : finrank ℂ A.carrier = 11)
    (h : Seven.O A 6 a b (a*b) c) : OneDirection A := by
  have hs : ∃ a b c, Bit b ∧ Bit c ∧ Seven.O A 6 a b (a*b) c := by
    by_cases ha : a = 0
    · subst a
      obtain ⟨s,t,u,v,hs,ht,hu,hv,h1,h2⟩ := weights b c (by decide : 4*5 ≠ 6*2)
      exact ⟨0,u,v,hu,hv,h.scale (by decide) hs ht (by simp) h1 (by simp) h2⟩
    by_cases hb : b = 0
    · subst b
      obtain ⟨t,v,ht,hv,hc⟩ := one_weight c (by decide : 2 ≠ 5)
      exact ⟨a,0,v,.inl rfl,hv,h.scale (by decide) ht ht rfl (by simp) (by simp) hc⟩
    obtain ⟨t,u,ht,hu,he⟩ := one_weight b (by decide : 4 ≠ 6)
    refine ⟨a,u,0,hu,.inl rfl,(h.clean hn (by decide) (mul_ne_zero ha hb)).scale
      (by decide) ht ht rfl he ?_ (by simp)⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination a*he
  obtain ⟨a,b,c,hb,hc,x,y,h,h1,h2,h3,h4⟩ := hs
  apply oneParameter a
  intro D hD ha
  have hab : D (a*b) = 0 := by simp [hD a b,ha,bit hD hb]
  apply lift h hn hd (z := y^3) (a := a) (b := 0) (c := a*b) (d := c)
    (f := 1) (g := 0) (j := 0) (u := 0) (v := b) _ _ _ _ _ hD
  all_goals first | exact bit hD hb | exact bit hD hc | try simp [hD.one,ha,hab,h1,h2]
  · rw [map_mul] at h4;exact h4
  linear_combination h3

theorem upper : ModalityAtMost [1,2,3,2,1,1,1] 1 := by
  apply intrinsic
  intro A ha
  have hr : layerRank A 4 = 1 := by rw [ha.2.2.2];rfl
  have h3 : layerRank A 3 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^7 = ⊥ := ha.2.2.1
  have he : maximal A^6 ≠ ⊥ := ha.2.1
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hx⟩ := Quartic.fourth h hn he (by decide)
  have hp := Scalar.principal (d := 3) h.left hn hr hx
  obtain ⟨y,hg,hm⟩ := Scalar.shear (d := 3) h hp
  have h0 : Seven.Frame A 6 x y :=
    ⟨hg,hn,by decide,h3,hr,ha.power_rank 6,hp,hm,hx,he⟩
  have hd : finrank ℂ A.carrier = 11 := ha.finrank_sum
  rcases h0.forms with ⟨_,_,hf⟩|⟨_,_,_,hf⟩|⟨_,_,_,_,rfl,hf⟩
  · exact first hn hd hf
  · exact second hn hd hf
  exact third hn hd hf
end Sixth
end HilbertModality.Binary.Lifting
