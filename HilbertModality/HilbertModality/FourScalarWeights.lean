import HilbertModality.FourScalarEquations

/-! Normalize the binary restriction and solve the remaining scalar weights. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {e : ℕ}
local notation (name := phiUFStraight) "φ" => algebraMap ℂ A.carrier
variable {p a c d i j l m r : ℂ}

def Straight (l m r : ℂ) : Prop :=
  ∀ D : ℂ →+ ℂ, ∃ E : ℂ, D l = (E+E)*l ∧ D m = (E+E)*m ∧ D r = (E+E)*r

theorem slope (D : ℂ →+ ℂ) (a : ℂ) : D a/a*a = D a := by
  by_cases h : a = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

theorem Small.shape (h : Small A e p a c l m r) :
    ∃ x y z v w d i j l m r, Reduced A e x y z v w p a c d i j l m r ∧ Straight l m r := by
  have fl {l m r} (h : Small A e p a c l m r) : Small A e p a c r m l := by
    obtain ⟨_,_,_,_,_,_,_,_,H⟩ := h
    exact ⟨_,_,_,_,_,_,_,_,H.rev⟩
  have sh {l m r} (h : Small A e p a c l m r) (t : ℂ) :
      Small A e p a c (l+2*t*m+t^2*r) (m+t*r) r := by
    obtain ⟨_,_,_,_,_,_,_,_,H⟩ := h
    exact ⟨_,_,_,_,_,_,_,_,H.plus t⟩
  rcases tri (Small A e p a c) fl sh ⟨l,m,r,h⟩ with ⟨b,_,H⟩|⟨b,H⟩ <;>
    obtain ⟨_,_,_,_,_,_,_,_,H⟩ := H <;>
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,H,fun D ↦ ⟨D b/b/2,?_⟩⟩ <;>
    simp [show D b/b/2+D b/b/2 = D b/b by ring,slope]

theorem weighted (a c b d : ℂ) (hb : b ≠ 0) (_hd : d ≠ 0)
    (h : ∀ D : ℂ →+ ℂ, Leibniz D → ∀ B : ℂ, D a = b*B*a → D c = d*B*c →
      Lifts A D) : OneDirection A := by
  by_cases ha : a = 0
  · subst a
    apply oneParameter c
    intro D hD hc
    exact h D hD 0 (by simp) (by simp [hc])
  apply Narrow.Drop.joint a c (d*c) (-(b*a))
  intro D hD hh
  refine h D hD (D a/(b*a)) (by field_simp;ring) ?_
  field_simp
  linear_combination -hh

namespace Reduced
variable (h : Reduced A e x y z v w p a c d i j l m r)
include h

theorem slide (t : ℂ) :
    Reduced A e x (y+φ t*z) z v w p a c (d+2*t*i+t^2*l) (i+t*l) (j+t*m) l m r := by
  refine ⟨⟨h.gen.mix (φ t),h.dim,h.cut,h.len,h.xw⟩,h.kind,h.ww,?_,h.xz,h.xv,?_,
    h.zw,h.vw,?_,?_,?_,h.zz,h.zv,h.vv⟩
  · linear_combination h.xy+φ t*h.xz
  · linear_combination h.yw+φ t*h.zw
  · simp only [map_add,map_mul,map_ofNat,map_pow]
    have he := h.yy
    rw [map_mul] at he
    linear_combination he+2*φ t*h.yz+(φ t)^2*h.zz
  · rw [map_add,map_mul];linear_combination h.yz+φ t*h.zz
  rw [map_add,map_mul];linear_combination h.yv+φ t*h.zv

theorem active (hp : p = 1) (hs : Straight l m r) : OneDirection A := by
  subst p
  apply weighted a c 2 3 (by norm_num) (by norm_num)
  intro D hD B ha hc
  obtain ⟨E,hl,hm,hr⟩ := hs D
  exact h.liftSmall hD B E (-B) ((D d-2*B*d)/2) (D i-(B+E)*i) (D j-(B+E)*j)
    (by ring) (by rw [ha];ring) (by rw [hc];ring) (by ring) (by ring) (by ring) hl hm hr

theorem flat (hp : p = 0) (hc : c = 0) (hs : Straight l m r) (hd : d = 0 ∨ i = 0 ∧ j = 0) :
    OneDirection A := by
  subst p c
  rcases hd with hd|⟨hi,hj⟩
  · subst d
    apply weighted i j 1 1 one_ne_zero one_ne_zero
    intro D hD B hi hj
    obtain ⟨E,hl,hm,hr⟩ := hs D
    exact h.liftSmall hD (B-E) E (B-E-D a/a) 0 0 0 (by ring)
      (by rw [sub_sub_cancel,slope]) (by simp) (by simp) (by rw [hi];ring)
      (by rw [hj];ring) hl hm hr
  subst i j
  apply oneParameter d
  intro D hD hd
  obtain ⟨E,hl,hm,hr⟩ := hs D
  exact h.liftSmall hD 0 E (-(D a/a)) 0 0 0 (by ring) (by rw [zero_sub,neg_neg,slope])
    (by simp) (by simp [hd]) (by simp) (by simp) hl hm hr

end Reduced

theorem slide_root (d l : ℂ) (hi : i ≠ 0) : ∃ t : ℂ, d+2*t*i+t^2*l = 0 := by
  by_cases hl : l = 0
  · exact ⟨-d/(2*i),by rw [hl];field_simp;ring⟩
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (i^2-l*d) (by decide : 0 < 2)
  refine ⟨(u-i)/l,?_⟩
  field_simp
  linear_combination l^2*hu

theorem Small.finish (h : Small A e p a c l m r) : OneDirection A := by
  obtain ⟨x,y,z,v,w,d,i,j,l,m,r,h,hs⟩ := h.shape
  rcases h.kind with hp|⟨hp,hc⟩
  · exact h.active hp hs
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · exact h.flat hp hc hs (.inr ⟨hi,hj⟩)
    obtain ⟨t,ht⟩ := slide_root d r hj
    exact (h.rev.slide t).rev.flat hp hc hs (.inl ht)
  obtain ⟨t,ht⟩ := slide_root d l hi
  exact (h.slide t).flat hp hc hs (.inl ht)
end HilbertModality.Quartet.Tail
