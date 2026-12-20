import HilbertModality.TenPower
import HilbertModality.TripleFinite

/-! If w belongs to the socle, retain two harmless corrections to the
products with x during the reduction of the two symmetric forms. -/
noncomputable section
namespace HilbertModality.Ternary.Nine
open Module Middle
variable {A : LocalModel} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier
variable {a b c d l f g j : ℂ}

def Passive (A : LocalModel) (e : ℕ) (a b c d l f g j : ℂ) : Prop :=
  ∃ x y z w, Gen A x y z ∧ maximal A^(e+1) = ⊥ ∧ 3 ≤ e ∧ w ∈ maximal A ∧
    x*w = 0 ∧ y*w = 0 ∧ z*w = 0 ∧
    ∃ r s : ℂ, x*y = algebraMap ℂ A.carrier a*w + algebraMap ℂ A.carrier r*x^e ∧
      x*z = algebraMap ℂ A.carrier b*w + algebraMap ℂ A.carrier s*x^e ∧
      y^2 = algebraMap ℂ A.carrier c*w + algebraMap ℂ A.carrier f*x^e ∧
      y*z = algebraMap ℂ A.carrier d*w + algebraMap ℂ A.carrier g*x^e ∧
      z^2 = algebraMap ℂ A.carrier l*w + algebraMap ℂ A.carrier j*x^e

theorem Passive.flip (H : Passive A e a b c d l f g j) :
    Passive A e b a l d c j g f := by
  obtain ⟨x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  exact ⟨x,z,y,w,h.flip,hn,hl,hw,hx,hz,hy,s,r,h2,h1,h5,by rw [mul_comm,h4],h3⟩

theorem Passive.mix (H : Passive A e a b c d l f g j) (t : ℂ) :
    Passive A e (a+t*b) b (c+2*t*d+t^2*l) (d+t*l) l (f+2*t*g+t^2*j) (g+t*j) j := by
  obtain ⟨x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  refine ⟨_,_,_,w,h.mix (φ t),hn,hl,hw,hx,by linear_combination hy+φ t*hz,hz,
    r+t*s,s,?_,h2,?_,?_,h5⟩
  · simp only [map_add,map_mul]
    linear_combination h1+φ t*h2
  · simp only [map_add,map_mul,map_pow,map_ofNat]
    linear_combination h3+2*φ t*h4+(φ t)^2*h5
  · simp only [map_add,map_mul]
    linear_combination h4+φ t*h5

theorem Passive.rescale (H : Passive A e a b c d l f g j) {u v t : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) :
    Passive A e (u*a/t) (v*b/t) (u^2*c/t) (u*v*d/t) (v^2*l/t) (u^2*f) (u*v*g) (v^2*j) := by
  obtain ⟨x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  have hg := ((h.swap.scale ((isUnit_iff_ne_zero.mpr hu).map φ)).swap.flip.swap.scale
    ((isUnit_iff_ne_zero.mpr hv).map φ)).swap.flip
  have eq (a : ℂ) : φ (a/t)*(φ t*w) = φ a*w := by
    rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ ht]
  refine ⟨_,_,_,φ t*w,hg,hn,hl,Ideal.mul_mem_left _ _ hw,?_,?_,?_,u*r,v*s,?_,?_,?_,?_,?_⟩
  · linear_combination φ t*hx
  · linear_combination φ u*φ t*hy
  · linear_combination φ v*φ t*hz
  · rw [eq,map_mul,map_mul];linear_combination φ u*h1
  · rw [eq,map_mul,map_mul];linear_combination φ v*h2
  · rw [eq];simp only [map_mul,map_pow];linear_combination (φ u)^2*h3
  · rw [eq];simp only [map_mul];linear_combination φ u*φ v*h4
  · rw [eq];simp only [map_mul,map_pow];linear_combination (φ v)^2*h5

theorem Passive.shift (H : Passive A e a b c d l f g j) (t : ℂ) :
    Passive A e a b c d l (f-t*c) (g-t*d) (j-t*l) := by
  obtain ⟨x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  have hm := Ideal.pow_mem_pow h.left e
  have hm' := Ideal.pow_le_self (by omega : e ≠ 0) hm
  refine ⟨x,y,z,w+φ t*x^e,h,hn,hl,Submodule.add_mem _ hw (Ideal.mul_mem_left _ _ hm'),
    ?_,?_,?_,r-t*a,s-t*b,?_,?_,?_,?_,?_⟩
  · linear_combination hx + φ t*Ten.top_zero hn hm h.left
  · linear_combination hy + φ t*Ten.top_zero hn hm h.mid
  · linear_combination hz + φ t*Ten.top_zero hn hm h.right
  · rw [map_sub,map_mul];linear_combination h1
  · rw [map_sub,map_mul];linear_combination h2
  · rw [map_sub,map_mul];linear_combination h3
  · rw [map_sub,map_mul];linear_combination h4
  · rw [map_sub,map_mul];linear_combination h5

theorem Passive.move (H : Passive A e a b c d l f g j) (t : ℂ) :
    Passive A e (a+t*c) (b+t*d) c d l f g j := by
  obtain ⟨x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  have hm := Ideal.pow_mem_pow h.left e
  have hh : x^2*y = 0 := by
    linear_combination x*h1 + φ a*hx + φ r*Ten.top_zero hn hm h.left
  have hi : x*y^2 = 0 := by
    linear_combination x*h3 + φ c*hx + φ f*Ten.top_zero hn hm h.left
  have hj : y^3 = 0 := by
    linear_combination y*h3 + φ c*hy + φ f*Ten.top_zero hn hm h.mid
  have pow (i : ℕ) : (x+φ t*y)^(i+3) = x^(i+3) := by
    induction i with
    | zero => linear_combination 3*φ t*hh + 3*(φ t)^2*hi + (φ t)^3*hj
    | succ i ih =>
      rw [show i+1+3 = i+3+1 by omega,pow_succ,ih,pow_succ x (i+3),mul_add,add_eq_left,
        pow_add x (i+1) 2]
      linear_combination x^(i+1)*φ t*hh
  have he : (x+φ t*y)^e = x^e := by
    simpa only [Nat.sub_add_cancel hl] using pow (e-3)
  refine ⟨_,_,_,w,h.add (φ t),hn,hl,hw,by linear_combination hx+φ t*hy,hy,hz,
    r+t*f,s+t*g,?_,?_,by rw [he,h3],by rw [he,h4],by rw [he,h5]⟩
  · simp only [he,map_add,map_mul];linear_combination h1+φ t*h3
  · simp only [he,map_add,map_mul];linear_combination h2+φ t*h4

-- Triangular congruence for the two transverse forms in the socle case.

def Done (A : LocalModel) (e : ℕ) : Prop :=
  ∃ a b c d l f g j, Bit a ∧ Bit b ∧ Bit c ∧ Bit d ∧ Bit l ∧ Bit f ∧ Bit g ∧ Bit j ∧
    Passive A e a b c d l f g j

theorem quotient_bit (a : ℂ) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ, t ≠ 0 ∧ Bit (a/t^n) := by
  obtain ⟨t,ht,h⟩ := scale_bit a hn
  exact ⟨t⁻¹,inv_ne_zero ht,by simpa [div_eq_mul_inv,mul_comm] using h⟩

theorem null_finish (H : Passive A e a 0 0 0 0 f g j)
    (hf : Bit f) (hg : Bit g) (hj : Bit j) : Done A e := by
  obtain ⟨t,ht,ha⟩ := quotient_bit a (by decide : 0 < 1)
  rw [pow_one] at ha
  exact ⟨_,0,0,0,0,_,_,_,ha,.inl rfl,.inl rfl,.inl rfl,.inl rfl,hf,hg,hj,
    by simpa using H.rescale one_ne_zero one_ne_zero ht⟩

theorem null_second (H : Passive A e a 0 0 0 0 f g j) : Done A e := by
  have diag {a f j} (H : Passive A e a 0 0 0 0 f 0 j) : Done A e := by
    obtain ⟨u,hu,hf⟩ := scale_bit f (by decide : 0 < 2)
    obtain ⟨v,hv,hj⟩ := scale_bit j (by decide : 0 < 2)
    apply null_finish (a := u*a) _ hf (.inl rfl) hj
    simpa using H.rescale hu hv one_ne_zero
  by_cases hj : j = 0
  · subst j
    by_cases hg : g = 0
    · subst g
      exact diag H
    have h := H.mix (-f/(2*g))
    rw [show f+2*(-f/(2*g))*g = 0 by field_simp;ring] at h
    simp only [mul_zero,add_zero] at h
    apply null_finish (a := a) _ (.inl rfl) (.inr rfl) (.inl rfl)
    simpa [inv_mul_cancel₀ hg] using h.rescale one_ne_zero (inv_ne_zero hg) one_ne_zero
  have h := H.mix (-g/j)
  rw [div_mul_cancel₀ _ hj,add_neg_cancel] at h
  simp only [mul_zero,add_zero] at h
  exact diag h

theorem null_first (H : Passive A e a b 0 0 0 f g j) : Done A e := by
  by_cases hb : b = 0
  · subst b
    exact null_second H
  have h := H.mix (-a/b)
  rw [div_mul_cancel₀ _ hb,add_neg_cancel] at h
  simp only [mul_zero,add_zero] at h
  exact null_second h.flip

theorem rank_one (H : Passive A e a b 1 0 0 f g j) : Done A e := by
  have aux {a b f g j} (H : Passive A e a b 1 0 0 f g j) (hb : Bit b)
      (hg : Bit g) (hj : Bit j) : Done A e := by
    refine ⟨0,b,1,0,0,0,g,j,.inl rfl,hb,.inr rfl,.inl rfl,.inl rfl,.inl rfl,hg,hj,?_⟩
    simpa using (H.move (-a)).shift f
  by_cases hj : j = 0
  · subst j
    by_cases hg : g = 0
    · subst g
      obtain ⟨u,hu,hb⟩ := quotient_bit b (by decide : 0 < 2)
      have h := H.rescale hu one_ne_zero (pow_ne_zero 2 hu)
      simp [div_self (pow_ne_zero 2 hu)] at h
      exact aux h hb (.inl rfl) (.inl rfl)
    obtain ⟨u,hu,hb⟩ := quotient_bit (b/g) (by decide : 0 < 3)
    let v := (u*g)⁻¹
    have hv : v ≠ 0 := inv_ne_zero (mul_ne_zero hu hg)
    have h := H.rescale hu hv (pow_ne_zero 2 hu)
    rw [show v*b/u^2 = b/g/u^3 by unfold v;field_simp;left;ring,
      show u*v*g = 1 by unfold v;field_simp] at h
    simp [div_self (pow_ne_zero 2 hu)] at h
    exact aux h hb (.inr rfl) (.inl rfl)
  have h := H.mix (-g/j)
  rw [div_mul_cancel₀ _ hj,add_neg_cancel] at h
  simp only [mul_zero,add_zero] at h
  obtain ⟨v,hv,hj'⟩ := scale_bit j (by decide : 0 < 2)
  obtain ⟨u,hu,hb⟩ := quotient_bit (v*b) (by decide : 0 < 2)
  have hh := h.rescale hu hv (pow_ne_zero 2 hu)
  simp [div_self (pow_ne_zero 2 hu)] at hh
  exact aux hh hb (.inl rfl) hj'

theorem hyperbolic (H : Passive A e a b 0 d 0 f g j) (hd : d ≠ 0) : Done A e := by
  have h := ((H.move (-b/d)).flip.move (-a/d)).flip.shift (g/d)
  simp [div_mul_cancel₀ _ hd] at h
  obtain ⟨u,hu,hf⟩ := scale_bit f (by decide : 0 < 2)
  obtain ⟨v,hv,hj⟩ := scale_bit j (by decide : 0 < 2)
  have he := mul_ne_zero (mul_ne_zero hu hv) hd
  refine ⟨0,0,0,1,0,_,0,_,.inl rfl,.inl rfl,.inl rfl,.inr rfl,.inl rfl,hf,.inl rfl,hj,?_⟩
  simpa [div_self he] using h.rescale hu hv he

-- A transverse quadratic form can be zero, rank one or hyperbolic.

theorem diagonal (H : Passive A e a b c 0 l f g j) (hl : l ≠ 0) : Done A e := by
  by_cases hc : c = 0
  · subst c
    have h := H.flip.rescale one_ne_zero one_ne_zero hl
    simp [div_self hl] at h
    exact rank_one h
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-c/l) (by decide : 0 < 2)
  have ht' : t ≠ 0 := by
    intro h
    exact div_ne_zero (neg_ne_zero.mpr hc) hl (ht.symm.trans (by rw [h];norm_num))
  have he : c+t^2*l = 0 := by rw [ht,div_mul_cancel₀ _ hl,add_neg_cancel]
  have h := H.mix t
  simp only [mul_zero,add_zero,zero_add,he] at h
  have hd := mul_ne_zero ht' hl
  have h' := (h.flip.mix (-l/(2*(t*l)))).flip
  rw [show l + 2*(-l/(2*(t*l)))*(t*l) = 0 by field_simp;ring] at h'
  simp only [mul_zero,add_zero,zero_add] at h'
  exact hyperbolic h' hd

theorem Passive.normal (H : Passive A e a b c d l f g j) : Done A e := by
  have diag {a b c d l f g j} (h : Passive A e a b c d l f g j) (hl : l ≠ 0) :
      Done A e := by
    have hh := h.mix (-d/l)
    rw [div_mul_cancel₀ _ hl,add_neg_cancel] at hh
    exact diagonal hh hl
  by_cases hl : l = 0
  · subst l
    by_cases hc : c = 0
    · subst c
      by_cases hd : d = 0
      · subst d;exact null_first H
      exact hyperbolic H hd
    exact diag H.flip hc
  exact diag H hl

end HilbertModality.Ternary.Nine
