import HilbertModality.NarrowGenerator

/-! Changes of generators separating the two endpoint products. -/
noncomputable section
namespace HilbertModality.Narrow
open Module Ternary
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation (name := phiNSeries) "φ" => algebraMap ℂ A.carrier

open Binary in
theorem seriesSquare (h : Ternary.Gen A x y z) (hd : Direction A x) (hs : x*z = 0)
    (hz : x^(e+1) = 0) :
    ∃ (r j : ℕ) (u v : A.carrier), IsUnit u ∧ IsUnit v ∧
      u ∈ series A x ∧ v ∈ series A x ∧ 1 ≤ r ∧ 2 ≤ j ∧ y^2 = x^r*u*y + x^j*v := by
  have hx (w) (hw : w ∈ maximal A ^ 2) : ∃ a ∈ maximal A, x*a = w :=
    Ideal.mem_span_singleton_mul.mp (hd.le hw)
  have approx (n : ℕ) (w) (hw : w ∈ maximal A) :
      ∃ p q a, p ∈ series A x ∧ q ∈ series A x ∧ x*w = x*(p*y+q*x+x^n*a) := by
    induction n generalizing w with
    | zero => exact ⟨0,0,w,zero_mem _,zero_mem _,by simp⟩
    | succ n ih =>
      obtain ⟨a,b,f,rfl⟩ := h.write _ hw
      obtain ⟨c,hc⟩ := A.sub_scalar_mem a
      obtain ⟨d,hb⟩ := A.sub_scalar_mem b
      have hm : (a-φ c)*x+(b-φ d)*y ∈ maximal A ^ 2 := by
        rw [pow_two]
        exact Submodule.add_mem _ (Ideal.mul_mem_mul hc h.left) (Ideal.mul_mem_mul hb h.mid)
      obtain ⟨w,hw,he⟩ := hx _ hm
      obtain ⟨p,q,l,hp,hq,hl⟩ := ih w hw
      have lift {v : A.carrier} (hv : v ∈ series A x) (k : ℂ) : φ k + x*v ∈ series A x :=
        add_mem ((series A x).algebraMap_mem k) (mul_mem (series_x A x) hv)
      refine ⟨φ d+x*p,φ c+x*q,l,lift hp d,lift hq c,?_⟩
      rw [hl] at he
      rw [pow_succ]
      linear_combination -x*he + f*hs
  obtain ⟨w,hw,he⟩ := hx (y^2) (by rw [pow_two,pow_two]; exact Ideal.mul_mem_mul h.mid h.mid)
  obtain ⟨p,q,a,hp,hq,ha⟩ := approx (e+1) w hw
  obtain ⟨r,u,hu,hu',rfl⟩ := series_term h.left hz hp
  obtain ⟨j,v,hv,hv',rfl⟩ := series_term h.left hz hq
  exact ⟨r+1,j+2,u,v,hu,hv,hu',hv',by omega,by omega,by rw [← he,ha,hz];simp only [pow_succ];ring⟩

/-- Each product with z is supported on a single endpoint. -/
def Ends (A : LocalModel) (x y z : A.carrier) (b e : ℕ) : Prop :=
  (∃ c : ℂ, y*z = algebraMap ℂ A.carrier c*(x^b*y) ∨ y*z = algebraMap ℂ A.carrier c*x^e) ∧
  (∃ c : ℂ, z^2 = algebraMap ℂ A.carrier c*(x^b*y) ∨ z^2 = algebraMap ℂ A.carrier c*x^e)

theorem move {b t : ℕ} (h : Gen A x y z) (hz : x*z = 0)
    (hn : maximal A^(b+t+1) = ⊥) (hb : 1 ≤ b) (ht : 1 ≤ t) (hy : x^(b+1)*y = 0)
    (a u : ℂ) :
    ∃ Y, Gen A x Y z ∧ x^(b+1)*Y = 0 ∧ Y*z = y*z+φ a*z^2 ∧
      x^b*Y = x^b*y+φ u*x^(b+t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hn' : x^(i+1+(j+1)+1) = 0 := by
    have hp := Ideal.pow_mem_pow h.left (i+1+(j+1)+1)
    rw [hn] at hp
    exact hp
  have hg := (((h.mix (φ a)).swap.add (φ u*x^j)).swap)
  refine ⟨_,hg,?_,?_,?_⟩
  · simp only [pow_add,pow_one] at hy hn' ⊢
    linear_combination hy + φ a*x^i*x*hz + φ u*hn'
  · linear_combination φ u*x^j*hz
  · simp only [pow_add,pow_one]
    linear_combination φ a*x^i*hz

namespace Drop
variable {b t : ℕ}

/-- The two corrections can be placed at opposite ends, allowing zero coefficients. -/
def Cross (A : LocalModel) (x y z : A.carrier) (b e : ℕ) :=
  ∃ (c q : ℂ), (y*z = algebraMap ℂ A.carrier c*(x^b*y) ∧
    z^2 = algebraMap ℂ A.carrier q*x^e) ∨
    (y*z = algebraMap ℂ A.carrier c*x^e ∧ z^2 = algebraMap ℂ A.carrier q*(x^b*y))

theorem opposite (h : Gen A x y z) (hz : x*z = 0)
    (hn : maximal A^(b+t+1) = ⊥) (hb : 1 ≤ b) (ht : 1 ≤ t) (hy : x^(b+1)*y = 0)
    {c d l m : ℂ} (h1 : y*z = φ c*(x^b*y)+φ d*x^(b+t))
    (h2 : z^2 = φ l*(x^b*y)+φ m*x^(b+t)) :
    ∃ Y, Gen A x Y z ∧ x^(b+1)*Y = 0 ∧ Cross A x Y z b (b+t) := by
  by_cases hl : l = 0
  · simp only [hl,map_zero,zero_mul,zero_add] at h2
    by_cases hc : c = 0
    · simp only [hc,map_zero,zero_mul,zero_add] at h1
      by_cases hm : m = 0
      · exact ⟨y,h,hy,d,0,.inr ⟨h1,by simpa [hm] using h2⟩⟩
      obtain ⟨Y,hg,hu,hf,_⟩ := move h hz hn hb ht hy (-(d/m)) 0
      refine ⟨Y,hg,hu,0,m,.inl ⟨?_,h2⟩⟩
      rw [hf,h1,h2,← mul_assoc (φ _) (φ m),← map_mul,neg_mul,div_mul_cancel₀ _ hm,
        map_neg,map_zero,zero_mul,neg_mul,add_neg_cancel]
    obtain ⟨Y,hg,hu,hf,hr⟩ := move h hz hn hb ht hy 0 (d/c)
    refine ⟨Y,hg,hu,c,m,.inl ⟨?_,h2⟩⟩
    rw [hf,map_zero,zero_mul,add_zero,hr,h1,mul_add,← mul_assoc (φ c) (φ (d/c)),
      ← map_mul,mul_div_cancel₀ _ hc]
  obtain ⟨Y,hg,hu,hf,hr⟩ := move h hz hn hb ht hy (-(c/l)) (m/l)
  refine ⟨Y,hg,hu,d+ -(c/l)*m,l,.inr ⟨?_,?_⟩⟩
  · rw [hf,h1,h2,map_add,map_mul]
    have he : φ (-(c/l))*φ l = -φ c := by
      rw [← map_mul,neg_mul,div_mul_cancel₀ _ hl,map_neg]
    linear_combination (x^b*y)*he
  rw [h2,hr,mul_add,← mul_assoc (φ l) (φ (m/l)),← map_mul,mul_div_cancel₀ _ hl]

theorem Cross.ends (h : Cross A x y z b e) : Ends A x y z b e := by
  obtain ⟨c,q,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := h
  · exact ⟨⟨c,.inl h₁⟩, q,.inr h₂⟩
  exact ⟨⟨c,.inr h₁⟩, q,.inl h₂⟩

end Drop

theorem separate {b t : ℕ} (h : Gen A x y z) (hz : x*z = 0)
    (hn : maximal A^(b+t+1) = ⊥) (hb : 1 ≤ b) (ht : 1 ≤ t) (hy : x^(b+1)*y = 0)
    {c d l m : ℂ} (h1 : y*z = φ c*(x^b*y)+φ d*x^(b+t))
    (h2 : z^2 = φ l*(x^b*y)+φ m*x^(b+t)) :
    ∃ Y, Gen A x Y z ∧ x^(b+1)*Y = 0 ∧ Ends A x Y z b (b+t) := by
  obtain ⟨Y,hg,hu,hf⟩ := Drop.opposite h hz hn hb ht hy h1 h2
  exact ⟨Y,hg,hu,hf.ends⟩

theorem scalePoint {v w a t R S : A.carrier} (ha : w = a*v)
    (hs : ∀ p ∈ maximal A, p*v = 0) (hu : IsUnit t) (ht : S = t*R)
    {c : ℂ} (hc : v = φ c*R) : ∃ d : ℂ, w = φ d*S := by
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  obtain ⟨d,hd⟩ := A.sub_scalar_mem (a*u)
  have hh := hs _ hd
  refine ⟨d*c,?_⟩
  rw [ha,map_mul,ht]
  linear_combination t*hh + φ d*t*hc - a*v*hu

theorem scaleEnds {b : ℕ} (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (hh : Ends A x y z b e) {u v : A.carrier} (hu : IsUnit u) (hv : IsUnit v) :
    Ends A (u*x) (v*y) z b e := by
  have aux {w a : A.carrier} (hs : ∀ p ∈ maximal A, p*w = 0)
      (hc : ∃ c : ℂ, w = φ c*(x^b*y) ∨ w = φ c*x^e) :
      ∃ c : ℂ, a*w = φ c*((u*x)^b*(v*y)) ∨ a*w = φ c*(u*x)^e := by
    obtain ⟨c,hc|hc⟩ := hc
    · obtain ⟨j,hj⟩ := scalePoint (a := a) rfl hs ((hu.pow b).mul hv)
        (show (u*x)^b*(v*y) = u^b*v*(x^b*y) by rw [mul_pow];ring) hc
      exact ⟨_,.inl hj⟩
    obtain ⟨j,hj⟩ := scalePoint (a := a) rfl hs (hu.pow e) (mul_pow u x e) hc
    exact ⟨_,.inr hj⟩
  constructor
  · rw [mul_assoc]
    apply aux _ hh.1
    intro p hp
    rw [← mul_assoc]
    exact silent d hz (by rw [pow_two];exact Ideal.mul_mem_mul hp h.mid)
  · rw [← one_mul (z^2)]
    apply aux _ hh.2
    intro p hp
    rw [pow_two,← mul_assoc]
    exact silent d hz (by rw [pow_two];exact Ideal.mul_mem_mul hp h.right)

variable {b r j : ℕ} {u v : A.carrier}

open Binary in
theorem balance (hn : maximal A ^ (e+1) = ⊥)
    (hv : IsUnit v) (hj : j ≠ 2*r) :
    ∃ a : A.carrier, IsUnit a ∧ a^j = (a^r)^2*v := by
  rcases lt_or_gt_of_ne hj with hj | hj
  · obtain ⟨w,hw⟩ := hv.exists_right_inv
    have hw' := isUnit_of_mul_eq_one w v (by rw [mul_comm,hw])
    obtain ⟨a,ha,ha'⟩ := root hn (by omega : 0 < 2*r-j) hw'
    refine ⟨a,ha,?_⟩
    rw [← pow_mul,show r*2 = j+(2*r-j) by omega,pow_add,ha',mul_assoc,mul_comm w v,hw,mul_one]
  · obtain ⟨a,ha,ha'⟩ := root hn (by omega : 0 < j-2*r) hv
    refine ⟨a,ha,?_⟩
    calc a^j = a^(r*2+(j-2*r)) := by congr 1; omega
         _ = _ := by rw [pow_add,pow_mul,ha']

theorem adjust (hn : maximal A ^ (e+1) = ⊥) (hu : IsUnit u) (hv : IsUnit v) (c : ℂ)
    (he : y^2 = x^r*u*y + x^j*v + c • (x^(2*r)*u^2)) (hj : j ≠ 2*r) :
    ∃ a w : A.carrier, IsUnit a ∧ IsUnit w ∧
      (w*y)^2 = (a*x)^r*(w*y)+(a*x)^j+c • (a*x)^(2*r) := by
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  have hw' := isUnit_of_mul_eq_one w u (by rw [mul_comm,hw])
  obtain ⟨a,ha,hc⟩ := balance hn ((hw'.pow 2).mul hv) hj
  refine ⟨_,_,ha,(ha.pow r).mul hw',?_⟩
  rw [mul_pow _ y,he,mul_pow a x r,mul_pow a x j,hc,mul_pow a x (2*r),
    Algebra.smul_def,Algebra.smul_def,show 2*r = r*2 by omega,pow_mul a]
  have hw2 : u^2*w^2 = 1 := by rw [← mul_pow,hw,one_pow]
  linear_combination (a^r)^2*w*x^r*y*hw + (a^r)^2*φ c*x^(r*2)*hw2

theorem normalize (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (hn : maximal A^(e+1) = ⊥) (hy : x^(b+1)*y = 0) (hh : Ends A x y z b e) :
    ∃ (X Y : A.carrier) (r j i : ℕ) (c : ℂ), Gen A X Y z ∧ X*z = 0 ∧ X^(b+1)*Y = 0 ∧
      Ends A X Y z b e ∧ Y^2 = X^r*Y + X^(j+1) + c • X^(i+1) := by
  have hx : x^(e+1) = 0 := by
    have hp := Ideal.pow_mem_pow h.left (e+1)
    rw [hn] at hp
    exact hp
  obtain ⟨r,j,u,v,hu,hv,hu',hv',hr,hj,he⟩ := seriesSquare h d hz hx
  have haux (m : ℕ) (c : ℂ) (hm : 1 ≤ m) (hnm : m ≠ 2*r)
      {w} (hw : IsUnit w) (hq : y^2 = x^r*u*y + x^m*w + c • (x^(2*r)*u^2)) :
    ∃ (X Y : A.carrier) (r j i : ℕ) (c : ℂ), Gen A X Y z ∧ X*z = 0 ∧ X^(b+1)*Y = 0 ∧
      Ends A X Y z b e ∧ Y^2 = X^r*Y + X^(j+1) + c • X^(i+1) := by
    obtain ⟨a,t,ha,ht,hq'⟩ := adjust hn hu hw c hq hnm
    refine ⟨_,_,r,m-1,2*r-1,c,((h.scale ha).swap.scale ht).swap,?_,?_,
      scaleEnds h d hz hh ha ht,?_⟩
    · rw [mul_assoc,hz,mul_zero]
    · rw [mul_pow,mul_mul_mul_comm,hy,mul_zero]
    rw [show m-1+1=m by omega,show 2*r-1+1=2*r by omega,hq']
  by_cases heq : j = 2*r
  · obtain ⟨c,i,w,hi,hw,hw'⟩ := Binary.split_ratio h.left hx hu hu' hv'
    have hq : y^2 = x^r*u*y + x^(j+i)*w + c • (x^(2*r)*u^2) := by
      rw [he,hw',pow_add,heq,Algebra.smul_def]
      ring
    exact haux (j+i) c (by omega) (by omega) hw hq
  exact haux j 0 (by omega) heq hv (by simpa using he)
end HilbertModality.Narrow
