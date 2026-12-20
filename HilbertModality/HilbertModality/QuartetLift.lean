import HilbertModality.QuartetForms

/-! Correction of the two transverse lifts by elements of the penultimate power. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n e : ℕ}
local notation (name := phiQPerturb) "φ" => algebraMap ℂ A.carrier

theorem Gen.perturb (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z w)
    {p : A.carrier} (hp : p ∈ maximal A^2) : Gen A (x+p) y z w := by
  let J := Ideal.span ({x+p,y,z,w} : Set A.carrier)
  have hx : x+p ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  have hz : z ∈ J := Ideal.subset_span (by simp)
  have hw : w ∈ J := Ideal.subset_span (by simp)
  have hl : maximal A ≤ J := by
    rw [← pow_one (maximal A)]
    apply Binary.Scalar.lift_le hn
    rw [pow_one]
    intro v hv
    obtain ⟨r,s,t,u,rfl⟩ := h.write _ hv
    have hm : x ∈ J ⊔ maximal A^2 :=
      Submodule.mem_sup.mpr ⟨x+p,hx,-p,Submodule.neg_mem _ hp,by abel⟩
    have incl : J ≤ J ⊔ maximal A^2 := le_sup_left
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ (incl hy)))
      (Ideal.mul_mem_left _ _ (incl hz))) (Ideal.mul_mem_left _ _ (incl hw))
  refine ⟨Submodule.add_mem _ h.left (Ideal.pow_le_self (by decide : 2 ≠ 0) hp),
    h.mid,h.right,h.last,?_⟩
  intro u hu
  obtain ⟨r,w,hw,rfl⟩ := Ideal.mem_span_insert.mp (hl hu)
  obtain ⟨s,k,hk,rfl⟩ := Ideal.mem_span_insert.mp hw
  obtain ⟨t,l,rfl⟩ := Ideal.mem_span_pair.mp hk
  exact ⟨r,s,t,l,by ring⟩

theorem highZero (hn : maximal A^(n+3+1) = ⊥) (hp : x ∈ maximal A^(n+2))
    (hv : y ∈ maximal A^2) : x*y = 0 := by
  have hm : x*y ∈ maximal A^(n+2+2) := by rw [pow_add];exact Ideal.mul_mem_mul hp hv
  rw [show n+2+2 = n+3+1 by omega,hn] at hm
  exact hm

theorem high2 (hp : x ∈ maximal A^(n+2)) : x ∈ maximal A^2 :=
  Ideal.pow_le_pow_right (by omega : 2 ≤ n+2) hp

theorem highPower (hn : maximal A^(n+3+1) = ⊥) (hx : x ∈ maximal A)
    (hp : y ∈ maximal A^(n+2)) : (x+y)^(n+3) = x^(n+3) := by
  apply Ternary.Ten.keep_power hn hx (Ideal.pow_le_self (by omega : n+2 ≠ 0) hp)
  · rw [mul_comm,pow_succ _ (n+2)]
    exact Ideal.mul_mem_mul hp hx
  rw [pow_two,highZero hn hp (high2 hp)]
  exact Submodule.zero_mem _

variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten

def Quiet (A : LocalModel) (_n : ℕ) (z : A.carrier) : Prop :=
  ∀ v ∈ maximal A^2, v*z = 0

theorem quiet (g : Frame A s n x y z w)
    (hm : Mixed s x y z (x^(n+3)) (top s n x y) d i)
    (h1 : z^2 = out (x^(n+3)) (top s n x y) a l)
    (h2 : z*w = out (x^(n+3)) (top s n x y) b m) : Quiet A n z := by
  have hv := hm.mem g.gen.left g.gen.mid
  have ha : z*z ∈ maximal A^(n+3) := by
    rw [← pow_two,h1];exact out_mem g.gen.left g.gen.mid
  have hb : w*z ∈ maximal A^(n+3) := by
    rw [mul_comm,h2];exact out_mem g.gen.left g.gen.mid
  have h (v) (hv' : v ∈ maximal A) : v*z ∈ maximal A^(n+3) := by
    obtain ⟨r,t,p,q,rfl⟩ := g.gen.write v hv'
    simp only [add_mul,mul_assoc]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Ideal.mul_mem_left _ _ hv.1) (Ideal.mul_mem_left _ _ hv.2))
      (Ideal.mul_mem_left _ _ ha)) (Ideal.mul_mem_left _ _ hb)
  intro v hv'
  rw [pow_two] at hv'
  refine Submodule.mul_induction_on (C := fun a ↦ a*z = 0) hv' ?_ ?_
  · intro p hp q hq
    rw [mul_comm p,mul_assoc,mul_comm q]
    exact top_zero g.cut (h p hp) hq
  intro p q hp hq
  rw [add_mul,hp,hq,add_zero]

theorem Quiet.prod {v t : A.carrier} (hz : Quiet A n z) (hw : Quiet A n w)
    (hn : maximal A^(n+3+1) = ⊥) (hv : v ∈ maximal A^(n+2)) (ht : t ∈ maximal A^(n+2)) :
    (z+v)*(w+t) = z*w := by
  rw [add_mul,mul_add,mul_add,mul_comm z t,hw _ (high2 hv),hz _ (high2 ht),
    highZero hn hv (high2 ht)]
  simp

def XZ (s : Bool) (n : ℕ) (_x y : A.carrier) (i : ℂ) :=
  if s then φ i*y^(n+3) else 0

def YZ (s : Bool) (n : ℕ) (x y : A.carrier) (d i : ℂ) :=
  if s then φ d*x^(n+3) else out (x^(n+3)) (x^(n+2)*y) d i

theorem correct (g : Frame A s n x y z w)
    (hm : Mixed s x y z (x^(n+3)) (top s n x y) d i) :
    ∃ v ∈ maximal A^(n+2),
      x*(z+v) = XZ s n x y i ∧ y*(z+v) = YZ s n x y d i := by
  obtain ⟨r,t,h1,h2⟩ := hm
  have hx := g.gen.left
  have hy := g.gen.mid
  have hh := g.cond
  cases s
  · have hv := xVan g.cut hx hy hh
    refine ⟨-(φ r*x^(n+2)+φ t*(x^(n+1)*y)),Submodule.neg_mem _
      (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx _))
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (n+1)) hy))),?_⟩
    simp only [top,out,XZ,YZ,Bool.false_eq_true,if_false,map_add,pow_succ] at h1 h2 hv ⊢
    exact ⟨by linear_combination h1,by linear_combination h2 - φ t*hv⟩
  have hx' := Ideal.pow_le_self (by omega : n+1 ≠ 0) (Ideal.pow_mem_pow hx _)
  have hy' := Ideal.pow_le_self (by omega : n+1 ≠ 0) (Ideal.pow_mem_pow hy _)
  have h3 := top_zero g.cut (show x*y ∈ maximal A^(n+3) from hh) hx'
  have h4 := top_zero g.cut (show x*y ∈ maximal A^(n+3) from hh) hy'
  refine ⟨-(φ r*x^(n+2)+φ t*y^(n+2)),Submodule.neg_mem _
    (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx _))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hy _))),?_⟩
  simp only [top,out,XZ,YZ,if_true,pow_succ] at h1 h2 h3 h4 ⊢
  exact ⟨by linear_combination h1 - φ t*h4,by linear_combination h2 - φ r*h3⟩

def Clean (A : LocalModel) (s : Bool) (n : ℕ) (x y z w : A.carrier)
    (a b c l m h d f i j : ℂ) : Prop :=
  Frame A s n x y z w ∧
    z^2 = out (x^(n+3)) (top s n x y) a l ∧
    z*w = out (x^(n+3)) (top s n x y) b m ∧
    w^2 = out (x^(n+3)) (top s n x y) c h ∧
    x*z = XZ s n x y i ∧ x*w = XZ s n x y j ∧
    y*z = YZ s n x y d i ∧ y*w = YZ s n x y f j

theorem Quiet.add (hz : Quiet A n z) (hn : maximal A^(n+3+1) = ⊥)
    {v} (hv : v ∈ maximal A^(n+2)) : Quiet A n (z+v) := by
  intro t ht
  rw [mul_add,hz _ ht,mul_comm t,highZero hn hv ht,add_zero]

theorem Realize.clean (H : Realize A s n a b c l m h d f i j) :
    ∃ x y z w, Clean A s n x y z w a b c l m h d f i j ∧ Quiet A n z ∧ Quiet A n w := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  have gr : Frame A s n x y w z := ⟨g.gen.rev,g.cut,g.cond⟩
  obtain ⟨p,hp,hx,hy⟩ := correct g h4
  obtain ⟨q,hq,hx',hy'⟩ := correct gr h5
  have hz := quiet g h4 h1 h2
  have hw := quiet gr h5 h3 ((mul_comm w z).trans h2)
  have gu := (g.gen.flip.swap.perturb g.cut (high2 hp)).swap.flip
  have gv := (gu.rev.flip.swap.perturb g.cut (high2 hq)).swap.flip.rev
  refine ⟨_,_,_,_,⟨⟨gv,g.cut,g.cond⟩,?_,?_,?_,hx,hx',hy,hy'⟩,
    hz.add g.cut hp,hw.add g.cut hq⟩
  · rw [pow_two,hz.prod hz g.cut hp hp,← pow_two,h1]
  · rw [hz.prod hw g.cut hp hq,h2]
  rw [pow_two,hw.prod hw g.cut hq hq,← pow_two,h3]

theorem decompose (g : Gen A x y z w) (hz : Quiet A n z) (hw : Quiet A n w)
    {v} (hv : v ∈ maximal A^(n+3)) :
    ∃ p ∈ maximal A^(n+2), ∃ q ∈ maximal A^(n+2), v = x*p+y*q := by
  rw [pow_succ _ (n+2)] at hv
  refine Submodule.mul_induction_on (C := fun u ↦
    ∃ p ∈ maximal A^(n+2), ∃ q ∈ maximal A^(n+2), u = x*p+y*q) hv ?_ ?_
  · intro u hu t ht
    obtain ⟨r,s,p,q,rfl⟩ := g.write _ ht
    exact ⟨r*u,Ideal.mul_mem_left _ _ hu,s*u,Ideal.mul_mem_left _ _ hu,by
      linear_combination p*hz _ (high2 hu) + q*hw _ (high2 hu)⟩
  rintro _ _ ⟨p,hp,q,hq,rfl⟩ ⟨r,hr,s,hs,rfl⟩
  exact ⟨_,Submodule.add_mem _ hp hr,_,Submodule.add_mem _ hq hs,by ring⟩
end HilbertModality.Quartet
