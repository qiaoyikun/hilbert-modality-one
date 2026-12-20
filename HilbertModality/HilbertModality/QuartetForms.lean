import HilbertModality.QuartetSquare

/-! The terminal pair of symmetric forms and the mixed coefficients. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n : ℕ}
local notation (name := phiQCore) "φ" => algebraMap ℂ A.carrier

/-- The two coordinates in the last power of the maximal ideal. -/
def top (s : Bool) (n : ℕ) (x y : A.carrier) :=
  if s then y^(n+3) else x^(n+2)*y

def out (X R : A.carrier) (a b : ℂ) := φ a*X + φ b*R

/-- The mixed coefficients modulo changes of lift of a transverse generator. -/
def Mixed (s : Bool) (x y z X R : A.carrier) (d i : ℂ) : Prop :=
  ∃ r t : ℂ, x*z = out X R r (if s then i else t) ∧
    y*z = out X R d (if s then t else i+r)

structure Frame (A : LocalModel) (s : Bool) (n : ℕ) (x y z w : A.carrier) : Prop where
  gen : Gen A x y z w
  cut : maximal A^(n+3+1) = ⊥
  cond : if s then x*y ∈ maximal A^(n+3) else y^2 ∈ maximal A^3

def Realize (A : LocalModel) (s : Bool) (n : ℕ) (a b c l m h d f i j : ℂ) : Prop :=
  ∃ x y z w, Frame A s n x y z w ∧
    z^2 = out (x^(n+3)) (top s n x y) a l ∧
    z*w = out (x^(n+3)) (top s n x y) b m ∧
    w^2 = out (x^(n+3)) (top s n x y) c h ∧
    Mixed s x y z (x^(n+3)) (top s n x y) d i ∧
    Mixed s x y w (x^(n+3)) (top s n x y) f j

variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten

theorem top_mem (hx : x ∈ maximal A) (hy : y ∈ maximal A) :
    top s n x y ∈ maximal A^(n+3) := by
  cases s
  · exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (n+2)) hy
  exact Ideal.pow_mem_pow hy _

theorem out_mem (hx : x ∈ maximal A) (hy : y ∈ maximal A) :
    out (x^(n+3)) (top s n x y) a l ∈ maximal A^(n+3) :=
  Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx _))
    (Ideal.mul_mem_left _ _ (top_mem hx hy))

theorem Mixed.mem (hz : Mixed s x y z (x^(n+3)) (top s n x y) d i)
    (hx : x ∈ maximal A) (hy : y ∈ maximal A) :
    x*z ∈ maximal A^(n+3) ∧ y*z ∈ maximal A^(n+3) := by
  obtain ⟨r,t,hx',hy'⟩ := hz
  rw [hx',hy']
  exact ⟨out_mem hx hy,out_mem hx hy⟩

theorem Mixed.add {X R : A.carrier} (hz : Mixed s x y z X R d i)
    (hw : Mixed s x y w X R f j) (u : ℂ) :
    Mixed s x y (z+φ u*w) X R (d+u*f) (i+u*j) := by
  obtain ⟨r,t,hx,hy⟩ := hz
  obtain ⟨p,q,h1,h2⟩ := hw
  refine ⟨r+u*p,t+u*q,?_,?_⟩ <;>
    rw [mul_add,mul_left_comm _ (φ u)] <;> cases s <;>
    simp only [hx,hy,h1,h2,Bool.false_eq_true,if_false,if_true,out,map_add,map_mul] <;> ring

theorem Realize.swap (H : Realize A s n a b c l m h d f i j) :
    Realize A s n c b a h m l f d j i := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  exact ⟨_,_,_,_,⟨g.gen.rev,g.cut,g.cond⟩,h3,(mul_comm _ _).trans h2,h1,h5,h4⟩

theorem Realize.plus (H : Realize A s n a b c l m h d f i j) (u : ℂ) :
    Realize A s n (a+2*u*b+u^2*c) (b+u*c) c (l+2*u*m+u^2*h) (m+u*h) h
      (d+u*f) f (i+u*j) j := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  refine ⟨_,_,_,_,⟨g.gen.plus (φ u),g.cut,g.cond⟩,?_,?_,h3,h4.add h5 u,h5⟩
  · rw [show (z+φ u*w)^2 = z^2+2*φ u*(z*w)+(φ u)^2*w^2 by ring,h1,h2,h3]
    simp only [out,map_add,map_mul,map_ofNat,map_pow]
    ring
  rw [show (z+φ u*w)*w = z*w+φ u*w^2 by ring,h2,h3]
  simp only [out,map_add,map_mul]
  ring

theorem Realize.other (H : Realize A s n a b c l m h d f i j) (u : ℂ) :
    Realize A s n a (b+u*a) (c+2*u*b+u^2*a) l (m+u*l) (h+2*u*m+u^2*l)
      d (f+u*d) i (j+u*i) :=
  (H.swap.plus u).swap

theorem xVan (hn : maximal A^(n+3+1) = ⊥) (hx : x ∈ maximal A) (_hy : y ∈ maximal A)
    (ht : y^2 ∈ maximal A^3) : x^(n+1)*y^2 = 0 := by
  have hm : x^(n+1)*y^2 ∈ maximal A^(n+1+3) := by
    rw [pow_add];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) ht
  rw [show n+1+3=n+3+1 by omega,hn] at hm
  exact hm

theorem flatSpan (g : Gen A x y z w) (hn : maximal A^(n+3+1) = ⊥)
    (dir : Binary.Direction A x) (hz : x*z = 0) (hw : x*w = 0)
    (v) (hv : v ∈ maximal A^(n+3)) :
    ∃ a b : ℂ, v = out (x^(n+3)) (top false n x y) a b := by
  rw [dir.powers (n+2)] at hv
  obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  obtain ⟨a,b,c,d,rfl⟩ := g.write _ hu
  obtain ⟨s,hs⟩ := A.sub_scalar_mem a
  obtain ⟨t,ht⟩ := A.sub_scalar_mem b
  have he := top_zero hn (Ideal.pow_mem_pow g.left _) hs
  have hp := top_zero hn (top_mem (s := false) (n := n) g.left g.mid) ht
  refine ⟨s,t,?_⟩
  simp only [out,top,Bool.false_eq_true,if_false,pow_succ] at he hp ⊢
  linear_combination he + hp + c*x^n*x*hz + d*x^n*x*hw

theorem forkSpan (g : Gen A x y z w) (hn : maximal A^(n+3+1) = ⊥)
    (he : x*y = 0) (dir : Binary.Direction A (x+y)) (hz : (x+y)*z = 0) (hw : (x+y)*w = 0)
    (v) (hv : v ∈ maximal A^(n+3)) :
    ∃ a b : ℂ, v = out (x^(n+3)) (top true n x y) a b := by
  rw [dir.powers (n+2)] at hv
  obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  obtain ⟨a,b,c,d,rfl⟩ := g.write _ hu
  obtain ⟨p,hp⟩ := A.sub_scalar_mem a
  obtain ⟨q,hq⟩ := A.sub_scalar_mem b
  have h1 := top_zero hn (Ideal.pow_mem_pow g.left _) hp
  have h2 := top_zero hn (Ideal.pow_mem_pow g.mid _) hq
  have h3 := cross hz (n+1)
  have h4 := cross hw (n+1)
  refine ⟨p,q,?_⟩
  simp only [out,top,if_true]
  rw [split_power he (n+1)] at h3 h4 ⊢
  rw [pow_succ x (n+2)] at h1 ⊢
  rw [pow_succ y (n+2)] at h2 ⊢
  linear_combination h1 + h2 + a*cross (by rw [mul_comm,he] : y*x = 0) (n+1)
    + b*cross he (n+1) + c*h3 + d*h4

def H (n : ℕ) : HF := [1,4] ++ block 2 (n+2)

theorem start (ha : HasHilbert A (H n)) :
    ∃ s a b c l m h d f i j, Realize A s n a b c l m h d f i j := by
  have hr : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^(n+3+1) = ⊥ := by
    rw [show n+3 = lastDegree (H n) by simp [H,block,lastDegree]]
    exact ha.2.2.1
  have ht : finrank ℂ (powerSpace A (n+3)) = 2 := by
    rw [ha.power_rank]
    change (List.drop (n+3) ([1,4] ++ List.replicate (n+2) 2)).sum = 2
    rw [show n+3 = ([1,4] : HF).length+(n+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨_,_,_,_,g⟩ := generators ha
  obtain ⟨x,y,z,w,g,dir,hz,hw⟩ := pivot g hn hr
  obtain ⟨y,g,hy⟩ := squareCases hn g hz hw dir
  have aux {p q : A.carrier} (hp : p ∈ maximal A) (hq : q ∈ maximal A) (hv : x*q = 0) :
      p*q ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir g.left
      (by rw [pow_two];exact Ideal.mul_mem_mul hp hq) (by linear_combination p*hv)
  have hm := aux g.mid g.right hz
  have hf := aux g.mid g.last hw
  have h1 := aux g.right g.right hz
  have h2 := aux g.right g.last hw
  have h3 := aux g.last g.last hw
  rw [← pow_two] at h1 h3
  suffices ∃ (s : Bool) (p q : A.carrier), Frame A s n p q z w ∧
      p*z ∈ maximal A^(n+3) ∧ q*z ∈ maximal A^(n+3) ∧
      p*w ∈ maximal A^(n+3) ∧ q*w ∈ maximal A^(n+3) ∧
      ∀ v ∈ maximal A^(n+3), ∃ a b : ℂ, v = out (p^(n+3)) (top s n p q) a b by
    obtain ⟨s,p,q,fr,hz1,hz2,hw1,hw2,outp⟩ := this
    obtain ⟨a,l,ha⟩ := outp _ h1
    obtain ⟨b,m,hb⟩ := outp _ h2
    obtain ⟨c,h,hc⟩ := outp _ h3
    have mix {t} (h1 : p*t ∈ maximal A^(n+3)) (h2 : q*t ∈ maximal A^(n+3)) :
        ∃ d i, Mixed s p q t (p^(n+3)) (top s n p q) d i := by
      obtain ⟨r,j,hr⟩ := outp _ h1
      obtain ⟨d,k,hd⟩ := outp _ h2
      cases s
      · exact ⟨d,k-r,r,j,hr,by simpa using hd⟩
      exact ⟨d,j,r,k,hr,hd⟩
    obtain ⟨d,i,hz⟩ := mix hz1 hz2
    obtain ⟨f,j,hw⟩ := mix hw1 hw2
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fr,ha,hb,hc,hz,hw⟩
  rcases hy with hy|hy
  · have hh : Gen A (x+y) x z w := by simpa [add_comm] using (g.swap.add 1)
    have hg := ((hh.swap.scale (Binary.unit_two A)).add (-1)).swap
    rw [show 2*x+ -1*(x+y)=x-y by ring] at hg
    have he : (x+y)*(x-y) = 0 := by linear_combination -hy
    refine ⟨true,x+y,x-y,⟨hg,hn,by simp [he]⟩,?_,?_,?_,?_,?_⟩
    · simpa [add_mul,hz] using hm
    · simpa [sub_mul,hz] using (Submodule.neg_mem _ hm)
    · simpa [add_mul,hw] using hf
    · simpa [sub_mul,hw] using (Submodule.neg_mem _ hf)
    exact forkSpan hg hn he (by
      rw [show x+y+(x-y)=2*x by ring]
      unfold Binary.Direction
      rw [Ideal.span_singleton_mul_left_unit (Binary.unit_two A)]
      exact dir) (by linear_combination 2*hz) (by linear_combination 2*hw)
  exact ⟨false,x,y,⟨g,hn,hy⟩,by simp [hz],hm,by simp [hw],hf,flatSpan g hn dir hz hw⟩
end HilbertModality.Quartet
