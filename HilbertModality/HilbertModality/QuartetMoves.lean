import HilbertModality.QuartetForms

/-! Effects of adding transverse generators and of a binary shear. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n : ℕ}
local notation (name := phiQMoveY) "φ" => algebraMap ℂ A.carrier
variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten

theorem keepY (G : Frame A s n x y z w) (hz : Mixed s x y z (x^(n+3)) (top s n x y) d i)
    (h1 : z^2 = out (x^(n+3)) (top s n x y) a l) (u : ℂ) :
    Frame A s n x (y+φ u*z) z w ∧ top s n x (y+φ u*z) = top s n x y := by
  have hx := G.gen.left
  have hy := G.gen.mid
  have hp := G.gen.right
  have hk := hz.mem hx hy
  have hv : z^2 ∈ maximal A^(n+3) := h1.symm ▸ out_mem hx hy
  refine ⟨⟨G.gen.mix _,G.cut,?_⟩,?_⟩
  · have he := G.cond
    cases s
    · change y^2 ∈ maximal A^3 at he
      change (y+φ u*z)^2 ∈ maximal A^3
      have hl := Ideal.pow_le_pow_right (I := maximal A) (by omega : 3 ≤ n+3)
      rw [show (y+φ u*z)^2=y^2+2*φ u*(y*z)+(φ u)^2*z^2 by ring]
      exact Submodule.add_mem _ (Submodule.add_mem _ he (Ideal.mul_mem_left _ _ (hl hk.2)))
        (Ideal.mul_mem_left _ _ (hl hv))
    change x*(y+φ u*z) ∈ maximal A^(n+3)
    rw [mul_add,mul_left_comm x (φ u)]
    exact Submodule.add_mem _ he (Ideal.mul_mem_left _ _ hk.1)
  cases s
  · have he := top_zero G.cut hk.1 hx
    simp only [top,Bool.false_eq_true,if_false,pow_succ]
    linear_combination φ u*x^n*he
  apply keep_power G.cut hy (Ideal.mul_mem_left _ _ hp)
  · rw [mul_left_comm];exact Ideal.mul_mem_left _ _ hk.2
  rw [mul_pow];exact Ideal.mul_mem_left _ _ hv

theorem Mixed.moveY {X R : A.carrier} (hm : Mixed s x y w X R f j)
    (hzw : z*w = out X R b m) (u : ℂ) :
    Mixed s x (y+φ u*z) w X R (f+u*b) (if s then j else j+u*m) := by
  obtain ⟨r,t,h1,h2⟩ := hm
  refine ⟨r,if s then t+u*m else t,?_,?_⟩
  · cases s <;> exact h1
  rw [add_mul,h2,mul_assoc,hzw]
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true,out,map_add,map_mul] <;> ring

theorem Realize.shift (H : Realize A s n a b c l m h d f i j) (u : ℂ) :
    Realize A s n a b c l m h (d+u*a) (f+u*b)
      (if s then i else i+u*l) (if s then j else j+u*m) := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  obtain ⟨g',he⟩ := keepY g h4 h1 u
  refine ⟨_,_,_,_,g',?_⟩
  rw [he]
  exact ⟨h1,h2,h3,h4.moveY (by rw [← pow_two,h1]) u,h5.moveY h2 u⟩

theorem keepX (G : Frame A s n x y z w) (hz : Mixed s x y z (x^(n+3)) (top s n x y) d i)
    (h1 : z^2 = out (x^(n+3)) (top s n x y) a l) (u : ℂ) :
    Frame A s n (x+φ u*z) y z w ∧ (x+φ u*z)^(n+3) = x^(n+3) ∧
      top s n (x+φ u*z) y = top s n x y := by
  have hx := G.gen.left
  have hy := G.gen.mid
  have hp := Ideal.mul_mem_left _ (φ u) G.gen.right
  have hk := hz.mem hx hy
  have hv : z^2 ∈ maximal A^(n+3) := h1.symm ▸ out_mem hx hy
  have hw : (φ u*z)^2 ∈ maximal A^(n+3) := by
    rw [mul_pow];exact Ideal.mul_mem_left _ _ hv
  refine ⟨⟨(G.gen.flip.add _).flip,G.cut,?_⟩,keep_power G.cut hx hp ?_ hw,?_⟩
  · have he := G.cond
    cases s
    · exact he
    change (x+φ u*z)*y ∈ maximal A^(n+3)
    rw [add_mul,mul_assoc,mul_comm z]
    exact Submodule.add_mem _ he (Ideal.mul_mem_left _ _ hk.2)
  · rw [mul_left_comm];exact Ideal.mul_mem_left _ _ hk.1
  cases s
  · have he := top_zero G.cut (linearize hx hp
      (Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) hw) (n+1)) hy
    change (x+φ u*z)^(n+2)*y = _
    simp only [top,Bool.false_eq_true,if_false,pow_succ,Nat.cast_succ] at he ⊢
    linear_combination he + (n+1+1:A.carrier)*x^n*φ u*top_zero G.cut hk.1 hy
  rfl

theorem Mixed.moveX {X R : A.carrier} (hm : Mixed s x y w X R f j)
    (hzw : z*w = out X R b m) (u : ℂ) :
    Mixed s (x+φ u*z) y w X R f (if s then j+u*m else j-u*b) := by
  obtain ⟨r,t,h1,h2⟩ := hm
  refine ⟨r+u*b,if s then t else t+u*m,?_,?_⟩
  · rw [add_mul,h1,mul_assoc,hzw]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true,out,map_add,map_mul] <;> ring
  cases s <;> simpa using h2

theorem Realize.push (H : Realize A s n a b c l m h d f i j) (u : ℂ) :
    Realize A s n a b c l m h d f
      (if s then i+u*l else i-u*a) (if s then j+u*m else j-u*b) := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  obtain ⟨g',hx,he⟩ := keepX g h4 h1 u
  refine ⟨_,_,_,_,g',?_⟩
  rw [he,hx]
  exact ⟨h1,h2,h3,h4.moveX (by rw [← pow_two,h1]) u,h5.moveX h2 u⟩

theorem Mixed.tilt {X R : A.carrier} (hz : Mixed false x y z X R d i) (u v : ℂ) :
    Mixed false (x+φ u*y) y z (X+φ v*R) R d (i-(v+u)*d) := by
  obtain ⟨r,t,h1,h2⟩ := hz
  refine ⟨r+u*d,t+u*(i+r)-v*(r+u*d),?_,?_⟩
  · rw [add_mul,h1,mul_assoc,h2]
    simp only [Bool.false_eq_true,if_false,out,map_add,map_mul,map_sub]
    ring
  rw [h2]
  simp only [Bool.false_eq_true,if_false,out,map_add,map_mul,map_sub]
  ring

theorem out_tilt {X R : A.carrier} (a l u : ℂ) :
    out (X+φ u*R) R a (l-u*a) = out X R a l := by
  simp only [out,map_sub,map_mul]
  ring

theorem Realize.tilt (H : Realize A false n a b c l m h d f i j) (u : ℂ) :
    Realize A false n a b c (l-(n+3:ℂ)*u*a) (m-(n+3:ℂ)*u*b) (h-(n+3:ℂ)*u*c)
      d f (i-((n+3:ℂ)*u+u)*d) (j-((n+3:ℂ)*u+u)*f) := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,h4,h5⟩ := H
  have ht : y^2 ∈ maximal A^3 := g.cond
  have hy := Ideal.mul_mem_left _ (φ u) g.gen.mid
  have hp : (φ u*y)^2 ∈ maximal A^3 := by
    rw [mul_pow];exact Ideal.mul_mem_left _ _ ht
  have hx : (x+φ u*y)^(n+3) = x^(n+3)+φ ((n+3:ℂ)*u)*top false n x y := by
    have he := linearize g.gen.left hy hp (n+2)
    rw [g.cut,Ideal.mem_bot,sub_eq_zero] at he
    rw [he]
    simp only [map_mul,map_add,map_natCast,map_ofNat,top,Bool.false_eq_true,if_false,
      Nat.cast_add,Nat.cast_ofNat]
    ring
  have hr : top false n (x+φ u*y) y = top false n x y := by
    have hh := top_zero g.cut (linearize g.gen.left hy hp (n+1)) g.gen.mid
    have hv := xVan g.cut g.gen.left g.gen.mid ht
    change (x+φ u*y)^(n+2)*y = x^(n+2)*y
    linear_combination hh + ((↑(n+1):A.carrier)+1)*φ u*hv
  refine ⟨_,_,_,_,⟨g.gen.add (φ u),g.cut,g.cond⟩,?_⟩
  rw [hr,hx,out_tilt,out_tilt,out_tilt]
  exact ⟨h1,h2,h3,h4.tilt _ _,h5.tilt _ _⟩
end HilbertModality.Quartet
