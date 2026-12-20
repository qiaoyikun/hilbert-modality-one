import HilbertModality.QuartetLift

/-! Restoring the binary relations after reducing the terminal data. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n : ℕ}
local notation (name := phiQRestore) "φ" => algebraMap ℂ A.carrier
variable {a b c l m h d f i j : ℂ}
open Ternary.Ten

def Ready (A : LocalModel) (s : Bool) (n r : ℕ) (u a b c l m h d f i j : ℂ) : Prop :=
  ∃ x y z w, Clean A s n x y z w a b c l m h d f i j ∧
    if s then x*y = 0 else y^2 = u • x^(r+1)

theorem restoreSplit (H : Realize A true n a b c l m h d f i j) (u : ℂ) :
    Ready A true n 0 u a b c l m h d f i j := by
  obtain ⟨x,y,z,w,⟨g,h1,h2,h3,h4,h5,h6,h7⟩,hz,hw⟩ := H.clean
  obtain ⟨p,hp,q,hq,he⟩ := decompose g.gen hz hw
    (show x*y ∈ maximal A^(n+3) from g.cond)
  have hx := highPower g.cut g.gen.left (Submodule.neg_mem _ hq)
  have hy := highPower g.cut g.gen.mid (Submodule.neg_mem _ hp)
  have gx := g.gen.perturb g.cut (Submodule.neg_mem _ (high2 hq))
  have gy := (gx.swap.perturb g.cut (Submodule.neg_mem _ (high2 hp))).swap
  have h0 : (x+ -q)*(y+ -p) = 0 := by
    linear_combination he + highZero g.cut hq (high2 hp)
  refine ⟨_,_,_,_,⟨⟨gy,g.cut,by simp [h0]⟩,?_⟩,h0⟩
  simp only [top,XZ,YZ,if_true,add_mul,neg_mul,hx,hy,hz _ (high2 hp),hz _ (high2 hq),
    hw _ (high2 hp),hw _ (high2 hq),neg_zero,add_zero] at h1 h2 h3 h4 h5 h6 h7 ⊢
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

theorem flatDir (H : Clean A false n x y z w a b c l m h d f i j) :
    Binary.Direction A x := by
  obtain ⟨g,h1,h2,h3,h4,h5,h6,h7⟩ := H
  let J := Ideal.span {x} * maximal A
  have hl : maximal A^2 ≤ J ⊔ maximal A^3 := by
    have gen := g.gen
    have hq {u v : ℂ} : out (x^(n+3)) (top false n x y) u v ∈ maximal A^3 :=
      Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) (out_mem gen.left gen.mid)
    have hz : z^2 ∈ maximal A^3 := h1.symm ▸ hq
    have hm : z*w ∈ maximal A^3 := h2.symm ▸ hq
    have hw : w^2 ∈ maximal A^3 := h3.symm ▸ hq
    have hu : y*z ∈ maximal A^3 := by rw [h6];exact hq
    have hv : y*w ∈ maximal A^3 := by rw [h7];exact hq
    have hy : y^2 ∈ maximal A^3 := g.cond
    apply bySquares
    intro p hp
    obtain ⟨r,s,t,u,rfl⟩ := gen.write _ hp
    have half : s*y+t*z+u*w ∈ maximal A := Submodule.add_mem _
      (Submodule.add_mem _ (Ideal.mul_mem_left _ _ gen.mid) (Ideal.mul_mem_left _ _ gen.right))
      (Ideal.mul_mem_left _ _ gen.last)
    refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton_mul.mpr
      ⟨r^2*x+2*r*(s*y+t*z+u*w),Submodule.add_mem _ (Ideal.mul_mem_left _ _ gen.left)
        (Ideal.mul_mem_left _ _ half),rfl⟩,_,Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ (s^2) hy)
        (Ideal.mul_mem_left _ (t^2) hz)) (Ideal.mul_mem_left _ (u^2) hw))
      (Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ (2*s*t) hu)
        (Ideal.mul_mem_left _ (2*s*u) hv)) (Ideal.mul_mem_left _ (2*t*u) hm)),?_⟩
    ring
  refine le_antisymm (Binary.Scalar.lift_le g.cut 2 J hl) ?_
  rw [pow_two]
  exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr g.gen.left)) le_rfl

theorem restoreFlat (H : Realize A false n a b c l m h d f i j) :
    ∃ r u, r ≤ n+3 ∧ Ready A false n r u a b c l m h d f i j := by
  obtain ⟨x,y,z,w,hc,hz,hw⟩ := H.clean
  have dir := flatDir hc
  obtain ⟨g,h1,h2,h3,h4,h5,h6,h7⟩ := hc
  change x*z = 0 at h4
  change x*w = 0 at h5
  obtain ⟨v,p,t,hg,hl,hp,hs,ht,hm⟩ := highSquare g.cut g.gen h4 h5
    (by omega : 3 ≤ n+3) dir g.cond
  let Y := φ t⁻¹*v
  have hu := (isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map φ
  have hy : Y-y ∈ maximal A^2 := by
    have hh := Ideal.mul_mem_left _ (φ t⁻¹) hm
    rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at hh
    exact hh
  have he : x^(n+2)*Y = x^(n+2)*y := by
    have hh := highZero g.cut (Ideal.pow_mem_pow g.gen.left _) hy
    rwa [mul_sub,sub_eq_zero] at hh
  have hq : Y^2 = (t⁻¹)^2 • x^p := by
    unfold Y
    rw [mul_pow,hs,Algebra.smul_def,map_pow]
  have hyy : Y^2 ∈ maximal A^3 := by
    rw [hq,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hl (Ideal.pow_mem_pow g.gen.left p))
  have hv := hz _ hy
  have ht' := hw _ hy
  rw [sub_mul,sub_eq_zero] at hv ht'
  refine ⟨p-1,(t⁻¹)^2,by omega,x,Y,z,w,
    ⟨⟨(hg.swap.scale hu).swap,g.cut,hyy⟩,?_⟩,?_⟩
  · simp only [top,XZ,YZ,Bool.false_eq_true,if_false,he,hv,ht'] at h1 h2 h3 h6 h7 ⊢
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩
  rw [show p-1+1=p by omega]
  exact hq
end HilbertModality.Quartet
