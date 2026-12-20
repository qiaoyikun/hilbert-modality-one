import HilbertModality.NetReduction
import HilbertModality.CubicHyperplane

/-! Put the cubic in a one-parameter family before fixing its first axis. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e s n : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGKnown) "φ" => algebraMap ℂ A.carrier

namespace Short
open Conics Quartet.Tail
variable {L : A.carrier →ₗ[ℂ] ℂ} {t a b : ℂ} {U : A.carrier → Prop}

def Known (t a : ℂ) := ∀ D : ℂ →+ ℂ, Leibniz D → D t = 0 → D a = 0

theorem Known.add (ha : Known t a) (hb : Known t b) : Known t (a+b) :=
  fun D hD ht ↦ by rw [map_add,ha D hD ht,hb D hD ht,zero_add]

theorem Known.mul (ha : Known t a) (hb : Known t b) : Known t (a*b) :=
  fun D hD ht ↦ by rw [hD _ _,ha D hD ht,hb D hD ht];ring

theorem Known.neg (ha : Known t a) : Known t (-a) :=
  fun D hD ht ↦ by rw [map_neg,ha D hD ht,neg_zero]

theorem Known.div (ha : Known t a) (hb : Known t b) (hn : b ≠ 0) : Known t (a/b) := by
  intro D hD ht
  have hh := hD (a/b) b
  rw [div_mul_cancel₀ _ hn,ha D hD ht,hb D hD ht,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right hn

theorem known_rep (i : PlaneCubic.Index) (t : ℂ) (s : V)
    (h : ∀ D : ℂ →+ ℂ, Leibniz D → D t = 0 → Fixed D s) :
    Known t (PlaneCubic.rep i t s) := by
  intro D hD ht
  have hb (b) : D (bit b) = 0 := by cases b <;> simp [bit,hD.one]
  have hc (a) : D (Pencil4.co a t) = 0 := by cases a <;> simp [Pencil4.co,hb,ht]
  have he := h D hD ht
  simp [PlaneCubic.rep,PlaneCubic.cubic,pow_succ,hD _ _,hc,he.1,he.2.1,he.2.2,hD.one]

structure Good (A : LocalModel) (t : ℂ) (L : A.carrier →ₗ[ℂ] ℂ) (U : A.carrier → Prop) : Prop where
  inject : ∀ x ∈ maximal A^3, L x = 0 → x = 0
  add : ∀ {x y}, U x → U y → U (x+y)
  mul : ∀ {x c}, Known t c → U x → U (algebraMap ℂ A.carrier c*x)
  cube : ∀ {x}, U x → Known t (L (x^3))

theorem change (h : Gen A y z v) (g : V ≃ₗ[ℂ] V) :
    Gen A (combine y z v (g (axis 0))) (combine y z v (g (axis 1)))
      (combine y z v (g (axis 2))) := by
  let M := (combine (A := A) y z v).comp g.toLinearMap
  have mem (i) : M (axis i) ∈ maximal A :=
    Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.left)
      (Ideal.mul_mem_left _ _ h.mid)) (Ideal.mul_mem_left _ _ h.right)
  refine ⟨mem _,mem _,mem _,?_⟩
  have dec (s : V) : ∃ b c d, b*M (axis 0)+c*M (axis 1)+d*M (axis 2) = combine y z v s := by
    obtain ⟨u,rfl⟩ := g.surjective s
    refine ⟨φ u.1,φ u.2.1,φ u.2.2,?_⟩
    simpa only [Algebra.smul_def] using (expandLin M u).symm
  obtain ⟨p,q,r,h₁⟩ := dec (1,0,0)
  obtain ⟨a,b,c,h₂⟩ := dec (0,1,0)
  obtain ⟨l,m,t,h₃⟩ := dec (0,0,1)
  simp only [show combine y z v (1,0,0) = y by simp [combine]] at h₁
  simp only [show combine y z v (0,1,0) = z by simp [combine]] at h₂
  simp only [show combine y z v (0,0,1) = v by simp [combine]] at h₃
  intro u hu
  obtain ⟨j,k,o,rfl⟩ := h.write _ hu
  refine ⟨j*p+k*a+o*l,j*q+k*b+o*m,j*r+k*c+o*t,?_⟩
  change _*M (axis 0)+_*M (axis 1)+_*M (axis 2) = _
  linear_combination j*h₁ + k*h₂ + o*h₃

theorem good (hi : Info A 3) (g : Gen A y z v) :
    ∃ t L U x y z, Good A t L U ∧ Gen A x y z ∧ U x ∧ U y ∧ U z := by
  let e : powerSpace A 3 ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _
    (hi.last.trans (finrank_self ℂ).symm)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend e.toLinearMap
  let f := (combine (A := A) y z v).comp coords.toLinearMap
  obtain ⟨i,t,H,hH⟩ := PlaneCubic.classify (PlaneCubic.symmetric f L)
  let G := (coords.symm.trans H).trans coords
  let M := (combine (A := A) y z v).comp G.toLinearMap
  let U (x : A.carrier) := ∃ s, M s = x ∧ ∀ D : ℂ →+ ℂ, Leibniz D → D t = 0 → Fixed D s
  have axisU (i : Fin 3) : U (M (axis i)) := ⟨_,rfl,fun _ hD _ ↦ fixed_axis hD i⟩
  refine ⟨t,L,U,_,_,_,⟨?_,?_,?_,?_⟩,change g G,axisU _,axisU _,axisU _⟩
  · intro x hx hv
    let w : powerSpace A 3 := ⟨x,hx⟩
    have hw : e w = 0 := (DFunLike.congr_fun hL w).symm.trans hv
    exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp hw)
  · rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a+b,map_add _ _ _,fun D hD ht ↦ (ha D hD ht).add (hb D hD ht)⟩
  · rintro _ c hc ⟨a,rfl,ha⟩
    refine ⟨c • a,by rw [map_smul,Algebra.smul_def],?_⟩
    intro D hD ht
    have hu := ha D hD ht
    simp [Fixed,smul_eq_mul,hD _ _,hc D hD ht,hu.1,hu.2.1,hu.2.2]
  rintro _ ⟨s,rfl,hs⟩
  have he := hH (coords.symm s)
  rw [PlaneCubic.symmetric_diag,coords.apply_symm_apply] at he
  change Known t (L (f (H (coords.symm s))^3))
  rw [he]
  exact known_rep i t s hs

namespace Good
variable (h : Good A t L U)
include h

theorem pivot (hi : Info A 3) (g : Gen A x y z) (hx : U x) (hy : U y) (hz : U z) :
    ∃ x y z, Gen A x y z ∧ U x ∧ U y ∧ U z ∧ x^3 ≠ 0 := by
  by_contra! ho
  have cross {x y z} (g : Gen A x y z) (hx : U x) (hy : U y) (hz : U z) :
      x^2*y = 0 := by
    have ha := ho _ _ _ (g.add 1) (by simpa using h.add hx hy) hy hz
    have hb := ho _ _ _ (g.add (-1))
      (by simpa using h.add hx (h.mul (Known.neg (a := 1) (fun _ hD _ ↦ hD.one)) hy)) hy hz
    rw [← Ideal.mem_bot]
    apply Binary.Scalar.mixed_cube_mem <;> rw [Ideal.mem_bot]
    · simpa using ha
    · simpa [sub_eq_add_neg] using hb
    · exact ho _ _ _ g.swap hy hx hz
  have h₁ := cross g.flip hx hz hy
  have h₂ := cross g.swap.flip hy hz hx
  have he : x*y*z = 0 := by
    have hc := cross (g.add 1).flip (by simpa using h.add hx hy) hz hy
    apply (Binary.unit_two A).mul_right_eq_zero.mp
    linear_combination hc-h₁-h₂
  apply hi.nz
  apply bot_unique
  apply triple_le g
  · exact ho _ _ _ g hx hy hz
  · exact cross g hx hy hz
  · exact h₁
  · exact ho _ _ _ g.swap hy hx hz
  · exact h₂
  · rw [mul_comm];exact cross g.flip.swap.flip hz hy hx
  · exact ho _ _ _ g.flip.swap hz hx hy
  · rw [mul_comm];exact cross g.swap hy hx hz
  · exact he
  rw [mul_comm];exact cross g.flip.swap hz hx hy

theorem triple (hx : U x) (hy : U y) (hz : U z) : Known t (L (x*y*z)) := by
  have he : (6:ℂ) • (x*y*z) = (x+y+z)^3+x^3+y^3+z^3-(x+y)^3-(x+z)^3-(y+z)^3 := by
    rw [Algebra.smul_def,map_ofNat]
    ring
  have hd : Known t 6 := by
    intro D hD _
    rw [show (6:ℂ)=1+1+1+1+1+1 by norm_num]
    simp [hD.one]
  intro D hD ht
  have hh := congrArg D (congrArg L he)
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hD 6 _,hd D hD ht,
    h.cube hx D hD ht,h.cube hy D hD ht,h.cube hz D hD ht,h.cube (h.add hx hy) D hD ht,
    h.cube (h.add hy hz) D hD ht,h.cube (h.add hx hz) D hD ht,
    h.cube (h.add (h.add hx hy) hz) D hD ht] at hh
  linear_combination hh/6

end Good

theorem Good.prop (h : Good A t L U) (hi : Info A 3)
    (hx : U x) (h₁ : x ∈ maximal A) (hn : x^3 ≠ 0)
    {y z v} (hy : U y) (hz : U z) (hv : U v)
    (h₂ : y ∈ maximal A) (h₃ : z ∈ maximal A) (h₄ : v ∈ maximal A) :
    ∃ a : ℂ, Known t a ∧ y*z*v = φ a*x^3 := by
  have hm : y*z*v ∈ maximal A^3 := by
    rw [pow_succ _ 2,pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h₂ h₃) h₄
  obtain ⟨a,ha⟩ := Binary.proportional hi.last (Ideal.pow_mem_pow h₁ _) hn hm
  refine ⟨a,?_,ha.symm⟩
  have hh := h.triple hy hz hv
  have hl : L (x^3) ≠ 0 := fun he ↦ hn (h.inject _ (Ideal.pow_mem_pow h₁ _) he)
  rw [← ha,← Algebra.smul_def,map_smul,smul_eq_mul] at hh
  simpa [hl] using hh.div (h.cube hx) hl

theorem short (hi : Info A 3) (hg : Gen A x y z) : Controlled A 3 := by
  obtain ⟨t,L,U,x,y,z,h,g,hx,hy,hz⟩ := good hi hg
  obtain ⟨x,y,z,g,hx,hy,hz,hn⟩ := h.pivot hi g hx hy hz
  have f {y z v} := h.prop hi hx g.left hn (y := y) (z := z) (v := v)
  obtain ⟨p,hp,h₁⟩ := f hx hx hy g.left g.left g.mid
  obtain ⟨q,hq,h₂⟩ := f hx hx hz g.left g.left g.right
  let Y := y+φ (-p)*x
  let Z := z+φ (-q)*x
  have he : Gen A x Y Z := ((g.swap.add (φ (-p))).swap.flip.swap.add (φ (-q))).swap.flip
  have hY : U Y := h.add hy (h.mul hp.neg hx)
  have hZ : U Z := h.add hz (h.mul hq.neg hx)
  obtain ⟨a,ha,ha'⟩ := f hY hY hY he.mid he.mid he.mid
  obtain ⟨b,hb,hb'⟩ := f hY hY hZ he.mid he.mid he.right
  obtain ⟨c,hc,hc'⟩ := f hY hZ hZ he.mid he.right he.right
  obtain ⟨d,hd,hd'⟩ := f hZ hZ hZ he.right he.right he.right
  obtain ⟨i,hi,hi'⟩ := f hx hY hY he.left he.mid he.mid
  obtain ⟨j,hj,hj'⟩ := f hx hY hZ he.left he.mid he.right
  obtain ⟨l,hl,hl'⟩ := f hx hZ hZ he.left he.right he.right
  refine ⟨x,Y,Z,a,b,c,d,i,j,l,t,⟨he,?_,?_,?_,?_,?_,?_,?_,hj',?_⟩,?_⟩
  · unfold Y;rw [map_neg];linear_combination h₁
  · unfold Z;rw [map_neg];linear_combination h₂
  · linear_combination ha'
  · linear_combination hb'
  · linear_combination hc'
  · linear_combination hd'
  · linear_combination hi'
  · linear_combination hl'
  exact fun D hD ht ↦ ⟨ha D hD ht,hb D hD ht,hc D hD ht,hd D hD ht,hi D hD ht,
    hj D hD ht,hl D hD ht⟩
end Short
end HilbertModality.Ternary.Net
