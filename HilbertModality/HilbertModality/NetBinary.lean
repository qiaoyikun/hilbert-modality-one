import HilbertModality.NetCubic

/-! Normalize the binary cubic after a radical direction appears. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z v : A.carrier} {e : ℕ}
local notation (name := phiUGDual) "φ" => algebraMap ℂ A.carrier

structure Dual (A : LocalModel) (e : ℕ) (x y z : A.carrier) (p q : ℂ) : Prop
    extends Base A e x y z where
  silent : Silent A z
  cubeY : y^3 = algebraMap ℂ A.carrier p*x^e
  cross : x*y^2 = algebraMap ℂ A.carrier q*x^e
  fixed : e = 3 → ∀ D : ℂ →+ ℂ, Leibniz D → D p = 0 ∧ D q = 0

theorem Base.tail (h : Base A e x y z) (hz : Silent A z) (he : e ≠ 3) :
    ∃ p q, Dual A e x y z p q := by
  obtain ⟨q,hq⟩ := h.line
    (show x*y^2 ∈ maximal A^3 by rw [pow_succ' _ 2]
                                 exact Ideal.mul_mem_mul h.gen.left (Ideal.pow_mem_pow h.gen.mid _))
    (by linear_combination y*h.xy)
  obtain ⟨p,hp⟩ := h.line (Ideal.pow_mem_pow h.gen.mid 3)
    (by linear_combination y*hq+φ q*h.socle h.gen.mid)
  exact ⟨p,q,h,hz,hp,hq,fun hh ↦ (he hh).elim⟩

theorem binary_zero (g : Gen A x y z) (hz : Silent A z) (h₁ : x^2*y = 0)
    (h₂ : x*y^2 = 0) (h₃ : y^3 = 0) : Silent A y := by
  have pair {r} (hr : r ∈ maximal A) (hu : y*r*x = 0) (hv : y*r*y = 0) (u)
      (hh : u ∈ maximal A) : y*r*u = 0 := by
    have he := hz (y*r) (by rw [sq];exact Ideal.mul_mem_mul g.mid hr)
    obtain ⟨a,b,c,rfl⟩ := g.write _ hh
    linear_combination a*hu+b*hv+c*he
  intro u hu
  rw [pow_two] at hu
  refine Submodule.mul_induction_on (C := fun t ↦ y*t = 0) hu ?_
    (fun _ _ ha hb ↦ by dsimp only;rw [mul_add,ha,hb,add_zero])
  intro a ha b hb
  apply (mul_assoc y a b).symm.trans
  refine pair ha ?_ ?_ _ hb
  · rw [mul_right_comm];exact pair g.left (by linear_combination h₁)
      (by linear_combination h₂) _ ha
  rw [mul_right_comm];exact pair g.mid (by linear_combination h₂)
    (by linear_combination h₃) _ ha

def Slice (A : LocalModel) (v z : A.carrier) (a b c d : ℂ) :=
  ∃ x y, Gen A x y z ∧ x^3 = algebraMap ℂ A.carrier a*v ∧ x^2*y = algebraMap ℂ A.carrier b*v ∧
    x*y^2 = algebraMap ℂ A.carrier c*v ∧ y^3 = algebraMap ℂ A.carrier d*v

theorem Slice.normalize {a b c d : ℂ} (h : Slice A v z a b c d) :
    ∃ i j, Bit i ∧ Bit j ∧ Slice A v z i 0 j 0 := by
  refine reduce_binary_cubic (Slice A v z) ?_ ?_ ?_ h
  · rintro a b c d ⟨x,y,h,ha,hb,hc,hd⟩
    exact ⟨y,x,h.swap,hd,by rw [mul_comm,hc],by rw [mul_comm,hb],ha⟩
  · rintro a b c d ⟨x,y,h,ha,hb,hc,hd⟩ t ht
    refine ⟨_,y,h.scale ((isUnit_iff_ne_zero.mpr ht).map φ),?_,?_,?_,hd⟩
    · rw [mul_pow,ha,map_mul,map_pow,mul_assoc]
    · rw [mul_pow,map_mul,map_pow,mul_assoc,hb,mul_assoc]
    rw [map_mul,mul_assoc,hc,mul_assoc]
  rintro a b c d ⟨x,y,h,ha,hb,hc,hd⟩ t
  refine ⟨_,y,h.add (φ t),?_,?_,?_,hd⟩ <;> simp only [map_add,map_mul,map_pow,map_ofNat]
  · linear_combination ha + 3*φ t*hb + 3*(φ t)^2*hc + (φ t)^3*hd
  · linear_combination hb + 2*φ t*hc + (φ t)^2*hd
  linear_combination hc + φ t*hd

theorem Info.binary (h : Info A 3) (g : Gen A x y z) (hz : Silent A z)
    {p q : ℂ} (hx : x^2*y = 0) (hp : y^3 = φ p*x^3) (hq : x*y^2 = φ q*x^3)
    (hf : ∀ D : ℂ →+ ℂ, Leibniz D → D p = 0 ∧ D q = 0) :
    Dual A 3 x y z p q := by
  have kill {u t} (hu : u ∈ maximal A) (ht : t ∈ maximal A) : z*(u*t) = 0 :=
    hz _ (by rw [sq];exact Ideal.mul_mem_mul hu ht)
  have h₁ := kill g.left g.left
  have h₂ := kill g.mid g.mid
  have h₃ := kill g.mid g.right
  have h₄ := kill g.right g.right
  have h₅ := kill g.left g.mid
  have h₆ := kill g.left g.right
  have m : Table A 3 x y z p 0 0 0 q 0 0 := by
    refine ⟨g,hx,by linear_combination h₁,hp,?_,?_,?_,hq,?_,?_⟩ <;> rw [map_zero,zero_mul]
    · linear_combination h₂
    · linear_combination h₃
    · linear_combination h₄
    · linear_combination h₅
    linear_combination h₆
  exact ⟨h.base m,hz,hp,hq,fun _ ↦ hf⟩

theorem Info.short (h : Info A 3) {a b c d : ℂ} (m : Slice A v z a b c d) (hz : Silent A z) :
    ∃ x y p q, Dual A 3 x y z p q := by
  obtain ⟨i,j,hi,hj,u,t,g,hu,ht,h₁,h₂⟩ := m.normalize
  simp only [map_zero,zero_mul] at ht h₂
  rcases hi with hi|hi
  · rw [hi,map_zero,zero_mul] at hu
    rcases hj with hj|hj
    · rw [hj,map_zero,zero_mul] at h₁
      exact ⟨_,_,0,0,h.binary g hz ht (by simpa) (by simpa) (fun _ _ ↦ ⟨map_zero _,map_zero _⟩)⟩
    have h3 : IsUnit (3 : A.carrier) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℂ) ≠ 0)).map φ
    have gg : Gen A (u+t) (t-2*u) z := by
      have hg := ((((g.add 1).swap.scale h3).add (-2))).swap
      rw [one_mul,show 3*t+-2*(u+t) = t-2*u by ring] at hg
      exact hg
    refine ⟨_,_,-2,-1,h.binary gg hz ?_ ?_ ?_ ?_⟩
    · linear_combination -2*hu-3*ht+h₂
    · rw [map_neg,map_ofNat]
      linear_combination -6*hu+18*ht+3*h₂
    · rw [map_neg,map_one]
      linear_combination 5*hu+3*ht+2*h₂
    intro D hD
    have hh : D 2 = 0 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,hD.one,zero_add]
    simp [hh,hD.one]
  rw [hi,map_one,one_mul] at hu
  exact ⟨_,_,0,j,h.binary g hz ht (by simpa) (by rw [hu,h₁])
    (fun D hD ↦ ⟨map_zero _,bit_zero hD hj⟩)⟩

theorem Base.dual (h : Base A e x y z) (hz : Silent A z) :
    ∃ x y p q, Dual A e x y z p q := by
  by_cases he : e = 3
  · subst e
    have hi : Info A 3 :=
      ⟨h.cut,h.len,by rw [h.cube];exact fun he ↦ h.nz (Ideal.span_singleton_eq_bot.mp he),
        h.dim,h.rank,h.last⟩
    obtain ⟨a,ha⟩ := Binary.proportional h.last (Ideal.pow_mem_pow h.gen.left _) h.nz
      (Ideal.pow_mem_pow h.gen.mid 3)
    obtain ⟨b,hb⟩ := Binary.proportional h.last (Ideal.pow_mem_pow h.gen.left _) h.nz
      (show x*y^2 ∈ maximal A^3 by
        rw [pow_succ' _ 2];exact Ideal.mul_mem_mul h.gen.left (Ideal.pow_mem_pow h.gen.mid 2))
    exact hi.short (v := x^3) (a := 1) (b := 0) (c := b) (d := a)
      ⟨x,y,h.gen,by simp,by simpa using h.xy,hb.symm,ha.symm⟩ hz
  exact ⟨x,y,h.tail hz he⟩
end HilbertModality.Ternary.Net
