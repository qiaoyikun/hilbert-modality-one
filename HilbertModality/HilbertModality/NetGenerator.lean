import HilbertModality.FourScalarBounds

/-! The kernel of multiplication by the tail generator and its transverse pairing. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e : ℕ}
local notation (name := phiUGBase) "φ" => algebraMap ℂ A.carrier

theorem plane {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : finrank ℂ V = 3) {t : V} (ht : t ≠ 0) :
    ∃ w v : V, ∀ u, ∃ a b c : ℂ, u = a • w+b • v+c • t := by
  let P := Submodule.span ℂ {t}
  obtain ⟨U,hu⟩ := P.exists_isCompl
  have he := Submodule.finrank_add_eq_of_isCompl hu
  rw [show finrank ℂ P = 1 from finrank_span_singleton ht,hd] at he
  let f : (ℂ × ℂ) ≃ₗ[ℂ] U :=
    LinearEquiv.ofFinrankEq _ _ (by simp only [finrank_prod,finrank_self];omega)
  refine ⟨(f (1,0)).val,(f (0,1)).val,?_⟩
  intro u
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp (show u ∈ P ⊔ U by rw [hu.sup_eq_top];trivial)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨⟨a,b⟩,hab⟩ := f.surjective ⟨q,hq⟩
  refine ⟨a,b,c,?_⟩
  rw [add_comm]
  congr 1
  have hh : a • f (1,0)+b • f (0,1) = ⟨q,hq⟩ := by
    rw [← map_smul,← map_smul,← map_add]
    simpa [smul_eq_mul] using hab
  exact (congrArg Subtype.val hh).symm

structure Base (A : LocalModel) (e : ℕ) (x y z : A.carrier) : Prop where
  gen : Gen A x y z
  cut : maximal A^(e+1) = ⊥
  len : 3 ≤ e
  nz : x^e ≠ 0
  dim : finrank ℂ A.carrier = e+5
  rank : layerRank A 2 = 3
  last : finrank ℂ (powerSpace A e) = 1
  cube : maximal A^3 = Ideal.span {x^3}
  xy : x^2*y = 0
  xz : x^2*z = 0

structure Ends (A : LocalModel) (e : ℕ) (x w v : A.carrier) : Prop where
  wm : w ∈ maximal A^2
  vm : v ∈ maximal A^2
  xw : x*w = 0
  xv : x*v = 0
  write : ∀ u ∈ maximal A^2, x*u = 0 → ∃ a b c : ℂ,
    u = algebraMap ℂ A.carrier a*w+algebraMap ℂ A.carrier b*v+algebraMap ℂ A.carrier c*x^e

namespace Base
variable (h : Base A e x y z)
include h

theorem nil : x*x^e = 0 := by
  rw [← pow_succ']
  have hh := Ideal.pow_mem_pow h.gen.left (e+1)
  rwa [h.cut,Ideal.mem_bot] at hh

theorem ends : ∃ w v, Ends A e x w v := by
  let f := (LinearMap.mul ℂ A.carrier x).comp (powerSpace A 2).subtype
  have he : LinearMap.range f = powerSpace A 3 := by
    ext t
    constructor
    · rintro ⟨u,rfl⟩
      change x*u.val ∈ maximal A^3
      rw [pow_succ' _ 2]
      exact Ideal.mul_mem_mul h.gen.left u.property
    intro ht
    change t ∈ maximal A^3 at ht
    rw [h.cube] at ht
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp ht
    refine ⟨⟨r*x^2,Ideal.mul_mem_left _ r (Ideal.pow_mem_pow h.gen.left 2)⟩,?_⟩
    change x*(r*x^2) = _
    ring
  have hd := f.finrank_range_add_finrank_ker
  rw [he] at hd
  have hr := layerRank_add A 2
  rw [h.rank] at hr
  have hk : finrank ℂ (LinearMap.ker f) = 3 := by
    rw [← hr,add_comm] at hd
    exact Nat.add_right_cancel hd
  let p : powerSpace A 2 :=
    ⟨x^e,Ideal.pow_le_pow_right (by have := h.len;omega : 2 ≤ e) (Ideal.pow_mem_pow h.gen.left _)⟩
  let t : LinearMap.ker f := ⟨p,LinearMap.mem_ker.mpr h.nil⟩
  have ht : t ≠ 0 := fun he ↦ h.nz (congrArg (fun v : LinearMap.ker f ↦ v.val.val) he)
  obtain ⟨w,v,hw⟩ := Net.plane (V := LinearMap.ker f) hk ht
  refine ⟨w.val.val,v.val.val,w.val.property,v.val.property,LinearMap.mem_ker.mp w.property,
    LinearMap.mem_ker.mp v.property,?_⟩
  intro u hu hh
  obtain ⟨a,b,c,hc⟩ := hw ⟨⟨u,hu⟩,LinearMap.mem_ker.mpr hh⟩
  have eq := congrArg (fun v : LinearMap.ker f ↦ v.val.val) hc
  refine ⟨a,b,c,?_⟩
  change u = a • w.val.val+b • v.val.val+c • x^e at eq
  simpa only [Algebra.smul_def] using eq

theorem flip : Base A e x z y :=
  ⟨h.gen.flip,h.cut,h.len,h.nz,h.dim,h.rank,h.last,h.cube,h.xz,h.xy⟩

theorem mix (t : A.carrier) : Base A e x (y+t*z) z :=
  ⟨h.gen.mix t,h.cut,h.len,h.nz,h.dim,h.rank,h.last,h.cube,
    by linear_combination h.xy+t*h.xz,h.xz⟩

theorem line {u : A.carrier} (hu : u ∈ maximal A^3) (hk : x*u = 0) :
    ∃ t : ℂ, u = φ t*x^e := by
  obtain ⟨t,ht⟩ := Binary.proportional h.last (Ideal.pow_mem_pow h.gen.left _) h.nz
    (Binary.Scalar.in_top (d := 2) h.gen.left h.len (powers h.gen h.cube h.xy h.xz) h.nz hu hk)
  exact ⟨t,ht.symm⟩

theorem product {u : A.carrier} (hu : u ∈ maximal A^2) (hx : x*u = 0) :
    ∃ t : ℂ, y*u = φ t*x^e :=
  h.line (by rw [pow_succ' _ 2];exact Ideal.mul_mem_mul h.gen.mid hu)
    (by linear_combination y*hx)

theorem socle {u : A.carrier} (hu : u ∈ maximal A) : x^e*u = 0 :=
  Ten.top_zero h.cut (Ideal.pow_mem_pow h.gen.left _) hu

theorem pred : x*x^(e-1) = x^e := by rw [← pow_succ',Nat.sub_add_cancel (by have := h.len;omega)]

theorem low : x^(e-1)*y = 0 :=
  Narrow.Drop.product_shift h.xy (by have := h.len;omega)

theorem read {p q : ℂ} (hp : φ p*x^e = φ q*x^e) : p = q := by
  by_contra hh
  have hi := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hh)).map φ
  apply h.nz
  apply hi.mul_right_eq_zero.mp
  rw [map_sub,sub_mul,hp,sub_self]

theorem free {u : A.carrier} (hu : u ∈ maximal A^2) (hx : x*u = 0) :
    ∀ t ∈ maximal A^2, u*t = 0 := by
  obtain ⟨a,ha⟩ := h.product hu hx
  obtain ⟨b,hb⟩ := h.flip.product hu hx
  intro t ht
  rw [pow_two] at ht
  refine Submodule.mul_induction_on (C := fun t ↦ u*t = 0) ht ?_
    (fun a b ha hb ↦ by dsimp only;rw [mul_add,ha,hb,add_zero])
  intro c hc d hd
  obtain ⟨i,j,k,rfl⟩ := h.gen.write _ hc
  linear_combination i*d*hx + j*d*ha + k*d*hb + (j*φ a+k*φ b)*h.socle hd
end Base

namespace Ends
variable (h : Ends A e x w v)
include h

theorem flip : Ends A e x v w := by
  refine ⟨h.vm,h.wm,h.xv,h.xw,?_⟩
  intro u hu hh
  obtain ⟨a,b,c,he⟩ := h.write _ hu hh
  exact ⟨b,a,c,by rw [he,add_comm (φ a*w)]⟩

theorem mix (a : ℂ) : Ends A e x (w+φ a*v) v := by
  refine ⟨Submodule.add_mem _ h.wm (Ideal.mul_mem_left _ _ h.vm),h.vm,
    by linear_combination h.xw+φ a*h.xv,h.xv,?_⟩
  intro u hu hh
  obtain ⟨b,c,d,he⟩ := h.write _ hu hh
  exact ⟨b,c-b*a,d,by rw [map_sub,map_mul];linear_combination he⟩

theorem scale {a : ℂ} (ha : a ≠ 0) : Ends A e x (φ a*w) v := by
  refine ⟨Ideal.mul_mem_left _ _ h.wm,h.vm,by linear_combination φ a*h.xw,h.xv,?_⟩
  intro u hu hh
  obtain ⟨b,c,d,he⟩ := h.write _ hu hh
  exact ⟨b/a,c,d,by rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ ha];exact he⟩

end Ends

def Silent (A : LocalModel) (z : A.carrier) := ∀ u ∈ maximal A^2, z*u = 0

def Perfect (A : LocalModel) (e : ℕ) (x y z : A.carrier) : Prop :=
  ∃ w v, Ends A e x w v ∧ y*w = x^e ∧ y*v = 0 ∧ z*w = 0 ∧ z*v = x^e

namespace Base
variable (h : Base A e x y z)
include h

theorem silent (k : Ends A e x w v) (hw : y*w = 0) (hv : y*v = 0) : Silent A y := by
  intro u hu
  have hh : x*u ∈ maximal A^3 := by
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul h.gen.left hu
  rw [h.cube] at hh
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hh
  obtain ⟨a,b,c,he⟩ := k.write (u-r*x^2)
    (Submodule.sub_mem _ hu (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.gen.left _)))
    (by linear_combination hr)
  linear_combination y*he + r*h.xy + φ a*hw + φ b*hv + φ c*h.socle h.gen.mid

theorem axis (hy : ¬Silent A y) :
    ∃ w v, Ends A e x w v ∧ y*w = x^e ∧ y*v = 0 := by
  have aux {w v} (k : Ends A e x w v) (hw : y*w ≠ 0) :
      ∃ w v, Ends A e x w v ∧ y*w = x^e ∧ y*v = 0 := by
    obtain ⟨p,hp⟩ := h.product k.wm k.xw
    have hn : p ≠ 0 := by intro hh;apply hw;rw [hp,hh,map_zero,zero_mul]
    have he : y*(φ (p⁻¹)*w) = x^e := by
      rw [mul_left_comm,hp,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
    obtain ⟨q,hq⟩ := h.product k.vm k.xv
    have k' := (k.scale (inv_ne_zero hn)).flip.mix (-q)
    exact ⟨_,_,k'.flip,he,by rw [map_neg];linear_combination hq - φ q*he⟩
  obtain ⟨w,v,k⟩ := h.ends
  by_cases hw : y*w = 0
  · exact aux k.flip (fun hv ↦ hy (h.silent k hw hv))
  exact aux k hw

theorem split (hy : ¬Silent A y) :
    Perfect A e x y z ∨ ∃ z, Base A e x y z ∧ Silent A z := by
  obtain ⟨w,v,k,hw,hv⟩ := h.axis hy
  obtain ⟨a,ha⟩ := h.flip.product k.wm k.xw
  obtain ⟨b,hb⟩ := h.flip.product k.vm k.xv
  by_cases hn : b = 0
  · have he := (h.flip.mix (-φ a)).flip
    exact .inr ⟨_,he,he.flip.silent k (by linear_combination ha-φ a*hw)
      (by rw [hn,map_zero,zero_mul] at hb;linear_combination hb-φ a*hv)⟩
  have hz : z*(φ (b⁻¹)*v) = x^e := by
    rw [mul_left_comm,hb,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
  have ht : y*(φ (b⁻¹)*v) = 0 := by rw [mul_left_comm,hv,mul_zero]
  left
  refine ⟨_,_,((k.flip.scale (inv_ne_zero hn)).flip.mix (-a)),?_,ht,?_,hz⟩
  · linear_combination hw + φ (-a)*ht
  rw [map_neg];linear_combination ha - φ a*hz

end Base
end HilbertModality.Ternary.Net
