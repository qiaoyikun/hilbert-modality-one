import HilbertModality.NetRankOneLift

/-! Elementary reduction of two binary forms in the case of a zero pairing. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e n : ℕ}
local notation (name := phiUGFlat) "φ" => algebraMap ℂ A.carrier
variable {i j k p q r l m n' : ℂ}

structure Flat (A : LocalModel) (e : ℕ) (x y z w v : A.carrier)
    (p q r l m n i j k : ℂ) : Prop extends Base A e x y z where
  ends : Ends A e x w v
  sy : Silent A y
  sz : Silent A z
  yy : y^2 = algebraMap ℂ A.carrier p*w+algebraMap ℂ A.carrier l*v+algebraMap ℂ A.carrier i*x^e
  yz : y*z = algebraMap ℂ A.carrier q*w+algebraMap ℂ A.carrier m*v+algebraMap ℂ A.carrier j*x^e
  zz : z^2 = algebraMap ℂ A.carrier r*w+algebraMap ℂ A.carrier n*v+algebraMap ℂ A.carrier k*x^e

def Grid (A : LocalModel) (e : ℕ) (p q r l m n : ℂ) :=
  ∃ x y z w v i j k, Flat A e x y z w v p q r l m n i j k

theorem Base.grid (h : Base A e x y z) (hy : Silent A y) (hz : Silent A z) :
    ∃ p q r l m n, Grid A e p q r l m n := by
  obtain ⟨w,v,t⟩ := h.ends
  have mx : x*y ∈ maximal A^2 := by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.mid
  have nx : x*z ∈ maximal A^2 := by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.right
  obtain ⟨p,l,i,hi⟩ := t.write _ (Ideal.pow_mem_pow h.gen.mid 2)
    (by linear_combination hy _ mx)
  obtain ⟨q,m,j,hj⟩ := t.write
    (y*z) (by rw [sq];exact Ideal.mul_mem_mul h.gen.mid h.gen.right)
    (by linear_combination hy _ nx)
  obtain ⟨r,n,k,hk⟩ := t.write _ (Ideal.pow_mem_pow h.gen.right 2)
    (by linear_combination hz _ nx)
  exact ⟨p,q,r,l,m,n,x,y,z,w,v,i,j,k,h,t,hy,hz,hi,hj,hk⟩

namespace Flat
variable (h : Flat A e x y z w v p q r l m n' i j k)
include h

theorem flip : Flat A e x z y w v r q p n' m l k j i :=
  ⟨h.toBase.flip,h.ends,h.sz,h.sy,h.zz,by rw [mul_comm,h.yz],h.yy⟩

theorem mix (t : ℂ) : Flat A e x (y+φ t*z) z w v
    (p+2*t*q+t^2*r) (q+t*r) r (l+2*t*m+t^2*n') (m+t*n') n'
    (i+2*t*j+t^2*k) (j+t*k) k := by
  refine ⟨h.toBase.mix (φ t),h.ends,?_,h.sz,?_,?_,h.zz⟩
  · intro a ha;linear_combination h.sy a ha+φ t*h.sz a ha
  · simp only [map_add,map_mul,map_pow,map_ofNat]
    linear_combination h.yy+2*φ t*h.yz+(φ t)^2*h.zz
  simp only [map_add,map_mul]
  linear_combination h.yz+φ t*h.zz

end Flat

namespace Grid
variable (h : Grid A e p q r l m n')
include h

theorem flip : Grid A e r q p n' m l := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,H.flip⟩

theorem mix (t : ℂ) : Grid A e
    (p+2*t*q+t^2*r) (q+t*r) r (l+2*t*m+t^2*n') (m+t*n') n' := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,H.mix t⟩

theorem swap : Grid A e l m n' p q r := by
  obtain ⟨x,y,z,w,v,i,j,k,H⟩ := h
  refine ⟨x,y,z,v,w,i,j,k,H.toBase,H.ends.flip,H.sy,H.sz,?_,?_,?_⟩
  · rw [H.yy,add_comm (φ p*w)]
  · rw [H.yz,add_comm (φ q*w)]
  rw [H.zz,add_comm (φ r*w)]

theorem sub (t : ℂ) : Grid A e p q r (l-t*p) (m-t*q) (n'-t*r) := by
  obtain ⟨x,y,z,w,v,i,j,k,H⟩ := h
  refine ⟨x,y,z,w+φ t*v,v,i,j,k,H.toBase,H.ends.mix t,H.sy,H.sz,?_,?_,?_⟩ <;>
    simp only [map_sub,map_mul]
  · linear_combination H.yy
  · linear_combination H.yz
  linear_combination H.zz

theorem singular (hr : r ≠ 0) (hs : p*r = q^2) : ∃ p l m n, p ≠ 0 ∧ Grid A e p 0 0 l m n := by
  have hh := h.mix (-q/r)
  have hu : p+2*(-q/r)*q+(-q/r)^2*r = 0 := by
    field_simp
    linear_combination r^2*hs
  rw [hu,Quartet.cancel hr] at hh
  exact ⟨_,_,_,_,hr,hh.flip⟩

theorem hyper (hp : p = 0) (hr : r = 0) (hq : q ≠ 0) :
    (∃ p l m n, p ≠ 0 ∧ Grid A e p 0 0 l m n) ∨ Grid A e 0 q 0 0 0 0 := by
  subst p r
  have hh := h.sub (m/q)
  simp only [mul_zero,sub_zero,div_mul_cancel₀ _ hq,sub_self] at hh
  by_cases hn : n' = 0
  · subst n'
    by_cases hl : l = 0
    · exact .inr (hl ▸ hh)
    exact .inl ⟨_,_,_,_,hl,hh.swap⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (l*n') (by decide : 0 < 2)
  have u := hh.sub (-t/q)
  rw [div_mul_cancel₀ _ hq,zero_sub,neg_neg,mul_zero,sub_zero,sub_zero] at u
  exact .inl (u.swap.singular hn ht.symm)

theorem initial (hp : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    (∃ p l m n, p ≠ 0 ∧ Grid A e p 0 0 l m n) ∨ ∃ q, q ≠ 0 ∧ Grid A e 0 q 0 0 0 0 := by
  let P (a b c : ℂ) := (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∃ l m n, Grid A e a b c l m n
  have fl {a b c} (hp : P a b c) : P c b a := by
    obtain ⟨hs,_,_,_,hh⟩ := hp
    exact ⟨by tauto,_,_,_,hh.flip⟩
  have sh {a b c} (hp : P a b c) (t : ℂ) : P (a+2*t*b+t^2*c) (b+t*c) c := by
    obtain ⟨hs,_,_,_,hh⟩ := hp
    refine ⟨?_,_,_,_,hh.mix t⟩
    by_cases hc : c = 0
    · subst c
      by_cases hb : b = 0
      · simp [hb] at hs;simpa [hb]
      simp [hb]
    exact .inr (.inr hc)
  rcases Quartet.tri P fl sh ⟨p,q,r,hp,_,_,_,h⟩ with
    ⟨b,hb,_,_,_,_,hh⟩ | ⟨a,ha,_,_,_,hh⟩
  · rcases hh.hyper rfl rfl hb with hs|hs
    · exact .inl hs
    exact .inr ⟨b,hb,hs⟩
  exact .inl ⟨_,_,_,_,by simpa using ha,hh⟩

theorem pure (hp : p ≠ 0) (hq : q = 0) (hr : r = 0) :
    Grid A e p 0 0 0 m 0 ∨ ∃ n, n ≠ 0 ∧ Grid A e p 0 0 0 0 n := by
  subst q r
  have rem {a b c} (hh : Grid A e p 0 0 a b c) : Grid A e p 0 0 0 b c := by
    simpa only [div_mul_cancel₀ _ hp,sub_self,mul_zero,sub_zero] using hh.sub (a/p)
  by_cases hn : n' = 0
  · subst n';exact .inl (rem h)
  right
  have hh := h.mix (-m/n')
  simp only [Quartet.cancel hn,mul_zero,add_zero] at hh
  exact ⟨n',hn,rem hh⟩
end Grid
end HilbertModality.Ternary.Net
