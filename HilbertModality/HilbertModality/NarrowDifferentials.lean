import HilbertModality.OppositeEnds

/-! Linearized relations for narrow algebras with a scalar tail. -/
noncomputable section
namespace HilbertModality.Narrow.Drop
open Module Ternary Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {e b t n r m : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUEJets) "φ" => algebraMap ℂ A.carrier
open TrivSqZeroExt
variable {l : Bool} {a c p q : ℂ} {u v w : A.carrier}

def Power (A : LocalModel) (x u : A.carrier) (a : ℂ) (i : ℕ) :=
  ((tau A x u)^i).snd = algebraMap ℂ A.carrier (i*a)*x^i

theorem radial (x : A.carrier) (a : ℂ) (i : ℕ) : Power A x (φ a*x) a i := by
  rw [Power,snd_pow,tau_fst,tau_snd,smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
  cases i with
  | zero => simp
  | succ i => rw [Nat.pred_succ,pow_succ];ring

theorem transverse (hu : x*u = 0) (hi : 2 ≤ n) : Power A x u 0 n := by
  rw [Power,snd_pow,tau_fst,tau_snd,smul_eq_mul,mul_zero,map_zero,zero_mul]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [show (r+2).pred = r+1 from rfl,pow_succ,mul_assoc,hu,mul_zero,smul_zero]

def dotEnd (l : Bool) (x y v : A.carrier) (a : ℂ) (b e : ℕ) :=
  if l then φ (b*a)*(x^b*y)+x^b*v else φ (e*a)*x^e

theorem end_snd (h₁ : Power A x u a b) (h₂ : Power A x u a e) (v : A.carrier) (i : Bool) :
    (End i (tau A x u) (tau A y v) b e).snd = dotEnd (A := A) i x y v a b e := by
  cases i
  · exact h₂
  change ((tau A x u)^b * tau A y v).snd = φ (b*a)*(x^b*y)+x^b*v
  rw [snd_mul,fst_pow,tau_fst,tau_snd,h₁,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op,tau_fst,mul_assoc,add_comm]

theorem end_fst (u v : A.carrier) (l : Bool) :
    (End l (tau A x u) (tau A y v) b e).fst = End l x y b e := by
  cases l <;> simp [End]

theorem Form.xnil (h : Form A x y z b t r m l c p q) : x^(b+t+1) = 0 := by
  have hh := Ideal.pow_mem_pow h.gen.left (b+t+1)
  rwa [h.nil,Ideal.mem_bot] at hh

theorem Form.lift (h : Form A x y z b t r m l c p q) (hD : Leibniz D)
    (ht : 2 ≤ b) (hb : ∀ i, (2 ≤ i ∨ i = r ∨ i = m) → Power A x u a i)
    (hz : x*w+u*z = 0) (hy : x^(b+1)*v = 0)
    (hs : 2*y*v = x^r*v+φ (r*a)*x^r*y+φ (m*a)*x^m+
      (φ p*(φ (2*(r:ℂ)*a)*x^(2*r))+φ (D p)*x^(2*r)))
    (hi : y*w+v*z = φ c*dotEnd (A := A) l x y v a b (b+t))
    (hj : 2*z*w = φ q*dotEnd (A := A) (!l) x y v a b (b+t)+
      φ (D q)*End (!l) x y b (b+t)) :
    Lifts A D := by
  apply lifts hD (s := {tau A x u,tau A y v,tau A z w}) h.dim (gen_three h.gen h.nil)
  · rintro a (ha|ha|ha)
    · exact ⟨tau A x u,by simp,ha.symm⟩
    · exact ⟨tau A y v,by simp,ha.symm⟩
    exact ⟨tau A z w,by simp,ha.symm⟩
  apply bound (twisted A hD) (e := b+t) (b := b) (r := r) (m := m) (c := c)
    (p := p) (q := q) (l := l)
  · apply TrivSqZeroExt.ext
    · rw [fst_pow,tau_fst,h.xnil,fst_zero]
    rw [hb _ (.inl (by omega)),h.xnil,mul_zero,snd_zero]
  · apply TrivSqZeroExt.ext
    · rw [fst_mul,fst_pow,tau_fst,tau_fst,h.cut,fst_zero]
    rw [snd_mul,hb _ (.inl (by omega)),fst_pow,tau_fst,tau_fst,tau_snd,
      smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,mul_assoc,h.cut,
      mul_zero,hy,add_zero,snd_zero]
  · apply TrivSqZeroExt.ext
    · rw [fst_mul,tau_fst,tau_fst,h.kill,fst_zero]
    exact hz
  · apply TrivSqZeroExt.ext
    · simp only [fst_pow,fst_add,fst_mul,tau_fst]
      exact h.sq
    have hr := h.lo
    rw [snd_pow,tau_fst,tau_snd,snd_add,snd_add,snd_mul,snd_mul,
      hb _ (.inr (.inl rfl)),hb _ (.inr (.inr rfl)),hb _ (.inl (by omega))]
    simp only [fst_pow,tau_fst,tau_snd,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op,twisted,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
      Nat.cast_mul,Nat.cast_ofNat]
    rw [nsmul_eq_mul,Nat.cast_ofNat,show Nat.pred 2 = 1 from rfl,pow_one]
    linear_combination hs
  · apply TrivSqZeroExt.ext
    · rw [fst_mul,fst_mul,end_fst]
      exact h.yz
    rw [snd_mul,snd_mul,end_snd (hb _ (.inl ht)) (hb _ (.inl (by omega))),end_fst]
    have hc : D c = 0 := by rcases h.bit with hc|hc <;> rw [hc] <;> simp [hD.one]
    change y*w+v*z = φ c*dotEnd (A := A) l x y v a b (b+t)+φ (D c)*End l x y b (b+t)
    rw [hc,map_zero,zero_mul,add_zero]
    exact hi
  apply TrivSqZeroExt.ext
  · rw [fst_pow,fst_mul,end_fst]
    exact h.zz
  rw [snd_pow,tau_fst,tau_snd,snd_mul,end_snd (hb _ (.inl ht)) (hb _ (.inl (by omega))),
    end_fst]
  simp only [smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,twisted,
    RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,tau_fst,tau_snd,nsmul_eq_mul,
    Nat.cast_ofNat,show Nat.pred 2 = 1 from rfl,pow_one]
  linear_combination hj

namespace Form
variable (h : Form A x y z b t r m l c p q)
include h

theorem scalar (hb : 2 ≤ b) (hD : Leibniz D)
    (hp : φ (D p)*x^(2*r) = 0) (g : ℂ) (hc : g*c = 0) (hq : D q = 2*g*q) :
    Lifts A D := by
  apply h.lift (u := φ 0*x) (v := 0) (w := φ g*z) hD hb (fun i _ ↦ radial x 0 i)
  · simp only [map_zero,zero_mul,add_zero]
    linear_combination φ g*h.kill
  · exact mul_zero _
  · simp [hp]
  · have he := congrArg φ hc
    rw [map_mul,map_zero] at he
    simp only [dotEnd,mul_zero,map_zero,zero_mul,add_zero,ite_self]
    linear_combination φ g*h.yz + End l x y b (b+t)*he
  rw [hq]
  simp only [dotEnd,mul_zero,map_zero,zero_mul,add_zero,ite_self,map_mul,map_ofNat]
  linear_combination 2*φ g*h.zz

theorem simple (hb : 2 ≤ b)
    (he : p = 0 ∨ 1+4*p = 0 ∨ b+t < 2*r ∨ c = 0 ∨ q = 0) :
    OneDirection A := by
  by_cases hu : c = 0 ∨ q = 0
  · apply oneParameter p
    intro D hD hd
    by_cases hq : q = 0
    · exact h.scalar hb hD (by rw [hd,map_zero,zero_mul]) 0 (zero_mul _)
        (by rw [hq,map_zero,mul_zero])
    refine h.scalar hb hD (by rw [hd,map_zero,zero_mul]) (D q/(2*q))
      (by rw [hu.resolve_right hq,mul_zero]) ?_
    field_simp
    ring
  apply oneParameter q
  intro D hD hd
  refine h.scalar hb hD ?_ 0 (zero_mul _) (by rw [hd,mul_zero,zero_mul])
  rcases he with he|he|he|he
  · rw [he,map_zero,map_zero,zero_mul]
  · have h₄ : (4:ℂ)*p = -1 := by linear_combination he
    have hz := hD 4 p
    rw [h₄,map_neg,hD.one,neg_zero,show D 4 = 0 from by
      rw [show (4 : ℂ)=1+1+1+1 by norm_num,map_add,map_add,map_add,hD.one];simp] at hz
    have hh : D p = 0 := by linear_combination -hz/4
    rw [hh,map_zero,zero_mul]
  · rw [pow_eq_zero_of_le (by omega : b+t+1 ≤ 2*r) h.xnil,mul_zero]
  exact (hu he).elim

end Form
end HilbertModality.Narrow.Drop
