import HilbertModality.QuarticJet

/-! Dual equations for the space of infinitesimal changes of generators. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiQJProd) "φ" => algebraMap ℂ A.carrier

namespace Jet
section
abbrev Form (A : LocalModel) := A.carrier →ₗ[ℂ] ℂ
variable {p : Jet} {L : Form A}

def Null (p : Jet) (x y : A.carrier) (L : Form A) :=
  (∀ u ∈ maximal A, L (p.dx x y*u) = 0) ∧
  (∀ u ∈ maximal A, L (p.dy x y*u) = 0)

def ev (x y : A.carrier) (L : Form A) (i j : ℕ) := L (x^i*y^j)

theorem eval_mul (c : ℂ) (L : Form A) (x : A.carrier) : L (φ c*x) = c*L x :=
  by simpa only [Algebra.smul_def,smul_eq_mul] using L.map_smul c x

theorem shift (L : Form A) (x y : A.carrier) (c : ℂ) (i j r s : ℕ) :
    L (x^r*y^s*(φ c*(x^i*y^j))) = c*ev x y L (i+r) (j+s) := by
  rw [mul_left_comm,eval_mul]
  unfold ev
  rw [pow_add,pow_add]
  congr 2
  ring

theorem readout : Action p (ev x y L) D ↔ L ((p.along D).poly φ x y) = 0 := by
  simp only [poly,along,map_add,eval_mul,Action,Test,ev,add_assoc]

theorem parts (hg : Gen A x y) (hn : Null p x y L) (hf : y^4 = p.poly φ x y)
    (r s : ℕ) (h : 0 < r+s) :
    L (x^r*y^s*p.dx x y) = 0 ∧ L (x^r*y^s*p.dy x y) = 0 ∧
    L (x^r*y^s*(φ 1*(x^0*y^4))) = L (x^r*y^s*p.poly φ x y) := by
  have ht : x^r*y^s ∈ maximal A := by
    exact Ideal.pow_le_self (by omega : r+s ≠ 0) (mixed hg r s)
  rw [mul_comm _ (p.dx _ _),mul_comm _ (p.dy _ _),map_one,one_mul,pow_zero,one_mul,hf]
  exact ⟨hn.1 _ ht,hn.2 _ ht,rfl⟩

end

section
variable {p : Jet} {L : Form A}

set_option maxHeartbeats 2000000 in
theorem equations (hg : Gen A x y) (h8 : maximal A^8 = ⊥)
    (hn : Null p x y L) (hf : y^4 = p.poly φ x y) : Values p (ev x y L) := by
  have erase (r s : ℕ) (hr : 8 ≤ r+s) : ev x y L r s = 0 := by
    have ht := Ideal.pow_le_pow_right hr (mixed hg r s)
    rw [h8,Ideal.mem_bot] at ht
    rw [ev,ht,map_zero]
  have p00 : L (x^0*y^0*(φ 1*(x^0*y^4))) = L (x^0*y^0*p.poly φ x y) := by
    rw [pow_zero,pow_zero,one_mul,one_mul,one_mul,map_one,one_mul,one_mul,hf]
  obtain ⟨x10,_,p10⟩ := parts hg hn hf 1 0 (by decide)
  obtain ⟨x01,y01,p01⟩ := parts hg hn hf 0 1 (by decide)
  obtain ⟨x20,y20,p20⟩ := parts hg hn hf 2 0 (by decide)
  obtain ⟨x11,y11,p11⟩ := parts hg hn hf 1 1 (by decide)
  obtain ⟨x02,y02,p02⟩ := parts hg hn hf 0 2 (by decide)
  obtain ⟨x30,y30,p30⟩ := parts hg hn hf 3 0 (by decide)
  obtain ⟨x21,y21,_⟩ := parts hg hn hf 2 1 (by decide)
  obtain ⟨x12,y12,_⟩ := parts hg hn hf 1 2 (by decide)
  obtain ⟨_,y03,_⟩ := parts hg hn hf 0 3 (by decide)
  obtain ⟨_,y40,_⟩ := parts hg hn hf 4 0 (by decide)
  simp only [poly,dx,dy,mul_add,mul_sub,map_add,map_sub,shift,Nat.reduceAdd,one_mul]
    at p00 x10 p10 x01 y01 p01 x20 y20 p20 x11 y11 p11 x02 y02 p02 x30 y30 p30 x21 y21 x12 y12 y03
  simp only [dy,mul_add,mul_sub,map_add,map_sub,shift,Nat.reduceAdd] at y40
  simp (disch := decide) only [erase,mul_zero,add_zero,zero_add]
    at p01 p10 x20 y20 p20 x11 y11 p11 x02 y02 p02 x30 y30 p30 x21 y21 x12 y12 y03 y40
  have z43 : ev x y L 4 3 = 0 := by linear_combination -y40/4
  have z34 : ev x y L 3 4 = 0 := by linear_combination p30
  have hxx : p.a*ev x y L 5 2+p.b*ev x y L 6 1+p.c*ev x y L 7 0 = 0 := by
    linear_combination x30+y21+4*p20
  have z24 : ev x y L 2 4 = 0 := by linear_combination p20+hxx
  simp only [z43,z34,z24,mul_zero,add_zero,zero_add]
    at x01 x11 x02 x21 x12 y02 y12 y03 p01 p11 p02
  constructor
  · linear_combination x10+y01+4*p00
  · linear_combination -y01-4*p00
  · linear_combination x20+y11+4*p10
  · linear_combination -y11-4*p10
  · linear_combination x11+y02+4*p01
  · exact hxx
  · linear_combination x21+y12+4*p11
  · linear_combination x12+y03+4*p02
  · linear_combination x01
  · linear_combination x11
  · linear_combination x02
  · linear_combination -y20
  linear_combination -y30

end

variable {p : Jet}

def functional (p : Jet) (x y : A.carrier) (L : Form A) : Constraint where
  toFun D := L ((p.along D).poly φ x y)
  map_add' D E := by
    simp only [poly,along,map_add,eval_mul,AddMonoidHom.add_apply,add_mul]
    ring
  map_smul' c D := by
    simp only [poly,along,map_add,eval_mul,AddMonoidHom.smul_apply,smul_eq_mul,
      RingHom.id_apply]
    ring

theorem dual (hg : Gen A x y) (hl : Length A e) (hf : y^4 = p.poly φ x y)
    (hD : Leibniz D)
    (ht : ∀ L, Null p x y L → L ((p.along D).poly φ x y) = 0) : Lifts A D := by
  let J : Submodule ℂ A.carrier :=
    { carrier := {z | ∃ u ∈ maximal A, ∃ v ∈ maximal A, z = p.dx x y*u+p.dy x y*v}
      zero_mem' := ⟨_,Ideal.zero_mem _,_,Ideal.zero_mem _,by simp⟩
      add_mem' := by
        rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨s,hs,t,ht,rfl⟩
        exact ⟨_,Ideal.add_mem _ hu hs,_,Ideal.add_mem _ hv ht,by ring⟩
      smul_mem' := by
        rintro c _ ⟨u,hu,v,hv,rfl⟩
        exact ⟨_,Ideal.mul_mem_left _ (φ c) hu,_,Ideal.mul_mem_left _ (φ c) hv,
          by rw [Algebra.smul_def];ring⟩ }
  have hm : -(p.along D).poly φ x y ∈ J := by
    by_contra hh
    obtain ⟨L,he,hL⟩ := Submodule.exists_le_ker_of_notMem hh
    have hn : Null p x y L := by
      constructor
      · intro u hu
        exact hL (show _ ∈ J from ⟨_,hu,_,Ideal.zero_mem _,by simp⟩)
      intro v hv
      exact hL (show _ ∈ J from ⟨_,Ideal.zero_mem _,_,hv,by simp⟩)
    exact he (by rw [map_neg,ht L hn,neg_zero])
  obtain ⟨u,hu,v,hv,he⟩ := hm
  apply lift hg hl hf hD hu hv
  rw [add_assoc,← he,add_neg_cancel]

theorem upper (hg : Gen A x y) (hl : Length A e) (h8 : maximal A^8 = ⊥)
    (hf : y^4 = p.poly φ x y) : OneDirection A := by
  have reduce (L) (hL : Null p x y L) := equations hg h8 hL hf
  rcases p.constraint with ⟨n,m,h⟩|⟨t,h⟩
  · let z := x^n*y^m
    have cut (D) (hD : Leibniz D) (L) (hL : Null p x y L) (hz : L z = 0) :=
      readout.mp (h _ _ hD (reduce L hL) hz)
    by_cases ho : ∃ U, Null p x y U ∧ U z ≠ 0
    · obtain ⟨U,hU,hu⟩ := ho
      apply equation (p.functional x y U)
      intro D hD he
      change U ((p.along D).poly φ x y) = 0 at he
      apply dual hg hl hf hD
      intro L hL
      let V := U z • L-L z • U
      have hV : Null p x y V := by
        constructor
        · intro u h
          simp [V,hL.1 _ h,hU.1 _ h]
        intro v h
        simp [V,hL.2 _ h,hU.2 _ h]
      have hh := cut D hD V hV (by simp [V,mul_comm])
      simpa [V,he,hu] using hh
    push_neg at ho
    exact equation 0 fun D hD _ ↦ dual hg hl hf hD fun L hL ↦ cut _ hD _ hL (ho L hL)
  exact equation t fun D hD hd ↦ dual hg hl hf hD fun L hL ↦
    readout.mp (h _ _ hD (reduce L hL) hd)
end Jet
end HilbertModality.Binary.Four
