import HilbertModality.QuarticObstructions

/-! The depressed quartic jet and the lift criterion for its derivations. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {k e : ℕ} {D : ℂ →+ ℂ} {u v : A.carrier}
local notation (name := phiQJPoly) "φ" => algebraMap ℂ A.carrier

/-- The coefficients of the three successive homogeneous terms in a depressed quartic. -/
structure Jet where
  a : ℂ
  b : ℂ
  c : ℂ
  f : ℂ
  g : ℂ
  h : ℂ
  i : ℂ
  j : ℂ
  k : ℂ

namespace Jet
def poly (p : Jet) {R : Type} [CommRing R] (ψ : ℂ →+* R) (x y : R) :=
  ψ p.a*(x^3*y^2)+ψ p.b*(x^4*y^1)+ψ p.c*(x^5*y^0)+
  (ψ p.f*(x^4*y^2)+ψ p.g*(x^5*y^1)+ψ p.h*(x^6*y^0))+
  (ψ p.i*(x^5*y^2)+ψ p.j*(x^6*y^1)+ψ p.k*(x^7*y^0))

def along (p : Jet) (D : ℂ →+ ℂ) : Jet :=
  ⟨D p.a,D p.b,D p.c,D p.f,D p.g,D p.h,D p.i,D p.j,D p.k⟩

def dx (p : Jet) (x y : A.carrier) :=
  φ (3*p.a)*(x^2*y^2)+φ (4*p.b)*(x^3*y^1)+φ (5*p.c)*(x^4*y^0)+
  (φ (4*p.f)*(x^3*y^2)+φ (5*p.g)*(x^4*y^1)+φ (6*p.h)*(x^5*y^0))+
  (φ (5*p.i)*(x^4*y^2)+φ (6*p.j)*(x^5*y^1)+φ (7*p.k)*(x^6*y^0))

def dy (p : Jet) (x y : A.carrier) :=
  φ (2*p.a)*(x^3*y^1)+φ p.b*(x^4*y^0)+
  (φ (2*p.f)*(x^4*y^1)+φ p.g*(x^5*y^0))+
  (φ (2*p.i)*(x^5*y^1)+φ p.j*(x^6*y^0))-φ 4*(x^0*y^3)

def Values (p : Jet) (z : ℕ → ℕ → ℂ) :=
  Polar p.a p.b p.c p.f p.g p.h p.i p.j p.k (z 3 2) (z 4 1) (z 5 0)
    (z 4 2) (z 5 1) (z 6 0) (z 5 2) (z 6 1) (z 7 0) (z 2 3) (z 3 3)

def Action (p : Jet) (z : ℕ → ℕ → ℂ) (D : ℂ →+ ℂ) :=
  Test p.a p.b p.c p.f p.g p.h p.i p.j p.k (z 3 2) (z 4 1) (z 5 0)
    (z 4 2) (z 5 1) (z 6 0) (z 5 2) (z 6 1) (z 7 0) D

theorem constraint (p : Jet) :
    (∃ n m, ∀ z D, Leibniz D → Values p z → z n m = 0 → Action p z D) ∨
    ∃ t : Constraint, ∀ z D, Leibniz D → Values p z → t D = 0 → Action p z D := by
  rcases p with ⟨a,b,c,f,g,h,i,j,k⟩
  simp only [Values,Action]
  by_cases hc : c = 0
  case neg => exact .inl ⟨3,2,fun _ _ _ o ↦ o.c5 hc⟩
  subst c
  by_cases hb : b = 0
  case neg => exact .inl ⟨6,0,fun _ _ _ o ↦ o.b4 hb⟩
  subst b
  by_cases ha : a = 0
  · subst a
    left
    by_cases hh : h = 0
    case neg => exact ⟨4,2,fun _ _ _ o ↦ o.c6 hh⟩
    subst h
    by_cases hg : g = 0
    case neg => exact ⟨7,0,fun _ _ _ o ↦ o.b5 hg⟩
    subst g
    by_cases hf : f = 0
    case neg => exact ⟨6,1,fun _ _ _ o ↦ o.a4 hf⟩
    subst f
    exact ⟨5,2,fun _ _ _ o ↦ o.last⟩
  by_cases hr : a*a+4*h = 0
  · exact .inl ⟨7,0,fun _ _ hD o hK ↦ o.a3 ha hr hK hD⟩
  right
  refine ⟨rate h-(rate a+rate a),?_⟩
  intro z D hD o he
  apply o.nonresonant ha hr hD (recover D a).symm
  simp only [LinearMap.sub_apply,LinearMap.add_apply,sub_eq_zero] at he
  rw [show 2*rate a D = rate h D by rw [he];ring,recover]

variable {p : Jet}

theorem deformed (hD : Leibniz D) (hf : y^4 = p.poly φ x y)
    (he : (p.along D).poly φ x y+p.dx x y*u+p.dy x y*v = 0) :
    tau A y v^4 = p.poly (twisted A hD) (tau A x u) (tau A y v) := by
  have hf' (c : ℂ) : (twisted A hD c).fst = φ c := rfl
  have hs' (c : ℂ) : (twisted A hD c).snd = φ (D c) := rfl
  apply TrivSqZeroExt.ext
  · simpa only [poly,fst_pow,fst_mul,fst_add,hf'] using hf
  simp only [poly,snd_pow,snd_mul,snd_add,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op,fst_mul,fst_pow,hf',hs',nsmul_eq_mul,tau]
  norm_num [poly,dx,dy,along,map_ofNat] at he ⊢
  linear_combination -he

theorem lift (hg : Gen A x y) (hl : Length A e) (hf : y^4 = p.poly φ x y)
    (hD : Leibniz D) (hu : u ∈ maximal A) (hv : v ∈ maximal A)
    (he : (p.along D).poly φ x y+p.dx x y*u+p.dy x y*v = 0) : Lifts A D := by
  have hd : finrank ℂ A.carrier = cardinal e 0 4 := by
    rw [hl.dim]
    simp [cardinal,Fin.sum_univ_succ]
    have := hl.large
    omega
  apply binary hg hl.cut hd hD u v
  refine bounded (C := fun _ j ↦ j)
    (stops hl.cut (Deep.start hg.left hu) (Deep.start hg.right hv)) ?_
  let X := tau A x u
  let Y := tau A y v
  let K := Descending (twisted A hD) X Y 0 4 e (fun _ j ↦ j)
  have ht (c : ℂ) (i j : ℕ) (hj : j < 4) :
      K (twisted A hD c*(X^i*Y^j)) := .mul _ (.term _ _ (by intros;omega))
  rw [pow_zero,one_mul,deformed hD hf he]
  unfold poly
  repeat' first | apply Descending.add | apply ht | decide
end Jet
end HilbertModality.Binary.Four
