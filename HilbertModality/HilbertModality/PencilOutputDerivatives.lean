import HilbertModality.MarkedPencil

/-! Differentiating a pair in the finite list of unmarked pencils. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y : A.carrier} {D : ℂ →+ ℂ}
local notation (name := phiUFOutput) "φ" => algebraMap ℂ A.carrier
variable {α β : ℂ}
open Conics

def axis : Fin 3 → V := ![(1,0,0),(0,1,0),(0,0,1)]

theorem expandLin {U : Type} [AddCommGroup U] [Module ℂ U] (f : V →ₗ[ℂ] U) (s : V) :
    f s = s.1 • f (axis 0)+s.2.1 • f (axis 1)+s.2.2 • f (axis 2) := by
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  simp [axis,smul_eq_mul]

theorem outEq (k : W ≃ₗ[ℂ] W) (s : W) :
    k s = s.1 • k (1,0)+s.2 • k (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  simp [smul_eq_mul]

theorem deriv_matrix (k : W ≃ₗ[ℂ] W) (hD : Leibniz D) :
    ∃ α β γ δ : ℂ, ∀ s : W, D s.1 = 0 → D s.2 = 0 →
      D (k s).1 = α*(k s).1+β*(k s).2 ∧ D (k s).2 = γ*(k s).1+δ*(k s).2 := by
  let u := k (1,0)
  let v := k (0,1)
  let p := k.symm (1,0)
  let q := k.symm (0,1)
  refine ⟨p.1*D u.1+p.2*D v.1,q.1*D u.1+q.2*D v.1,
    p.1*D u.2+p.2*D v.2,q.1*D u.2+q.2*D v.2,?_⟩
  intro s hs ht
  have he : s = (k s).1 • p+(k s).2 • q := by
    simpa only [LinearEquiv.symm_apply_apply] using outEq k.symm (k s)
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at he
  have h₁ : D (k s).1 = s.1*D u.1+s.2*D v.1 := by
    rw [outEq k]
    simp [hD _ _,u,v,smul_eq_mul,hs,ht]
  have h₂ : D (k s).2 = s.1*D u.2+s.2*D v.2 := by
    rw [outEq k]
    simp [hD _ _,u,v,smul_eq_mul,hs,ht]
  exact ⟨by linear_combination h₁+D u.1*he.1+D v.1*he.2,
    by linear_combination h₂+D u.2*he.1+D v.2*he.2⟩

def Fixed (D : ℂ →+ ℂ) (s : V) := D s.1 = 0 ∧ D s.2.1 = 0 ∧ D s.2.2 = 0

theorem fixed_axis (hD : Leibniz D) (i : Fin 3) : Fixed D (axis i) := by
  fin_cases i <;> simp [Fixed,axis,hD.one]

theorem Fixed.add {x y : V} (hx : Fixed D x) (hy : Fixed D y) : Fixed D (x+y) := by
  simp [Fixed,hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2]

theorem Fixed.model_zero (hD : Leibniz D) (k : Code) {s : V} (h : Fixed D s) :
    D (model k s).1 = 0 ∧ D (model k s).2 = 0 := by
  have hb (b) : D (bit b) = 0 := by cases b <;> simp [bit,hD.one]
  obtain ⟨a,b,c,d,e,f,g,i⟩ := k
  obtain ⟨x,y,z⟩ := s
  obtain ⟨hx,hy,hz⟩ : D x = 0 ∧ D y = 0 ∧ D z = 0 := h
  simp [model,pow_two,hD _ _,hb,hx,hy,hz]

def matrix (B : Form) (g : V ≃ₗ[ℂ] V) : Mat :=
  Matrix.of fun i j ↦ B (g (axis i)) (g (axis j))

theorem symm_matrix {B : Form} (h : ∀ x y, B x y = B y x) (g : V ≃ₗ[ℂ] V)
    (i j : Fin 3) : matrix B g i j = matrix B g j i := h _ _

theorem polarized {B C : Form} {g : V ≃ₗ[ℂ] V} (hD : Leibniz D)
    (hb : ∀ x y, B x y = B y x) (hc : ∀ x y, C x y = C y x)
    (hh : ∀ x, Fixed D x → D (B (g x) (g x)) = α*B (g x) (g x)+β*C (g x) (g x)) :
    ∀ i j, D (matrix B g i j) = α*matrix B g i j+β*matrix C g i j := by
  intro i j
  have he := hh _ ((fixed_axis hD i).add (fixed_axis hD j))
  simp only [map_add,LinearMap.add_apply,hb (g (axis j)) (g (axis i)),
    hc (g (axis j)) (g (axis i))] at he
  simp only [matrix,Matrix.of_apply]
  linear_combination (he-hh _ (fixed_axis hD i)-hh _ (fixed_axis hD j))/2

theorem stabilize (B C : Form) (hb : ∀ x y, B x y = B y x) (hc : ∀ x y, C x y = C y x) :
    ∃ g : V ≃ₗ[ℂ] V, Stable (matrix B g) (matrix C g) := by
  obtain ⟨k,g,f,hf⟩ := pencil B C hb hc
  refine ⟨g,fun D hD ↦ ?_⟩
  obtain ⟨a,b,c,d,he⟩ := deriv_matrix f hD
  have hu (s) (hs : Fixed D s) := he _ (hs.model_zero hD k).1 (hs.model_zero hD k).2
  simp only [← hf] at hu
  refine ⟨a,b,c,d,polarized hD hb hc (fun s hs ↦ (hu s hs).1),?_⟩
  have ht := polarized (α := d) (β := c) (g := g) hD hc hb
    (fun s hs ↦ (hu s hs).2.trans (add_comm _ _))
  exact fun i j ↦ (ht i j).trans (add_comm _ _)
end HilbertModality.Quartet.Tail
