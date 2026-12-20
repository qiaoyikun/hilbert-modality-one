import HilbertModality.PencilOutputDerivatives

/-! Choose the three transverse coordinates using the unmarked pencil. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {e : ℕ}
local notation (name := phiUFCoordinate) "φ" => algebraMap ℂ A.carrier
variable {Q T : Mat} {a : Vec 3}
open Conics

structure Passive (A : LocalModel) (e : ℕ) (x : A.carrier) (Y : Fin 3 → A.carrier)
    (w : A.carrier) (a : Vec 3) (Q T : Mat) : Prop extends Frame A e x (Y 0) (Y 1) (Y 2) w where
  ww : w^2 = 0
  xy : ∀ i, x*Y i = algebraMap ℂ A.carrier (a i)*w
  yw : ∀ i, Y i*w = 0
  yy : ∀ i j, Y i*Y j =
    algebraMap ℂ A.carrier (Q i j)*w+algebraMap ℂ A.carrier (T i j)*x^e
  symm : ∀ i j, Q i j = Q j i
  stable : Stable Q T

def combine (y z v : A.carrier) : V →ₗ[ℂ] A.carrier where
  toFun s := φ s.1*y+φ s.2.1*z+φ s.2.2*v
  map_add' := by intros;simp [map_add];ring
  map_smul' := by intros;simp [Algebra.smul_def,map_mul,smul_eq_mul];ring

theorem changeGen (h : Gen A x y z v) (g : V ≃ₗ[ℂ] V) :
    Gen A x (combine y z v (g (axis 0))) (combine y z v (g (axis 1)))
      (combine y z v (g (axis 2))) := by
  let M := (combine (A := A) y z v).comp g.toLinearMap
  have mem (i) : M (axis i) ∈ maximal A :=
    Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.mid)
      (Ideal.mul_mem_left _ _ h.right)) (Ideal.mul_mem_left _ _ h.last)
  refine ⟨h.left,mem _,mem _,mem _,?_⟩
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
  obtain ⟨i,j,k,o,rfl⟩ := h.write _ hu
  refine ⟨i,j*p+k*a+o*l,j*q+k*b+o*m,j*r+k*c+o*t,?_⟩
  change i*x+_*M (axis 0)+_*M (axis 1)+_*M (axis 2) = _
  linear_combination j*h₁ + k*h₂ + o*h₃

def six (a b c d f h : ℂ) : Form :=
  LinearMap.mk₂ ℂ (fun s t : V ↦
    a*s.1*t.1+b*(s.1*t.2.1+s.2.1*t.1)+c*(s.1*t.2.2+s.2.2*t.1)+
    d*s.2.1*t.2.1+f*(s.2.1*t.2.2+s.2.2*t.2.1)+h*s.2.2*t.2.2)
    (by intros;simp;ring) (by intros;simp [smul_eq_mul];ring)
    (by intros;simp;ring) (by intros;simp [smul_eq_mul];ring)

theorem six_symm (a b c d f h : ℂ) (s t : V) :
    six a b c d f h s t = six a b c d f h t s := by simp [six];ring

theorem forms (h : Stem A e x y z v w) {a b c : ℂ} (hy : y*w = 0) (hz : z*w = 0)
    (hv : v*w = 0) (h₁ : x*y = φ a*w) (h₂ : x*z = φ b*w) (h₃ : x*v = φ c*w) :
    ∃ B C : Form, (∀ s t, B s t = B t s) ∧ (∀ s t, C s t = C t s) ∧
      ∀ s t, combine y z v s*combine y z v t = φ (B s t)*w + φ (C s t)*x^e := by
  have pair {u t} {a : ℂ} (hu : u ∈ maximal A) (ht : t ∈ maximal A)
      (hw : t*w = 0) (hx : x*u = φ a*w) :=
    h.pair (u*t) (by rw [sq];exact Ideal.mul_mem_mul hu ht)
      (by linear_combination t*hx+φ a*hw)
  obtain ⟨p,a',hp⟩ := pair h.gen.mid h.gen.mid hy h₁
  obtain ⟨q,b',hq⟩ := pair h.gen.mid h.gen.right hz h₁
  obtain ⟨r,c',hr⟩ := pair h.gen.mid h.gen.last hv h₁
  obtain ⟨s,d',hs⟩ := pair h.gen.right h.gen.right hz h₂
  obtain ⟨u,f',hu⟩ := pair h.gen.right h.gen.last hv h₂
  obtain ⟨l,h',hl⟩ := pair h.gen.last h.gen.last hv h₃
  refine ⟨six p q r s u l,six a' b' c' d' f' h',six_symm _ _ _ _ _ _,
    six_symm _ _ _ _ _ _,?_⟩
  intro i j
  simp [combine,six,map_mul,map_add]
  linear_combination φ i.1*φ j.1*hp + (φ i.1*φ j.2.1+φ i.2.1*φ j.1)*hq +
    (φ i.1*φ j.2.2+φ i.2.2*φ j.1)*hr + φ i.2.1*φ j.2.1*hs +
    (φ i.2.1*φ j.2.2+φ i.2.2*φ j.2.1)*hu + φ i.2.2*φ j.2.2*hl

theorem passive (h : Stem A e x y z v w) (hd : finrank ℂ A.carrier = e+1+4)
    {a b c : ℂ} (hy : y*w = 0) (hz : z*w = 0) (hv : v*w = 0)
    (h₁ : x*y = φ a*w) (h₂ : x*z = φ b*w) (h₃ : x*v = φ c*w) :
    ∃ Y u Q T, Passive A e x Y w u Q T := by
  obtain ⟨B,C,hb,hc,hh⟩ := forms h hy hz hv h₁ h₂ h₃
  obtain ⟨g,he⟩ := stabilize B C hb hc
  let f (s : V) := s.1*a+s.2.1*b+s.2.2*c
  refine ⟨fun i ↦ combine y z v (g (axis i)),fun i ↦ f (g (axis i)),_,_,
    ⟨changeGen h.gen g,hd,h.cut,h.len,h.xw⟩,h.ann,?_,?_,fun _ _ ↦ hh _ _,
    symm_matrix hb g,he⟩
  · intro i
    simp [combine,f]
    linear_combination φ (g (axis i)).1*h₁ + φ (g (axis i)).2.1*h₂ + φ (g (axis i)).2.2*h₃
  intro i
  simp [combine]
  linear_combination φ (g (axis i)).1*hy + φ (g (axis i)).2.1*hz + φ (g (axis i)).2.2*hv
end HilbertModality.Quartet.Tail
