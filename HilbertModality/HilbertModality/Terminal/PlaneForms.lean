import HilbertModality.CubicLines

section TernaryVertices

/-!
# Projective labels for plane cubics

The singular irreducible member of the regular family has parameter
`some (-27/4)`. The parameter records [A³ : B²] in short Weierstrass form.
-/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

open scoped Classical

inductive Vertex where
  | pure
  | double
  | concurrent
  | triangle
  | tangent
  | secant
  | cusp
  | regular (t : Option ℂ)

def node := Vertex.regular (some (-27/4))

def weier (a b : ℂ) (v : V) : ℂ :=
  v.1^2*v.2.2 + v.2.1^3 + a*v.2.1*v.2.2^2 + b*v.2.2^3

def A : Option ℂ → ℂ
  | none => 1
  | some t => t

def B : Option ℂ → ℂ
  | none => 0
  | some t => if t = 0 then 1 else t

def Vertex.form : Vertex → V → ℂ
  | .pure => fun v => v.2.2^3
  | .double => fun v => v.1^2*v.2.2
  | .concurrent => fun v => v.1^2*v.2.2 + v.2.2^3
  | .triangle => fun v => v.1*v.2.1*v.2.2
  | .tangent => fun v => v.1^2*v.2.2 + v.2.1*v.2.2^2
  | .secant => fun v => v.1*v.2.1*v.2.2 + v.2.2^3
  | .cusp => weier 0 0
  | .regular t => weier (A t) (B t)

theorem Vertex.nonzero (v : Vertex) : v.form ≠ 0 := by
  intro h
  have hh := congrFun h (1,1,1)
  have hi := congrFun h (0,1,0)
  cases v <;> norm_num [form,weier] at hh hi

def Equivalent (F G : V → ℂ) : Prop :=
  ∃ (L : V ≃ₗ[ℂ] V) (c : ℂ), c ≠ 0 ∧ ∀ v, F (L v) = c*G v

variable {F G J : V → ℂ}

theorem Equivalent.refl (F : V → ℂ) : Equivalent F F :=
  ⟨LinearEquiv.refl _ _,1,one_ne_zero,fun _ ↦ (one_mul _).symm⟩

theorem Equivalent.trans (h : Equivalent F G) (h' : Equivalent G J) :
    Equivalent F J := by
  obtain ⟨L,a,ha,hL⟩ := h
  obtain ⟨M,b,hb,hM⟩ := h'
  refine ⟨M.trans L,a*b,mul_ne_zero ha hb,fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,hL,hM,mul_assoc]

theorem Equivalent.symm (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨L,a,ha,hL⟩ := h
  refine ⟨L.symm,a⁻¹,inv_ne_zero ha,fun v ↦ ?_⟩
  have hv := hL (L.symm v)
  rw [LinearEquiv.apply_symm_apply] at hv
  rw [hv,inv_mul_cancel_left₀ ha]

theorem via {m : V → V} {a : ℂ} (hm : InvertibleMap m)
    (ha : a ≠ 0) (he : ∀ v, F (m v) = a*G v) : Equivalent F G := by
  obtain ⟨L,hL⟩ := hm
  exact ⟨L,a,ha,fun v ↦ by rw [hL,he]⟩

def Listed (F : V → ℂ) : Prop := F = 0 ∨ ∃ v : Vertex, Equivalent F v.form

theorem Equivalent.pull (h : Equivalent F G) (hg : Listed G) : Listed F := by
  rcases hg with rfl | ⟨v,hv⟩
  · left
    obtain ⟨L,a,_,hL⟩ := h
    ext v
    obtain ⟨x,rfl⟩ := L.surjective v
    simp [hL]
  exact .inr ⟨v,h.trans hv⟩

theorem move {m : V → V} (hm : InvertibleMap m)
    (he : ∀ x y z, F (m (x,y,z)) = G (x,y,z)) (hg : Listed G) : Listed F := by
  refine (via hm one_ne_zero (F := F) (G := G) ?_).pull hg
  rintro ⟨x,y,z⟩
  rw [he,one_mul]

end TerminalGeometry.TernaryCubic

noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

theorem diag (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    InvertibleMap (fun v : V ↦ (a*v.1,b*v.2.1,c*v.2.2)) := by
  simpa using Conics.triangular ha hb hc 0 0

theorem swapXY : InvertibleMap (fun v : V ↦ (v.2.1,v.1,v.2.2)) := by
  apply gl
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at *
    exact ⟨h.2.1,h.1,h.2.2⟩

theorem swapXZ : InvertibleMap (fun v : V ↦ (v.2.2,v.2.1,v.1)) := by
  apply gl
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at *
    exact ⟨h.2.2,h.2.1,h.1⟩

theorem swapYZ : InvertibleMap (fun v : V ↦ (v.1,v.2.2,v.2.1)) := by
  apply gl
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at *
    exact ⟨h.1,h.2.2,h.2.1⟩

theorem solvePow (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ, t ≠ 0 ∧ a*t^n = b := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (b/a) hn
  have he : a*t^n = b := by rw [ht,mul_div_cancel₀ _ ha]
  refine ⟨t,?_,he⟩
  rintro rfl
  simp [zero_pow hn.ne',Ne.symm hb] at he

theorem split :
    InvertibleMap (fun v : V ↦ ((v.1+v.2.1)/2,(v.1-v.2.1)/2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; constructor <;> ring
  · intros; simp [Prod.ext_iff,smul_eq_mul]; constructor <;> ring
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h ⊢
    obtain ⟨u,v,hz⟩ := h
    exact ⟨by linear_combination u/2+v/2,by linear_combination u/2-v/2,hz⟩

end TerminalGeometry.TernaryCubic

end

end

end TernaryVertices

section NodalMember

noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

open scoped Classical

theorem weighted (a b : ℂ) (hc : c ≠ 0) :
    Equivalent (weier a b) (weier (a*c^4) (b*c^6)) := by
  refine via (diag one_ne_zero hc (pow_ne_zero 3 hc)) (pow_ne_zero 3 hc) ?_
  intro v
  simp only [weier]
  ring

def parameter (a b : ℂ) : Option ℂ := if b = 0 then none else some (a^3/b^2)

theorem parameter_spec (t : Option ℂ) : parameter (A t) (B t) = t := by
  cases t with
  | none => simp [parameter,B]
  | some t =>
    by_cases ht : t = 0
    · simp [A,B,parameter,ht]
    simp [A,B,parameter,ht]
    field_simp; ring

theorem AB_ne (t : Option ℂ) : A t ≠ 0 ∨ B t ≠ 0 := by
  cases t with
  | none => simp [A]
  | some t => by_cases ht : t = 0 <;> simp [A,B,ht]

theorem normalize (h : a ≠ 0 ∨ b ≠ 0) :
    Equivalent (weier a b) (Vertex.regular (parameter a b)).form := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_ne_iff.mpr hb)
    obtain ⟨r,hr,he⟩ := solvePow ha one_ne_zero (show 0 < 4 by decide)
    simpa [Vertex.form,A,B,parameter,hb,he] using weighted a b hr
  by_cases ha : a = 0
  · obtain ⟨r,hr,he⟩ := solvePow hb one_ne_zero (show 0 < 6 by decide)
    simpa [Vertex.form,A,B,parameter,hb,ha,he] using weighted a b hr
  obtain ⟨r,hr,he⟩ := solvePow hb ha (show 0 < 2 by decide)
  have ht := div_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb)
  have he' : a*r^4 = a^3/b^2 := by rw [← he]; field_simp; ring
  have he'' : b*r^6 = a^3/b^2 := by rw [← he]; field_simp; ring
  simpa [Vertex.form,A,B,parameter,hb,ht,he',he''] using weighted a b hr

theorem weier_listed (a b : ℂ) : Listed (weier a b) := by
  by_cases h : a ≠ 0 ∨ b ≠ 0
  · exact .inr ⟨_,normalize h⟩
  push_neg at h
  rw [h.1,h.2]
  exact .inr ⟨.cusp,Equivalent.refl _⟩

end TerminalGeometry.TernaryCubic

noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

/-- A second chart, adapted to a singular point with distinct tangents. -/
def crossing (d g : ℂ) (v : V) : ℂ := v.1*v.2.1*v.2.2 + d*v.2.1^3 + g*v.2.2^3

theorem nodeBasis : InvertibleMap (fun v : V ↦
    (3*v.2.1-3*v.2.2/4,v.2.1/2+v.2.2/24+v.1,v.2.1/2+v.2.2/24-v.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h ⊢
    obtain ⟨u,v,w⟩ := h
    exact ⟨by linear_combination v/2-w/2,by linear_combination u/12+3*v/4+3*w/4,
      by linear_combination -u+3*v+3*w⟩

theorem node_equiv : Equivalent (crossing 1 1) node.form := by
  have h : Equivalent (crossing 1 1) (weier (-1/48) (-1/864)) := by
    apply via nodeBasis one_ne_zero
    intro v
    simp only [crossing,weier]
    ring
  apply h.trans
  have he : parameter (-1/48) (-1/864) = some (-27/4) := by norm_num [parameter]
  unfold node
  rw [← he]
  apply normalize
  left
  norm_num

theorem crossing_right (g : ℂ) : Listed (crossing 0 g) := by
  by_cases hg : g = 0
  · refine .inr ⟨.triangle,via (shear 0 0 0) one_ne_zero ?_⟩
    intro v
    simp [crossing,Vertex.form,hg]
  refine .inr ⟨.secant,via (diag hg one_ne_zero one_ne_zero) hg ?_⟩
  intro v
  simp only [crossing,Vertex.form]
  ring

theorem crossing_listed (d g : ℂ) : Listed (crossing d g) := by
  by_cases hd : d = 0
  · exact hd ▸ crossing_right g
  by_cases hg : g = 0
  · refine move swapYZ ?_ (crossing_right d)
    intros
    simp only [crossing,hg]
    ring
  obtain ⟨s,hs,he⟩ := solvePow hd hg (show 0 < 3 by decide)
  obtain ⟨t,hf⟩ := solve hs g
  have ht : t ≠ 0 := by intro hz; simp [hz] at hf; exact hg hf
  refine .inr ⟨node,Equivalent.trans (via (diag ht hs one_ne_zero) hg ?_) node_equiv⟩
  rintro ⟨x,y,z⟩
  simp only [crossing]
  linear_combination y^3*he - x*y*z*hf

end TerminalGeometry.TernaryCubic

end

end

end NodalMember

section TernaryList

noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

theorem axis (ha : a ≠ 0) (g : ℂ) : Listed (cubic a 0 0 0 0 0 g) := by
  by_cases hg : g = 0
  · refine .inr ⟨.double,via (shear 0 0 0) ha ?_⟩
    intro v
    simp [cubic,Vertex.form,hg,mul_assoc]
  obtain ⟨s,hs,he⟩ := solvePow ha hg (show 0 < 2 by decide)
  refine .inr ⟨.concurrent,via (diag hs one_ne_zero one_ne_zero) hg ?_⟩
  rintro ⟨x,y,z⟩
  simp only [cubic,Vertex.form]
  linear_combination x^2*z*he

theorem double_contact (ha : a ≠ 0) (hf : f ≠ 0) (g : ℂ) :
    Listed (cubic a 0 0 0 0 f g) := by
  obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hf) g
  have h : Listed (cubic a 0 0 0 0 f 0) := by
    obtain ⟨t,ht⟩ := solve hf a
    have hne : t ≠ 0 := by intro hz; simp [hz] at ht; exact ha ht
    refine .inr ⟨.tangent,via (diag one_ne_zero hne one_ne_zero) ha ?_⟩
    intro v
    simp only [cubic,Vertex.form,ht]
    ring
  refine move (shear 0 0 s) ?_ h
  intros; simp only [cubic]; ring

theorem split_crossing (g : ℂ) : Listed (cubic 1 0 0 0 (-1) 0 g) := by
  refine move split ?_ (crossing_right g)
  intros; simp only [cubic,crossing]; ring

theorem line_conic (ha : a ≠ 0) (e f g : ℂ) : Listed (cubic a 0 0 0 e f g) := by
  by_cases he : e = 0
  · subst e
    by_cases hf : f = 0
    · subst f; exact axis ha _
    exact double_contact ha hf _
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-2:ℂ) ≠ 0 by norm_num) he) f
  have h : Listed (cubic a 0 0 0 e 0 (g-e*u^2)) := by
    obtain ⟨s,hs,hp⟩ := solvePow ha one_ne_zero (show 0 < 2 by decide)
    obtain ⟨t,ht,hq⟩ := solvePow he (show (-1:ℂ) ≠ 0 by norm_num) (show 0 < 2 by decide)
    refine move (diag hs ht one_ne_zero) ?_ (split_crossing (g-e*u^2))
    intro x y z
    simp only [cubic]
    linear_combination x^2*z*hp + y^2*z*hq
  refine move (shear 0 0 u) ?_ h
  intros; simp only [cubic]; ring

end TerminalGeometry.TernaryCubic

noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

theorem depressed (ha : a ≠ 0) (hd : d ≠ 0) (f g : ℂ) :
    Listed (cubic a 0 0 d 0 f g) := by
  obtain ⟨s,hs,hp⟩ := solvePow ha one_ne_zero (show 0 < 2 by decide)
  obtain ⟨t,ht,hq⟩ := solvePow hd one_ne_zero (show 0 < 3 by decide)
  refine move (diag hs ht one_ne_zero) ?_ (weier_listed (f*t) g)
  intro x y z
  simp only [cubic,weier]
  linear_combination x^2*z*hp + y^3*hq

theorem branchA (ha : a ≠ 0) (d e f g : ℂ) :
    Listed (cubic a 0 0 d e f g) := by
  by_cases hd : d = 0
  · subst d; exact line_conic ha _ _ _
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-3:ℂ) ≠ 0 by norm_num) hd) e
  refine move (shear 0 0 u) ?_ (depressed ha hd (f-3*d*u^2) (g+f*u-2*d*u^3))
  intros; simp only [cubic]; ring

theorem branchB (hb : b ≠ 0) (c d e f g : ℂ) :
    Listed (cubic 0 b c d e f g) := by
  have aux (E F G : ℂ) : Listed (cubic 0 b 0 d E F G) := by
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hb) E
    obtain ⟨t,rfl⟩ := solve (neg_ne_zero.mpr hb) F
    have h : Listed (cubic 0 b 0 d 0 0 G) := by
      refine move (diag (inv_ne_zero hb) one_ne_zero one_ne_zero) ?_ (crossing_listed d G)
      intros; simp [cubic,crossing,← mul_assoc,hb]
    refine move (shear s t 0) ?_ h
    intros; simp only [cubic]; ring
  obtain ⟨u,rfl⟩ := solve (neg_ne_zero.mpr hb) c
  refine move (shear 0 0 u) ?_ (aux (e+3*d*u) (f+2*e*u+3*d*u^2)
    (g+f*u+e*u^2+d*u^3))
  intros; simp only [cubic]; ring

theorem branchC (hc : c ≠ 0) (d e f g : ℂ) :
    Listed (cubic 0 0 c d e f g) := by
  have aux (E F G : ℂ) (h : Listed (cubic 0 0 c d E 0 0)) :
      Listed (cubic 0 0 c d E F G) := by
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hc) F
    obtain ⟨t,rfl⟩ := solve (neg_ne_zero.mpr hc) G
    refine move (shear s t 0) ?_ h
    intros; simp only [cubic]; ring
  by_cases hd : d = 0
  · apply aux
    by_cases he : e = 0
    · refine move swapXZ ?_ (axis hc 0)
      intros; simp only [cubic,he,hd]; ring
    refine move swapXY ?_ (double_contact he hc 0)
    intros; simp only [cubic,hd]; ring
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-3:ℂ) ≠ 0 by norm_num) hd) e
  refine move (shear 0 0 u) ?_ (aux 0 (f-3*d*u^2) (g+f*u-2*d*u^3) ?_)
  · intros; simp only [cubic]; ring
  refine move swapXZ ?_ (depressed hc hd 0 0)
  intros; simp only [cubic]; ring

end TerminalGeometry.TernaryCubic

noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

open Polynomial in
theorem cubic_root (hd : d ≠ 0) (e f g : ℂ) :
    ∃ s : ℂ, d*s^3+e*s^2+f*s+g = 0 := by
  let p : Polynomial ℂ := C d*Polynomial.X^3 + C e*Polynomial.X^2 +
    C f*Polynomial.X^1 + C g
  have hu : p.degree ≠ 0 := by
    intro h
    have hn := coeff_eq_zero_of_degree_lt (p := p) (n := 3) (by rw [h]; norm_num)
    simp only [p,coeff_add,coeff_C_mul_X_pow,coeff_C] at hn
    norm_num at hn
    exact hd hn
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root p hu
  rw [Polynomial.IsRoot] at hs
  refine ⟨s,?_⟩
  simpa only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X,pow_one] using hs

theorem with_factor (e f g : ℂ) : Listed (cubic 0 0 0 0 e f g) := by
  by_cases he : e = 0
  · subst e
    by_cases hf : f = 0
    · subst f
      by_cases hg : g = 0
      · left; ext v; simp [cubic,hg]
      refine .inr ⟨.pure,via (shear 0 0 0) hg ?_⟩
      intro v; simp [Vertex.form,cubic]
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hf) g
    refine move (shear 0 0 s) ?_ (show Listed (cubic 0 0 0 0 0 f 0) from ?_)
    · intros; simp only [cubic]; ring
    refine move swapYZ ?_ (show Listed (cubic 0 0 0 0 f 0 0) from ?_)
    · intros; simp only [cubic]; ring
    refine move swapXY ?_ (axis hf 0)
    intros; simp only [cubic]; ring
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-2:ℂ) ≠ 0 by norm_num) he) f
  refine move (shear 0 0 u) ?_ (show Listed (cubic 0 0 0 0 e 0 (g-e*u^2)) from ?_)
  · intros; simp only [cubic]; ring
  refine move swapXY ?_ (axis he (g-e*u^2))
  intros; simp only [cubic]; ring

theorem binary_listed (d e f g : ℂ) : Listed (cubic 0 0 0 d e f g) := by
  by_cases hd : d = 0
  · subst d; exact with_factor _ _ _
  obtain ⟨s,hs⟩ := cubic_root hd e f g
  refine move (shear 0 0 s) ?_ (show Listed (cubic 0 0 0 d (e+3*d*s)
    (f+2*e*s+3*d*s^2) 0) from ?_)
  · intro x y z; simp only [cubic]; linear_combination z^3*hs
  refine move swapYZ ?_ (with_factor (f+2*e*s+3*d*s^2) (e+3*d*s) d)
  intros; simp only [cubic]; ring

/-- Exhaustion in the coordinates of the companion flex theorem. -/
theorem flex_listed (a b c d e f g : ℂ) : Listed (cubic a b c d e f g) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hc : c = 0
      · subst c; exact binary_listed _ _ _ _
      exact branchC hc _ _ _ _
    exact branchB hb _ _ _ _ _
  have hn : -2*a ≠ 0 := mul_ne_zero (by norm_num) ha
  obtain ⟨s,rfl⟩ := solve hn b
  obtain ⟨t,rfl⟩ := solve hn c
  refine move (shear s t 0) ?_ (branchA ha d (e-a*s^2) (f-2*a*s*t) (g-a*t^2))
  intros; simp only [cubic]; ring

theorem normal_form (S : PlaneCubic.Sym 3) (hn : ∃ x, S.T x x x ≠ 0) :
    ∃ (v : Vertex) (G : V ≃ₗ[ℂ] Vec 3) (c : ℂ), c ≠ 0 ∧
      ∀ x, S.T (G x) (G x) (G x) = c*v.form x := by
  obtain ⟨L,a,b,c,d,e,f,g,hL⟩ := PlaneCubic.shape S
  rcases flex_listed a b c d e f g with hz | ⟨v,M,t,ht,hM⟩
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨x,rfl⟩ := L.surjective y
    exact (hy (by rw [hL,hz]; rfl)).elim
  refine ⟨v,M.trans L,t,ht,fun x ↦ ?_⟩
  rw [LinearEquiv.trans_apply,hL,hM]

end TerminalGeometry.TernaryCubic

end

end

end

end TernaryList

section TernaryFrame

/-! Coordinates for changes of frame and finite differences. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def base : Fin 3 → V := ![(1,0,0),(0,1,0),(0,0,1)]

def components (u : V) : Vec 3 := ![u.1,u.2.1,u.2.2]

def frame (L : V ≃ₗ[ℂ] V) : Mat := Matrix.of fun i j ↦ components (L (base j)) i

theorem frame_apply (L : V ≃ₗ[ℂ] V) (v : V) (i : Fin 3) :
    ∑ j, frame L i j * components v j = components (L v) i := by
  have he : L v = v.1 • L (base 0) + v.2.1 • L (base 1) + v.2.2 • L (base 2) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    simp [base]
  rw [he]
  fin_cases i <;> simp [frame,components,Fin.sum_univ_three,smul_eq_mul,mul_comm]

theorem frame_det (L : V ≃ₗ[ℂ] V) : (frame L).det ≠ 0 := by
  have he : frame L * frame L.symm = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k, frame L i k * components (L.symm (base j)) k) = _
    rw [frame_apply,LinearEquiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> simp [components,base,Matrix.one_apply]
  intro h
  have he' := congrArg Matrix.det he
  simp [Matrix.det_mul,h] at he'

def translate (L : V ≃ₗ[ℂ] V) (c : ℂ) (F : V → ℂ) : V → ℂ := fun v => c*F (L v)

theorem Equivalent.translate_eq (h : Equivalent F G) :
    ∃ (L : V ≃ₗ[ℂ] V) (c : ℂ), c ≠ 0 ∧ G = translate L c F := by
  obtain ⟨M,t,ht,hM⟩ := h.symm
  exact ⟨M.symm,t,ht,funext fun x ↦ by simp [translate,← hM]⟩

def diff (F : V → ℂ) (x u v : V) : ℂ :=
  F (x+u+v) - F (x+u) - F (x+v) - F (u+v) + F x + F u + F v

theorem diff_translate (L : V ≃ₗ[ℂ] V) (c : ℂ) (F : V → ℂ) (x u v : V) :
    diff (translate L c F) x u v = c*diff F (L x) (L u) (L v) := by
  simp only [diff,translate,map_add]
  ring

end TerminalGeometry.TernaryCubic

/-! The scaled Hessian determinant used in the plane cubic pencil. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

def jet (F : V → ℂ) (x : V) : Mat :=
  Matrix.of fun i j ↦ diff F x (base i) (base j)

def HasJet (F : V → ℂ) : Prop :=
  ∀ x u v, diff F x u v =
    ∑ i, components u i * ∑ j, jet F x i j * components v j

theorem HasJet.transform (h : HasJet F) (L : V ≃ₗ[ℂ] V) (c : ℂ) (x : V) :
    jet (translate L c F) x = c • ((frame L).transpose * (jet F (L x) * frame L)) := by
  ext i j
  change diff _ _ _ _ = _
  rw [diff_translate,h]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,frame,
    Matrix.of_apply]

def Hess (F : V → ℂ) (x : V) := (jet F x).det / 24

theorem HasJet.hess (h : HasJet F) (L : V ≃ₗ[ℂ] V) (c : ℂ) (x : V) :
    Hess (translate L c F) x = c^3*(frame L).det^2*Hess F (L x) := by
  rw [Hess,h.transform,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose,Hess]
  ring

theorem HasJet.equivalent (h : HasJet F) (he : Equivalent F G) :
    Equivalent (Hess F) (Hess G) := by
  obtain ⟨L,c,hc,rfl⟩ := he.translate_eq
  have hn := mul_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero 2 (frame_det L))
  refine Equivalent.symm ⟨L.symm,_,hn,?_⟩
  intro x
  rw [h.hess,LinearEquiv.apply_symm_apply]

def pencil (F : V → ℂ) (s : ℂ) (x : V) := F x + s*Hess F x

theorem HasJet.translate_pencil (h : HasJet F) (L : V ≃ₗ[ℂ] V) (c s : ℂ) :
    pencil (translate L c F) s =
      translate L c (pencil F (s*(c*(frame L).det)^2)) := by
  ext x
  rw [pencil,h.hess]
  simp only [translate,pencil]
  ring

end TerminalGeometry.TernaryCubic

/-! Seven monomials suffice for the Hessian pencils of the listed cubics. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable (r a b d e f g : ℂ)

def packet (x : V) : ℂ :=
  r*x.1^2*x.2.1 + a*x.1^2*x.2.2 + b*x.1*x.2.1*x.2.2 +
  d*x.2.1^3 + e*x.2.1^2*x.2.2 + f*x.2.1*x.2.2^2 + g*x.2.2^3

def entries (x : V) : Mat :=
  let (X,Y,Z) := x
  !![2*r*Y+2*a*Z, 2*r*X+b*Z, 2*a*X+b*Y;
     2*r*X+b*Z, 6*d*Y+2*e*Z, b*X+2*e*Y+2*f*Z;
     2*a*X+b*Y, b*X+2*e*Y+2*f*Z, 2*f*Y+6*g*Z]

set_option maxHeartbeats 1200000 in
theorem diff_packet (x u v : V) :
    diff (packet r a b d e f g) x u v =
      ∑ i, components u i * ∑ j, entries r a b d e f g x i j * components v j := by
  simp [diff,packet,Fin.sum_univ_three,entries,components]
  ring

theorem jet_packet (x : V) :
    jet (packet r a b d e f g) x = entries r a b d e f g x := by
  ext i j
  simp only [jet,Matrix.of_apply,diff_packet]
  fin_cases i <;> fin_cases j <;> simp [base,components,Fin.sum_univ_three]

theorem has_packet : HasJet (packet r a b d e f g) := by
  intro x u v
  simp only [diff_packet,jet_packet]

end TerminalGeometry.TernaryCubic

end

end

end

end TernaryFrame

section HessianPencil

/-! Explicit Hessians, including the reducible forms. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

def thin (a f g : ℂ) (x : V) := a*x.1^2*x.2.2 + f*x.2.1*x.2.2^2 + g*x.2.2^3

theorem as_thin (a f g : ℂ) : thin a f g = packet 0 a 0 0 0 f g := by
  ext x; simp [thin,packet]

theorem as_weier (a b : ℂ) : weier a b = packet 0 1 0 1 0 a b := by
  ext x; simp [weier,packet]

theorem as_crossing (d g : ℂ) : crossing d g = packet 0 0 1 d 0 0 g := by
  ext x; simp [crossing,packet]

theorem hess_thin (a f g : ℂ) (x : V) :
    Hess (thin a f g) x = -a*f^2/3*x.2.2^3 := by
  rw [Hess,as_thin,jet_packet,Matrix.det_fin_three]
  simp [entries]; ring

theorem hess_weier (a b : ℂ) (x : V) :
    Hess (weier a b) x =
      -x.1^2*x.2.1 + a*x.2.1^2*x.2.2 + 3*b*x.2.1*x.2.2^2 - a^2/3*x.2.2^3 := by
  rw [Hess,as_weier,jet_packet,Matrix.det_fin_three]
  simp [entries]; ring

theorem hess_crossing (d g : ℂ) (x : V) :
    Hess (crossing d g) x = x.1*x.2.1*x.2.2/12 - d/4*x.2.1^3 - g/4*x.2.2^3 := by
  rw [Hess,as_crossing,jet_packet,Matrix.det_fin_three]
  simp [entries]; ring

theorem pencil_thin (a f g s : ℂ) :
    pencil (thin a f g) s = thin a f (g-s*a*f^2/3) := by
  ext x; rw [pencil,hess_thin]; unfold thin; ring

theorem pencil_weier (a b s : ℂ) :
    pencil (weier a b) s = packet (-s) 1 0 1 (s*a) (a+3*s*b) (b-s*a^2/3) := by
  ext x; rw [pencil,hess_weier]; unfold weier packet; ring

theorem pencil_crossing (d g s : ℂ) :
    pencil (crossing d g) s = packet 0 0 (1+s/12) (d-s*d/4) 0 0 (g-s*g/4) := by
  ext x; rw [pencil,hess_crossing]; unfold crossing packet; ring

end TerminalGeometry.TernaryCubic

/-!
# The Hessian of every member of the Hesse pencil

The determinant has been divided by 24 so that the two coefficients in
short Weierstrass coordinates are exactly the coefficients of the cubic.
-/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

structure Signature (F : V → ℂ) (i j : ℂ) : Prop where
  has : HasJet F
  along : ∀ s, HasJet (pencil F s)
  identity (s : ℂ) (x : V) :
    Hess (pencil F s) x =
    Hess F x - s*i*F x + s^2*(i*Hess F x-3*j*F x) +
      s^3*(i^2/3*F x+j*Hess F x)

theorem signature_thin (a f g : ℂ) : Signature (thin a f g) 0 0 := by
  constructor
  · rw [as_thin]; apply has_packet
  · intro s; rw [pencil_thin,as_thin]; apply has_packet
  intro s x
  rw [pencil_thin,hess_thin,hess_thin]
  ring

set_option maxHeartbeats 1000000 in
theorem signature_weier (a b : ℂ) : Signature (weier a b) a b := by
  constructor
  · rw [as_weier]; apply has_packet
  · intro s; rw [pencil_weier]; apply has_packet
  intro s x
  rw [pencil_weier,hess_weier,Hess,jet_packet,Matrix.det_fin_three]
  simp [entries,weier]
  ring

theorem signature_crossing (d g : ℂ) :
    Signature (crossing d g) (-1/48) (-1/864) := by
  constructor
  · rw [as_crossing]; apply has_packet
  · intro s; rw [pencil_crossing]; apply has_packet
  intro s x
  rw [pencil_crossing,hess_crossing,Hess,jet_packet,Matrix.det_fin_three]
  simp [entries,crossing]
  ring

end TerminalGeometry.TernaryCubic

/-! Finite evaluations recover the relative invariants, even on a singular cubic. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

def readI (F : V → ℂ) (x : V) : ℂ :=
  (Hess (pencil F 2) x - Hess (pencil F (-2)) x -
    8*(Hess (pencil F 1) x - Hess (pencil F (-1)) x))/12

def readJ (F : V → ℂ) (x : V) : ℂ :=
  (2*readI F x*Hess F x -
    F x*(Hess (pencil F 1) x + Hess (pencil F (-1)) x - 2*Hess F x))/6

def Values (F : V → ℂ) (i j : ℂ) : Prop :=
  ∀ x, readI F x = i*F x ∧ readJ F x = j*(F x)^2

theorem Signature.values (h : Signature F i j) : Values F i j := by
  intro x
  have he : readI F x = i*F x := by simp only [readI,h.identity]; ring
  exact ⟨he,by simp only [readJ,he,h.identity]; ring⟩

theorem Signature.transform (h : Signature F i j) (L : V ≃ₗ[ℂ] V) (c s : ℂ) (x : V) :
    Hess (pencil (translate L c F) s) x =
    c^3*(frame L).det^2 * Hess (pencil F (s*(c*(frame L).det)^2)) (L x) := by
  rw [h.has.translate_pencil,(h.along _).hess]

set_option maxHeartbeats 1000000 in
theorem Signature.read (h : Signature F i j) (L : V ≃ₗ[ℂ] V) (c : ℂ) :
    Values (translate L c F) (i*(c*(frame L).det)^4) (j*(c*(frame L).det)^6) := by
  intro x
  have he : readI (translate L c F) x = i*(c*(frame L).det)^4*translate L c F x := by
    simp only [readI,h.transform,h.identity]
    unfold translate
    ring
  refine ⟨he,?_⟩
  simp only [readJ,he,h.transform,h.identity,h.has.hess]
  unfold translate
  ring

theorem Signature.orbit (h : Signature F i j) (he : Equivalent F G) :
    ∃ r : ℂ, r ≠ 0 ∧ Values G (i*r^4) (j*r^6) := by
  obtain ⟨L,c,hc,rfl⟩ := he.translate_eq
  exact ⟨_,mul_ne_zero hc (frame_det L),h.read L c⟩

theorem Values.unique {u v : ℂ} (h : Values F i j) (h' : Values F u v) (hn : F ≠ 0) :
    i = u ∧ j = v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  exact ⟨mul_right_cancel₀ hx ((h x).1.symm.trans (h' x).1),
    mul_right_cancel₀ (pow_ne_zero 2 hx) ((h x).2.symm.trans (h' x).2)⟩

end TerminalGeometry.TernaryCubic

end

end

end

end HessianPencil

section TernaryCut

/-! Reading the invariant of the singular members and of the smooth family. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open scoped Classical
open Vertex

def nodal : Option ℂ := some (-27/4)

def Vertex.weights : Vertex → ℂ × ℂ
  | .triangle | .secant => (-1/48,-1/864)
  | .regular t => (A t,B t)
  | _ => (0,0)

def Vertex.key : Vertex → Option (Option ℂ)
  | .triangle | .secant => some nodal
  | .regular t => some t
  | _ => none

theorem Vertex.signature (v : Vertex) : Signature v.form v.weights.1 v.weights.2 := by
  cases v with
  | pure =>
    rw [show pure.form = thin 0 0 1 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | double =>
    rw [show double.form = thin 1 0 0 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | concurrent =>
    rw [show concurrent.form = thin 1 0 1 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | triangle =>
    rw [show triangle.form = crossing 0 0 by ext; simp [form,crossing]]
    exact signature_crossing _ _
  | tangent =>
    rw [show tangent.form = thin 1 1 0 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | secant =>
    rw [show secant.form = crossing 0 1 by ext; simp [form,crossing]]
    exact signature_crossing _ _
  | cusp => exact signature_weier _ _
  | regular _ => exact signature_weier _ _

def keyOf (i j : ℂ) : Option (Option ℂ) :=
  if i = 0 ∧ j = 0 then none else some (parameter i j)

theorem Vertex.read_key (v : Vertex) : keyOf v.weights.1 v.weights.2 = v.key := by
  cases v with
  | regular t =>
    have h : ¬(A t = 0 ∧ B t = 0) := by
      rintro ⟨a,b⟩
      exact (AB_ne t).elim (· a) (· b)
    simp [keyOf,weights,h,key,parameter_spec]
  | _ => norm_num [keyOf,weights,key,parameter,nodal]

theorem keyOf_scale (i j : ℂ) (hc : c ≠ 0) : keyOf (i*c^4) (j*c^6) = keyOf i j := by
  simp [keyOf,parameter,hc,show (i*c^4)^3/(j*c^6)^2 = i^3/j^2 by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    exact mul_div_mul_right _ _ (pow_ne_zero 12 hc)]

theorem same_key {u v : Vertex} (he : Equivalent u.form v.form) : u.key = v.key := by
  obtain ⟨r,hr,h⟩ := u.signature.orbit he
  obtain ⟨h₁,h₂⟩ := h.unique v.signature.values v.nonzero
  rw [← u.read_key,← v.read_key,← h₁,← h₂,keyOf_scale _ _ hr]

end TerminalGeometry.TernaryCubic

/-! Polynomial conditions for avoiding a false specialization. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open scoped Classical

def Cut (F : V → ℂ) : Option (Option ℂ) → Prop
  | none => ∀ x, readI F x = 0 ∧ readJ F x = 0
  | some none => ∀ x, readJ F x = 0
  | some (some t) => ∀ x, F x * (readI F x)^3 = t * (readJ F x)^2

theorem Values.cut (h : Values F i j) : Cut F (keyOf i j) := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i
      simp [Cut,keyOf,fun x ↦ h x |>.1,fun x ↦ h x |>.2]
    simp [Cut,keyOf,hi,parameter,fun x ↦ h x |>.2]
  rw [keyOf,if_neg (fun he ↦ hj he.2),parameter,if_neg hj,Cut]
  intro x
  rw [(h x).1,(h x).2]
  field_simp
  ring

theorem Vertex.cut {v : Vertex} (he : Equivalent v.form F) : Cut F v.key := by
  obtain ⟨r,hr,h⟩ := v.signature.orbit he
  rw [← v.read_key,← keyOf_scale _ _ hr]
  exact h.cut

theorem Values.specialize (h : Values F i j) (hne : F ≠ 0)
    {k : Option (Option ℂ)} (hc : Cut F k) : keyOf i j = none ∨ keyOf i j = k := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  change F x ≠ 0 at hx
  by_cases hz : i = 0 ∧ j = 0
  · left; simp [keyOf,hz]
  right
  rw [keyOf,if_neg hz]
  rcases k with _ | (_ | t)
  · have h₁ := (hc x).1
    have h₂ := (hc x).2
    rw [(h x).1,mul_eq_zero] at h₁
    rw [(h x).2,mul_eq_zero] at h₂
    exact (hz ⟨h₁.resolve_right hx,h₂.resolve_right (pow_ne_zero 2 hx)⟩).elim
  · have he := hc x
    rw [(h x).2,mul_eq_zero] at he
    rw [parameter,if_pos (he.resolve_right (pow_ne_zero 2 hx))]
  have he := hc x
  rw [(h x).1,(h x).2] at he
  have h₁ : i^3 = t*j^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hx)
    linear_combination he
  have hj : j ≠ 0 := by
    rintro rfl
    have hi : i = 0 := by simpa using h₁
    exact hz ⟨hi,rfl⟩
  rw [parameter,if_neg hj,h₁,mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]

theorem Vertex.specialize {v : Vertex} {k : Option (Option ℂ)}
    (hc : Cut v.form k) : v.key = none ∨ v.key = k := by
  rw [← v.read_key]
  exact v.signature.values.specialize v.nonzero hc

end TerminalGeometry.TernaryCubic

end

end

end TernaryCut

section SingularTests

/-! Tests using the second polar at a singular point. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

def RankOne (F : V → ℂ) :=
  ∀ x u v, diff F x u u * diff F x v v = diff F x u v ^ 2

def Singular (F : V → ℂ) (u : V) := ∀ v, diff F u u v = 0

def Mark (F : V → ℂ) := ∃ u, Singular F u ∧ ∃ v w, diff F u v w ≠ 0

def Pair (F : V → ℂ) :=
  ∃ u v, Singular F u ∧ Singular F v ∧ ∃ w, diff F u v w ≠ 0

theorem RankOne.map (h : RankOne F) (he : Equivalent F G) : RankOne G := by
  obtain ⟨M,t,_,rfl⟩ := he.translate_eq
  intro x u v
  simp only [diff_translate]
  linear_combination t^2*h (M x) (M u) (M v)

theorem Singular.map {c' : V} (h : Singular F c') (L : V ≃ₗ[ℂ] V) (t : ℂ) :
    Singular (translate L t F) (L.symm c') := by
  intro v
  rw [diff_translate,LinearEquiv.apply_symm_apply,h, mul_zero]

theorem Mark.map (h : Mark F) (he : Equivalent F G) : Mark G := by
  obtain ⟨M,t,ht,rfl⟩ := he.translate_eq
  obtain ⟨u,hu,v,w,hn⟩ := h
  refine ⟨_,hu.map M t,M.symm v,M.symm w,?_⟩
  simp only [diff_translate,LinearEquiv.apply_symm_apply]
  exact mul_ne_zero ht hn

theorem Pair.map (h : Pair F) (he : Equivalent F G) : Pair G := by
  obtain ⟨M,t,ht,rfl⟩ := he.translate_eq
  obtain ⟨u,v,hu,hv,w,hn⟩ := h
  refine ⟨_,_,hu.map M t,hv.map M t,M.symm w,?_⟩
  simp only [diff_translate,LinearEquiv.apply_symm_apply]
  exact mul_ne_zero ht hn

end TerminalGeometry.TernaryCubic

/-! The triple line, the doubled line with a transverse line, and three concurrent lines. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem pure_rank : RankOne pure.form := by
  intro x u v
  have hh (a b : V) : diff pure.form x a b = 6*x.2.2*a.2.2*b.2.2 := by
    simp [diff,form]; ring
  simp only [hh]
  ring

theorem double_rank : ¬RankOne double.form := by
  intro h
  have he := h (1,0,0) (1,0,0) (0,0,1)
  norm_num [diff,form] at he

theorem concurrent_rank : ¬RankOne concurrent.form := by
  intro h
  have he := h (1,0,0) (1,0,0) (0,0,1)
  norm_num [diff,form] at he

theorem double_mark : Mark double.form := by
  refine ⟨(0,0,1),?_,(1,0,0),(1,0,0),?_⟩
  · intro v; simp [diff,form]; ring
  norm_num [diff,form]

theorem concurrent_singular {u : V} (h : Singular concurrent.form u) :
    u.1 = 0 ∧ u.2.2 = 0 := by
  have he : 4*u.1*u.2.2 = 0 := by
    rw [← h (1,0,0)]
    simp [diff,form]; ring
  have hf : 2*u.1^2 + 6*u.2.2^2 = 0 := by
    rw [← h (0,0,1)]
    simp [diff,form]; ring
  simp only [mul_eq_zero,show (4:ℂ) ≠ 0 by norm_num,false_or] at he
  rcases he with h₁|h₂
  · rw [h₁] at hf
    exact ⟨h₁,by simpa using hf⟩
  rw [h₂] at hf
  exact ⟨by simpa using hf,h₂⟩

theorem concurrent_mark : ¬Mark concurrent.form := by
  rintro ⟨u,hu,v,w,hn⟩
  obtain ⟨a,b⟩ := concurrent_singular hu
  apply hn
  simp [diff,form,a,b]
  ring

theorem pure_double (h : Equivalent pure.form double.form) : False :=
  double_rank (pure_rank.map h)

theorem pure_concurrent (h : Equivalent pure.form concurrent.form) : False :=
  concurrent_rank (pure_rank.map h)

theorem double_concurrent (h : Equivalent double.form concurrent.form) : False :=
  concurrent_mark (double_mark.map h)

end TerminalGeometry.TernaryCubic

/-! Three different forms have the same nonzero invariant pair up to weights. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem secant_pair : Pair secant.form := by
  refine ⟨(1,0,0),(0,1,0),?_,?_,(0,0,1),?_⟩
  · intro v; simp [diff,form]; ring
  · intro v; simp [diff,form]; ring
  norm_num [diff,form]

theorem nodal_singular {u : V} (h : Singular (crossing 1 1) u) :
    u.2.1 = 0 ∧ u.2.2 = 0 := by
  have h₁ : 2*u.2.1*u.2.2 = 0 := by
    rw [← h (1,0,0)]
    simp [diff,crossing]; ring
  have h₂ : 2*u.1*u.2.2 + 6*u.2.1^2 = 0 := by
    rw [← h (0,1,0)]
    simp [diff,crossing]; ring
  have h₃ : 2*u.1*u.2.1 + 6*u.2.2^2 = 0 := by
    rw [← h (0,0,1)]
    simp [diff,crossing]; ring
  simp only [mul_eq_zero,show (2:ℂ) ≠ 0 by norm_num,false_or] at h₁
  rcases h₁ with a|b
  · rw [a] at h₃
    exact ⟨a,by simpa using h₃⟩
  rw [b] at h₂
  exact ⟨by simpa using h₂,b⟩

theorem node_pair : ¬Pair node.form := by
  intro h
  obtain ⟨u,v,hu,hv,w,hn⟩ := h.map node_equiv.symm
  obtain ⟨a,b⟩ := nodal_singular hu
  obtain ⟨d,e⟩ := nodal_singular hv
  apply hn
  simp [diff,crossing,a,b,d,e]; ring

theorem triangle_hess {F : V → ℂ} (h : Equivalent triangle.form F) :
    ∃ c : ℂ, ∀ x, Hess F x = c*F x := by
  obtain ⟨M,t,ht,rfl⟩ := h.translate_eq
  have hh (x) : Hess triangle.form x = triangle.form x / 12 := by
    rw [show triangle.form = crossing 0 0 by ext; simp [form,crossing],hess_crossing]
    simp [crossing]
  refine ⟨(t*(frame M).det)^2/12,fun x ↦ ?_⟩
  rw [triangle.signature.has.hess,hh,translate]
  ring

theorem triangle_crossing (d : ℂ) (h : Equivalent triangle.form (crossing d 1)) : False := by
  obtain ⟨c,hc⟩ := triangle_hess h
  have h₁ := hc (0,0,1)
  have h₂ := hc (1,1,1)
  have h₃ := hc (0,1,0)
  simp only [hess_crossing,crossing] at h₁ h₂ h₃
  apply one_ne_zero (α := ℂ)
  linear_combination 3*h₂ - 3*h₃ - 6*h₁

theorem triangle_node (h : Equivalent triangle.form node.form) : False :=
  triangle_crossing 1 (h.trans node_equiv.symm)

theorem triangle_secant (h : Equivalent triangle.form secant.form) : False := by
  rw [show secant.form = crossing 0 1 by ext; simp [form,crossing]] at h
  exact triangle_crossing 0 h

theorem secant_node (h : Equivalent secant.form node.form) : False :=
  node_pair (secant_pair.map h)

end TerminalGeometry.TernaryCubic

end

end

end

end SingularTests

section PlaneClassification

/-! Hessian descent inside the zero fiber of both invariants. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem Equivalent.zero (h : Equivalent F G) (hz : F = 0) : G = 0 := by
  obtain ⟨M,t,_,rfl⟩ := h.translate_eq
  ext x; simp [translate,hz]

theorem hess_tangent : Equivalent (Hess tangent.form) pure.form := by
  refine ⟨LinearEquiv.refl _ _, -1/3,by norm_num,fun x ↦ ?_⟩
  rw [show tangent.form = thin 1 1 0 by ext; simp [form,thin],hess_thin]
  simp [form]

theorem hess_cusp : Equivalent (Hess cusp.form) double.form := by
  apply via swapYZ (neg_ne_zero.mpr one_ne_zero)
  intro x
  rw [show cusp.form = weier 0 0 from rfl,hess_weier]
  simp [form]

theorem tangent_cusp (he : Equivalent tangent.form cusp.form) : False :=
  pure_double (hess_tangent.symm.trans
    ((tangent.signature.has.equivalent he).trans hess_cusp))

def Cone (v : Vertex) := v = pure ∨ v = double ∨ v = concurrent

theorem Cone.hess {v : Vertex} (h : Cone v) : Hess v.form = 0 := by
  rcases h with rfl|rfl|rfl
  · rw [show pure.form = thin 0 0 1 by ext; simp [form,thin]]
    ext; simp [hess_thin]
  · rw [show double.form = thin 1 0 0 by ext; simp [form,thin]]
    ext; simp [hess_thin]
  rw [show concurrent.form = thin 1 0 1 by ext; simp [form,thin]]
  ext; simp [hess_thin]

theorem Cone.separate {u v : Vertex} (hu : Cone u) (hv : Cone v)
    (he : Equivalent u.form v.form) : u = v := by
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  all_goals
    first | rfl | exact (pure_double he).elim | exact (pure_double he.symm).elim
          | exact (pure_concurrent he).elim | exact (pure_concurrent he.symm).elim
          | exact (double_concurrent he).elim | exact (double_concurrent he.symm).elim

theorem null_cases {u : Vertex} (hu : u.key = none) :
    Cone u ∨ u = tangent ∨ u = cusp := by
  cases u <;> simp_all [key,Cone]

theorem Cone.recognize {u v : Vertex} (hu : Cone u) (hv : v.key = none)
    (he : Equivalent u.form v.form) : u = v := by
  have hh := (u.signature.has.equivalent he).zero hu.hess
  rcases null_cases hv with h|rfl|rfl
  · exact hu.separate h he
  · exact (pure.nonzero (hess_tangent.zero hh)).elim
  exact (double.nonzero (hess_cusp.zero hh)).elim

theorem null_separate {u v : Vertex} (hu : u.key = none) (hv : v.key = none)
    (he : Equivalent u.form v.form) : u = v := by
  rcases null_cases hu with h|rfl|rfl
  · exact h.recognize hv he
  · rcases null_cases hv with h|rfl|rfl
    · exact (h.recognize hu he.symm).symm
    · rfl
    exact (tangent_cusp he).elim
  rcases null_cases hv with h|rfl|rfl
  · exact (h.recognize hu he.symm).symm
  · exact (tangent_cusp he.symm).elim
  rfl

end TerminalGeometry.TernaryCubic

/-! The complete projective classification of nonzero ternary cubics. -/
noncomputable section
namespace TerminalGeometry.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem nodal_cases {u : Vertex} (hu : u.key = some nodal) :
    u = triangle ∨ u = secant ∨ u = node := by
  cases u <;> simp_all [key,node,nodal]

theorem nodal_separate {u v : Vertex} (hu : u.key = some nodal) (hv : v.key = some nodal)
    (he : Equivalent u.form v.form) : u = v := by
  rcases nodal_cases hu with rfl|rfl|rfl <;> rcases nodal_cases hv with rfl|rfl|rfl
  all_goals
    first | rfl | exact (triangle_secant he).elim | exact (triangle_secant he.symm).elim
          | exact (triangle_node he).elim | exact (triangle_node he.symm).elim
          | exact (secant_node he).elim | exact (secant_node he.symm).elim

theorem off_nodal {v : Vertex} {t : Option ℂ} (ht : t ≠ nodal) (hv : v.key = some t) :
    v = regular t := by
  cases v <;> simp_all [key,Ne.symm ht]

theorem separate {u v : Vertex} (he : Equivalent u.form v.form) : u = v := by
  have h := same_key he
  cases hv : v.key with
  | none => exact null_separate (h.trans hv) hv he
  | some t =>
    by_cases ht : t = nodal
    · subst t; exact nodal_separate (h.trans hv) hv he
    exact (off_nodal ht (h.trans hv)).trans (off_nodal ht hv).symm

def Describes (S : PlaneCubic.Sym 3) (v : Vertex) : Prop :=
  ∃ (G : V ≃ₗ[ℂ] Vec 3) (c : ℂ), c ≠ 0 ∧ ∀ x, S.T (G x) (G x) (G x) = c*v.form x

theorem unique_normal_form (S : PlaneCubic.Sym 3) (hn : ∃ x, S.T x x x ≠ 0) :
    ∃! v : Vertex, Describes S v := by
  obtain ⟨v,G,c,hc,hG⟩ := normal_form S hn
  refine ⟨v,⟨G,c,hc,hG⟩,?_⟩
  rintro u ⟨L,t,ht,hL⟩
  apply separate
  refine ⟨G.trans L.symm,c/t,div_ne_zero hc ht,fun x ↦ ?_⟩
  have hh := hL (L.symm (G x))
  rw [LinearEquiv.apply_symm_apply,hG] at hh
  rw [LinearEquiv.trans_apply,div_mul_eq_mul_div,eq_div_iff ht,mul_comm]
  exact hh.symm

end TerminalGeometry.TernaryCubic

end

end

end PlaneClassification
