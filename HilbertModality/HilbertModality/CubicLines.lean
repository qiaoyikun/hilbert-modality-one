import HilbertModality.CubicFlex
import HilbertModality.QuartetWeights
import HilbertModality.PencilFourModel

/-! Affine one-parameter normal forms for all ternary cubics. -/
noncomputable section
namespace HilbertModality.PlaneCubic
open Module
open Conics Quartet
open Pencil4 (co Slot)
open Complex (exp)
variable {a b c d e f g : ℂ}

abbrev Index := Slot × Slot × Slot × Slot × Slot × Slot × Slot

def rep (i : Index) (u : ℂ) : V → ℂ :=
  let (a,b,c,d,e,f,g) := i
  cubic (co a u) (co b u) (co c u) (co d u) (co e u) (co f u) (co g u)

theorem line (i : Index) (u : ℂ) (v : V) :
    rep i u v = rep i 0 v + u*(rep i 1 v-rep i 0 v) := by
  simp only [rep,cubic,Pencil4.co_line _ u]
  ring

def Covered (P : V → ℂ) : Prop :=
  ∃ (i : Index) (u : ℂ) (G : V ≃ₗ[ℂ] V), ∀ v, P (G v) = rep i u v

theorem move {P Q : V → ℂ} {j : V → V} (hj : InvertibleMap j)
    (he : ∀ x y z, P (j (x,y,z)) = Q (x,y,z)) (hq : Covered Q) : Covered P := by
  obtain ⟨G,hG⟩ := hj
  obtain ⟨i,u,L,hL⟩ := hq
  refine ⟨i,u,L.trans G,fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,hG,← hL]
  exact he _ _ _

theorem code {u : ℂ} (h : Entry true u a) : ∃ i, a = co i u := by
  rcases h with (h|h)|h
  · exact ⟨some false,h⟩
  · exact ⟨some true,h⟩
  exact ⟨none,h.2⟩

theorem fit (u : ℂ)
    (ha : Entry true u a) (hb : Entry true u b) (hc : Entry true u c)
    (hd : Entry true u d) (he : Entry true u e) (hf : Entry true u f)
    (hg : Entry true u g) : Covered (cubic a b c d e f g) := by
  obtain ⟨a',rfl⟩ := code ha
  obtain ⟨b',rfl⟩ := code hb
  obtain ⟨c',rfl⟩ := code hc
  obtain ⟨d',rfl⟩ := code hd
  obtain ⟨e',rfl⟩ := code he
  obtain ⟨f',rfl⟩ := code hf
  obtain ⟨g',rfl⟩ := code hg
  exact ⟨(a',b',c',d',e',f',g'),u,LinearEquiv.refl _ _,fun _ ↦ rfl⟩

theorem scale (p q r : ℂ)
    (h : Covered (cubic (exp (2*p+r)*a) (exp (p+q+r)*b)
      (exp (p+2*r)*c) (exp (3*q)*d) (exp (2*q+r)*e) (exp (q+2*r)*f) (exp (3*r)*g))) :
    Covered (cubic a b c d e f g) := by
  refine move (triangular (Complex.exp_ne_zero p)
    (Complex.exp_ne_zero q) (Complex.exp_ne_zero r) 0 0) ?_ h
  intro x y z
  simp only [cubic,show (2:ℂ)=1+1 by norm_num,show (3:ℂ)=1+1+1 by norm_num,
    add_mul,one_mul,Complex.exp_add]
  ring

theorem shear (s t u : ℂ) :
    InvertibleMap (fun v : V ↦ (v.1+s*v.2.1+t*v.2.2,v.2.1+u*v.2.2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h
    obtain ⟨hx,hy,rfl⟩ := h
    simp at hy
    subst y
    simp at hx
    simp [Prod.ext_iff,hx]

theorem adfg (a d f g : ℂ) : Covered (cubic a 0 0 d 0 f g) := by
  let r := need g/3
  let q := need d/3
  let p := (need a-r)/2
  refine scale p q r (fit _ (Entry.one ?_) Entry.zero Entry.zero (Entry.one ?_)
    Entry.zero Entry.vary (Entry.one ?_))
  all_goals dsimp [p,q,r]; ring

theorem aefg (a e f g : ℂ) : Covered (cubic a 0 0 0 e f g) := by
  let r := need g/3
  let q := (need e-r)/2
  let p := (need a-r)/2
  refine scale p q r (fit _ (Entry.one ?_) Entry.zero Entry.zero Entry.zero
    (Entry.one ?_) Entry.vary (Entry.one ?_))
  all_goals dsimp [p,q,r]; ring

theorem bcdg (b c d g : ℂ) : Covered (cubic 0 b c d 0 0 g) := by
  let r := need g/3
  let q := need d/3
  let p := need b-q-r
  refine scale p q r (fit _ Entry.zero (Entry.one ?_) Entry.vary (Entry.one ?_)
    Entry.zero Entry.zero (Entry.one ?_))
  all_goals dsimp [p,q,r]; ring

theorem cde (c d e : ℂ) : Covered (cubic 0 0 c d e 0 0) := by
  refine scale (need c) (need d/3) 0 (fit _ Entry.zero Entry.zero
    (Entry.one ?_) (Entry.one ?_) Entry.vary Entry.zero Entry.zero)
  all_goals ring

theorem solve (ha : a ≠ 0) (b : ℂ) : ∃ t, b = a*t :=
  ⟨b/a,by field_simp⟩

theorem binary (a d e f g : ℂ) : Covered (cubic a 0 0 d e f g) := by
  by_cases hd : d = 0
  · subst d; exact aefg _ _ _ _
  obtain ⟨u,rfl⟩ := solve (show -3*d ≠ 0 by exact mul_ne_zero (by norm_num) hd) e
  refine move (shear 0 0 u) ?_ (adfg a d (f-3*d*u^2) (g+f*u-2*d*u^3))
  intros; simp only [cubic]; ring

theorem reduce (a b c d e f g : ℂ) : Covered (cubic a b c d e f g) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hc : c = 0
      · subst c; exact binary _ _ _ _ _
      obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hc) f
      obtain ⟨t,rfl⟩ := solve (neg_ne_zero.mpr hc) g
      refine move (shear s t 0) ?_ (cde c d e)
      intros; simp only [cubic]; ring
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hb) e
    obtain ⟨t,ht⟩ := solve (neg_ne_zero.mpr hb) (f+c*s)
    rw [show f = -b*t-c*s by linear_combination ht]
    refine move (shear s t 0) ?_ (bcdg b c d (g+c*t))
    intros; simp only [cubic]; ring
  have hn : -2*a ≠ 0 := mul_ne_zero (by norm_num) ha
  obtain ⟨s,rfl⟩ := solve hn b
  obtain ⟨t,rfl⟩ := solve hn c
  refine move (shear s t 0) ?_ (binary a d (e-a*s^2) (f-2*a*s*t) (g-a*t^2))
  intros; simp only [cubic]; ring

/-- A finite collection of affine lines meets all orbits, without any
smoothness hypothesis or rescaling of the target. -/
theorem classify (S : Sym 3) :
    ∃ (i : Index) (u : ℂ) (G : Vec 3 ≃ₗ[ℂ] Vec 3),
      ∀ v, S.T (G v) (G v) (G v) = rep i u (coords v) := by
  obtain ⟨F,a,b,c,d,e,f,g,hF⟩ := shape S
  obtain ⟨i,u,L,hL⟩ := reduce a b c d e f g
  exact ⟨i,u,(coords.trans L).trans F,fun v ↦ (hF _).trans (hL _)⟩
end HilbertModality.PlaneCubic
