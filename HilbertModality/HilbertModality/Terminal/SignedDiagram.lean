import HilbertModality.Terminal.Fields
import HilbertModality.Terminal.SignedForms

section SignedPowers

/-!
# The three powers of the radical in the cubic chart
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Module

theorem word_mem (p : Point) (i j t : ℕ) (h : t+1 ≤ i+j) :
    word p i j ∈ Words.layer B deg t := by
  have h3 (h : t ≤ 2) (a b : ℂ) : a • B 5 + b • B 6 ∈ Words.layer B deg t :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Words.word_mem B deg 5 h))
      (Submodule.smul_mem _ _ (Words.word_mem B deg 6 h))
  unfold word
  split <;> first
    | exact Submodule.zero_mem _
    | exact h3 (by omega) _ _
    | (apply Words.word_mem; simp [deg,xp,yp]; omega)

theorem factor (i : Fin 7) (h : 0 < deg i) :
    ∃ r s, xp i = xp r + xp s ∧ yp i = yp r + yp s ∧ deg i = deg s + 1 := by
  decide +revert

theorem powers (p : Point) (t : ℕ) : powerFromOne (law p) t = Words.layer B deg t := by
  apply Words.powers
  · intro i j
    rw [law_basis]
    apply word_mem
    unfold deg
    have := pos i
    have := pos j
    omega
  intro i r
  induction r generalizing i with
  | zero => simp [powerFromOne]
  | succ r ih =>
    intro h
    obtain ⟨a,b,hx,hy,he⟩ := factor i (by omega)
    rw [powerFromOne]
    refine Submodule.subset_span ⟨B a,B b,ih b (by omega),?_⟩
    rw [law_basis,← hx,← hy,basis_word]

theorem ranks (p : Point) (t : ℕ) (ht : t ≤ 3) :
    finrank ℂ (powerFromOne (law p) t) = (H.drop (t+1)).sum := by
  rw [powers,Words.layer_rank,Nat.card_eq_fintype_card]
  interval_cases t <;> decide

theorem mem (p : Point) : law p ∈ X H := by
  refine ⟨by decide,comm p,assoc p,?_,ranks p⟩
  exact Submodule.finrank_eq_zero.mp (ranks p 3 le_rfl)

end TerminalGeometry.BinaryPencil

end

end SignedPowers

section SignedChart

/-!
# Realization and uniqueness for every valid signed quartic
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

def chart (p : Point) : Locus H := ⟨law p.unit,mem _⟩

theorem chart_iff (X : Classes H) (hp : p.valid) (ha : p.form.a ≠ 0) :
    Has X.out.val p ↔ X = ofLaw (chart p) := by
  rw [eq_ofLaw_iff]
  have hm := Moves.unit ha
  constructor
  · intro h
    obtain ⟨x,y,hxy⟩ := (h.moves hm).presented rfl
    exact (isomorphic_iff_lawOrbit (rep_models X) (hxy.models X.out.property)).mp ⟨AlgEquiv.refl⟩
  intro h
  exact (inverse X.out.property (hm.valid hp) rfl
    (Parameters.change_model (rep_models X) h)).moves hm.symm

theorem exists_unique (hp : p.valid) : ∃! X : Classes H, Has X.out.val p := by
  obtain ⟨t,ht⟩ := TerminalQuartic.nonzero_chart hp.1
  have hm := Moves.shear p t
  have he (X : Classes H) : Has X.out.val p ↔ X = ofLaw (chart (p.shear t)) := by
    rw [← chart_iff X (hm.valid hp) ht]
    exact ⟨fun h ↦ h.moves hm,fun h ↦ h.moves hm.symm⟩
  exact ⟨_,(he _).mpr rfl,fun X ↦ (he X).mp⟩

def Vertex.algebra (v : Vertex) : Classes H := (exists_unique v.valid).choose

theorem Vertex.has (v : Vertex) : Has v.algebra.out.val v.point :=
  (exists_unique v.valid).choose_spec.1

theorem Vertex.eq_iff (v : Vertex) (X : Classes H) :
    X = v.algebra ↔ Has X.out.val v.point :=
  ⟨fun h ↦ h.symm ▸ v.has,fun h ↦ (exists_unique v.valid).unique h v.has⟩

end TerminalGeometry.BinaryPencil

end

end SignedChart

section SignedCurves

/-!
# Polynomial degenerations through one common chart
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Filter

structure Curve (F : ℂ → Point) : Prop where
  form : TerminalQuartic.Curve (fun t ↦ (F t).form)
  sign : ScalarCurve (fun t ↦ (F t).sign)

variable {F : ℂ → Point} {X Y : Classes H}

theorem Curve.shear (h : Curve F) (s : ℂ) : Curve (fun t ↦ (F t).shear s) :=
  ⟨h.form.shear s,h.sign⟩

theorem Curve.unit (h : Curve F) : Curve (fun t ↦ (F t).unit) :=
  ⟨⟨.const _,h.form.b,h.form.a.mul h.form.c,(h.form.a.pow 2).mul h.form.d,
    (h.form.a.pow 3).mul h.form.e⟩,h.form.a.mul h.sign⟩

theorem Curve.word (h : Curve F) (i j : ℕ) :
    VecCurve (fun t ↦ BinaryPencil.word (F t) i j) := by
  have hu : ScalarCurve (fun t ↦ (F t).sign - (F t).form.c) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using h.sign.add ((ScalarCurve.const (-1)).mul h.form.c)
  unfold BinaryPencil.word
  split <;> first
    | exact VecCurve.const _
    | exact (VecCurve.smul hu (.const _)).add
        (VecCurve.smul ((ScalarCurve.const 2).mul h.form.b) (.const _))
    | exact (VecCurve.smul ((ScalarCurve.const (-2)).mul h.form.d) (.const _)).add
        (VecCurve.smul ((ScalarCurve.const 3).mul (h.form.c.add h.sign)) (.const _))

theorem Curve.poly (h : Curve F) : PolynomialCurve (fun t ↦ law (F t)) := by
  apply curve_on_basis B
  intro i j
  simp only [law_basis]
  exact h.word _ _

theorem Curve.specializes (h : Curve F)
    (hs : ∀ t ≠ 0, Has X.out.val (F t)) (ht : Has Y.out.val (F 0)) : Y ≤ X := by
  obtain ⟨s,h₀⟩ := TerminalQuartic.nonzero_chart (ht.valid Y.out.property).1
  have hg := h.shear s
  have ht' := ht.moves (.shear _ s)
  have hy := (chart_iff Y (ht'.valid Y.out.property) h₀).mp ht'
  rw [hy,← ofLaw_rep X,ofLaw_le_iff]
  apply closure_of_curve hg.unit.poly _ 0
  filter_upwards [hg.form.nonzero h₀,eventually_cofinite_ne 0] with t ht' hn
  have hx := (hs t hn).moves (.shear _ s)
  exact (eq_ofLaw_iff X _).mp ((chart_iff X (hx.valid X.out.property) ht').mp hx)

end TerminalGeometry.BinaryPencil

end

end SignedCurves

section PencilRoot

/-!
# A zero of the quartic and normalization at a simple root
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

open Vertex

def Listed (p : Point) := ∃ v : Vertex, Moves p v.point

theorem Moves.pull (h : Moves p q) (hq : Listed q) : Listed p := by
  obtain ⟨v,hv⟩ := hq
  exact ⟨v,h.trans hv⟩

open Polynomial in
theorem root_of_last (a b c d : ℂ) (he : e ≠ 0) :
    ∃ s : ℂ, a+4*s*b+6*s^2*c+4*s^3*d+s^4*e = 0 := by
  let f : Polynomial ℂ := C a + C (4*b)*Polynomial.X^1 + C (6*c)*Polynomial.X^2 + C (4*d)*Polynomial.X^3 + C e*Polynomial.X^4
  have hu : f.degree ≠ 0 := by
    intro h
    have hn := coeff_eq_zero_of_degree_lt (p := f) (n := 4) (by rw [h]; norm_num)
    simp only [f,coeff_add,coeff_C_mul_X_pow,coeff_C] at hn
    norm_num at hn
    exact he hn
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root f hu
  rw [Polynomial.IsRoot] at hs
  simp only [f,eval_add,eval_mul,eval_pow,eval_C,eval_X] at hs
  exact ⟨s,by linear_combination hs⟩

theorem with_root (p : Point) :
    ∃ a b c d, Moves p ⟨⟨a,b,c,d,0⟩,p.sign⟩ := by
  by_cases he : p.form.e = 0
  · refine ⟨p.form.a,p.form.b,p.form.c,p.form.d,?_⟩
    rw [← he]
    exact .refl _
  obtain ⟨s,hs⟩ := root_of_last p.form.a p.form.b p.form.c p.form.d he
  let q := p.shear s
  refine ⟨q.form.e,q.form.d,q.form.c,q.form.b,?_⟩
  have ha : q.form.a = 0 := hs
  rw [← ha]
  exact (Moves.shear p s).trans (.swap _)

theorem simple_null (a : ℂ) (hd : d ≠ 0) :
    Listed ⟨⟨a,0,0,d,0⟩,0⟩ := by
  by_cases ha : a = 0
  · subst a
    refine ⟨triple,?_⟩
    convert Moves.stretch (Point.mk ⟨0,0,0,d,0⟩ 0) one_ne_zero (inv_ne_zero hd) using 1
    ext <;> simp [point,Point.stretch,hd]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (a/d) (by decide : 0 < 3)
  have hn : s ≠ 0 := fun h ↦ div_ne_zero ha hd (by rw [← hs,h]; norm_num)
  refine ⟨regular none,?_⟩
  convert Moves.stretch (Point.mk ⟨a,0,0,d,0⟩ 0) hn (inv_ne_zero ha) using 1
  ext <;> simp [point,Point.stretch,hs,ha]
  field_simp

theorem simple_signed (a : ℂ) (hd : d ≠ 0) (hk : k ≠ 0)
    (hb : -(4*b*d) = 3*k^2) :
    Moves ⟨⟨a,b,0,d,0⟩,k⟩ (regular (some (a*d^2/k^3))).point := by
  have he : b = -(3*k^2)/(4*d) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hd)]
    linear_combination -hb
  subst b
  have hs := div_ne_zero hk hd
  have hl := div_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 3 hk)
  convert Moves.stretch (Point.mk ⟨a,-(3*k^2)/(4*d),0,d,0⟩ k) hs hl using 1
  ext <;> simp only [point,Point.stretch] <;> field_simp <;> ring

theorem simple (hp : Point.valid ⟨⟨a,b,c,d,0⟩,k⟩) (hd : d ≠ 0) :
    Listed ⟨⟨a,b,c,d,0⟩,k⟩ := by
  let p : Point := ⟨⟨a,b,c,d,0⟩,k⟩
  let s := -c/(2*d)
  have hc : c+2*s*d = 0 := by unfold s; field_simp; ring
  let q := p.shear s
  have hm : Moves p ⟨⟨q.form.a,q.form.b,0,d,0⟩,k⟩ := by
    convert Moves.shear p s using 1
    ext <;> simp [p,q,Point.shear,Q.shear,hc]
  have hi := (hm.valid hp).2
  change q.form.a*0 - 4*q.form.b*d + 3*(0:ℂ)^2 = 3*k^2 at hi
  apply hm.pull
  by_cases hk : k = 0
  · have hb : q.form.b = 0 := by
      apply mul_right_cancel₀ hd
      rw [hk] at hi
      linear_combination -hi/4
    rw [hk,hb]
    exact simple_null _ hd
  exact ⟨_,simple_signed _ hd hk (by linear_combination hi)⟩

end TerminalGeometry.BinaryPencil

end

end PencilRoot

section SignedLimits

/-!
# Explicit arcs to the pure and triple vertices
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

theorem pure_below (X : Classes H) : Vertex.pure.algebra ≤ X := by
  obtain ⟨p,hp,hv⟩ := exists_point X.out.property
  obtain ⟨s,hs⟩ := TerminalQuartic.nonzero_chart hv.1
  let q := (p.shear s).unit
  have hq : Has X.out.val q := (hp.moves (.shear p s)).moves (.unit hs)
  have hf : Curve (fun t ↦ q.stretch t 1) := by
    simp only [Point.stretch,mul_one]
    exact ⟨⟨.const _,(ScalarCurve.const _).mul .param,(ScalarCurve.const _).mul (ScalarCurve.param.pow 2),
      (ScalarCurve.const _).mul (ScalarCurve.param.pow 3),(ScalarCurve.const _).mul (ScalarCurve.param.pow 4)⟩,
      (ScalarCurve.const _).mul (ScalarCurve.param.pow 2)⟩
  apply hf.specializes (fun t ht ↦ hq.moves (.stretch _ ht one_ne_zero))
  simpa [q,Point.unit,Point.stretch,Vertex.point] using Vertex.pure.has

theorem triple_finite (r : ℂ) : triple.algebra ≤ (regular (some r)).algebra := by
  let F (t : ℂ) : Point := ⟨⟨r*t^3,(-3/4)*t^2,0,1,0⟩,t⟩
  have hf : Curve F := ⟨⟨(ScalarCurve.const r).mul (ScalarCurve.param.pow 3),
    (ScalarCurve.const _).mul (ScalarCurve.param.pow 2),.const _,.const _,.const _⟩,.param⟩
  apply hf.specializes _ (by simpa [F,Vertex.point] using triple.has)
  intro t ht
  have he : F t = (regular (some r)).point.stretch t⁻¹ (t^3) := by
    ext <;> simp [F,Point.stretch,Vertex.point] <;> field_simp <;> ring
  rw [he]
  exact (regular (some r)).has.moves (.stretch _ (inv_ne_zero ht) (pow_ne_zero 3 ht))

theorem triple_below (s : Option ℂ) : triple.algebra ≤ (regular s).algebra := by
  cases s with
  | some r => exact triple_finite r
  | none =>
    let F (t : ℂ) : Point := ⟨⟨t^3,0,0,1,0⟩,0⟩
    have hf : Curve F := ⟨⟨ScalarCurve.param.pow 3,.const _,.const _,.const _,.const _⟩,.const _⟩
    apply hf.specializes _ (by simpa [F,Vertex.point] using triple.has)
    intro t ht
    have he : F t = (regular none).point.stretch t⁻¹ (t^3) := by
      ext <;> simp [F,Point.stretch,Vertex.point]
      field_simp
    rw [he]
    exact (regular none).has.moves (.stretch _ (inv_ne_zero ht) (pow_ne_zero 3 ht))

end TerminalGeometry.BinaryPencil

end

end SignedLimits

section SignedBranches

/-!
# The two exceptional regular parameters
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

theorem branch_move (hc : c^2 = 1) (ht : t ≠ 0) :
    Moves ⟨⟨0,0,c,t,0⟩,1⟩ (regular (some c)).point := by
  let p : Point := ⟨⟨0,0,c,t,0⟩,1⟩
  have he : p.shear (-c/(2*t)) = ⟨⟨c/t^2,-3/(4*t),0,t,0⟩,1⟩ := by
    ext <;> simp [p,Point.shear,Q.shear] <;> field_simp
    · linear_combination 32*c*t^5*hc
    · linear_combination -24*t^3*hc
    · ring
  refine (Moves.shear p (-c/(2*t))).trans ?_
  rw [he]
  have hm := simple_signed (b := -3/(4*t)) (c/t^2) ht one_ne_zero (by field_simp; ring)
  simpa only [one_pow,div_one,div_mul_cancel₀ c (pow_ne_zero 2 ht)] using hm

theorem branch (hc : c^2 = 1) (hw : w.point = ⟨⟨0,0,c,0,0⟩,1⟩) :
    w.algebra ≤ (regular (some c)).algebra := by
  let F (t : ℂ) : Point := ⟨⟨0,0,c,t,0⟩,1⟩
  have hf : Curve F := ⟨⟨.const _,.const _,.const _,.param,.const _⟩,.const _⟩
  apply hf.specializes _ (by rw [← show w.point = F 0 from hw]; exact w.has)
  intro t ht
  exact (regular (some c)).has.moves (branch_move hc ht).symm

theorem plus_below : plus.algebra ≤ (regular (some 1)).algebra :=
  branch (by norm_num) rfl

theorem minus_below : minus.algebra ≤ (regular (some (-1))).algebra :=
  branch (by norm_num) rfl

end TerminalGeometry.BinaryPencil

end

end SignedBranches

section SignedLeading

/-!
# The signed covariant only sees the two linear parts and the output determinant
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

open TerminalGeometry.TerminalQuartic (Leading)
local notation "φ" => algebraMap ℂ A.carrier

theorem kill (ha : HasHilbert A H) (hx : x ∈ maximal A ^ 2)
    (hy : y ∈ maximal A) (hz : z ∈ maximal A) : x*y*z = 0 := by
  have h : x*y*z ∈ maximal A ^ 4 := by
    rw [pow_succ,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hz
  rwa [show maximal A ^ 4 = ⊥ from ha.2.2.1,Ideal.mem_bot] at h

theorem cubic_congr {w : A.carrier} (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (hz : Leading (A := A) z w) :
    x*y*z = u*v*w := by
  linear_combination kill ha hx.error hy.left hz.left +
    kill ha hy.error hx.right hz.left + kill ha hz.error hx.right hy.right

theorem read_congr (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (f : Dual ℂ A.carrier) :
    read (A := A) f x y = read (A := A) f u v := by
  ext <;> simp only [read,pow_succ,pow_zero,one_mul,← mul_assoc,cubic_congr ha hx hx hx,
    cubic_congr ha hx hx hy,cubic_congr ha hx hy hy,cubic_congr ha hy hy hy]

def Four.combine (a b : ℂ) (x y : Four) : Four :=
  ⟨a*x.x+b*y.x,a*x.y+b*y.y,a*x.z+b*y.z,a*x.w+b*y.w⟩

theorem combine_tag (a b c d : ℂ) (r s : Four) :
    tag (Four.combine a b r s) (Four.combine c d r s) = (tag r s).times (a*d-b*c) := by
  ext <;> simp only [tag,Four.combine,bracket,Point.times,Q.times] <;> ring

theorem Frame.combine (hf : Frame A f g) (hx : x ∈ maximal A) (hy : y ∈ maximal A)
    (r : Dual ℂ A.carrier) :
    ∃ a b, read (A := A) r x y =
      Four.combine a b (read (A := A) f x y) (read (A := A) g x y) := by
  obtain ⟨a,b,he⟩ := hf.expand r
  have h₂ : x^2*y ∈ maximal A ^ 3 := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) hy
  have h₃ : x*y^2 ∈ maximal A ^ 3 := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hy 2)
  exact ⟨a,b,Four.ext (he _ (Ideal.pow_mem_pow hx 3)) (he _ h₂) (he _ h₃)
    (he _ (Ideal.pow_mem_pow hy 3))⟩

theorem Has.evaluate (h : Has A p) (ha : HasHilbert A H) (hu : u ∈ maximal A)
    (hv : v ∈ maximal A) (r s : Dual ℂ A.carrier) :
    ∃ a b c d l, tag (read (A := A) r u v) (read (A := A) s u v) = p.change a b c d l := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  obtain ⟨a,b,hx⟩ := TerminalQuartic.leading hg hu
  obtain ⟨c,d,hy⟩ := TerminalQuartic.leading hg hv
  obtain ⟨q,t,hr⟩ := hf.combine hu hv r
  obtain ⟨i,j,hs⟩ := hf.combine hu hv s
  refine ⟨a,b,c,d,(a*d-b*c)*(q*j-t*i),?_⟩
  rw [hr,hs,combine_tag,read_congr ha hx hy,read_congr ha hx hy,read_change,read_change,
    tag_change,Point.change_times]

end TerminalGeometry.BinaryPencil

end

end SignedLeading

section SignedOrder

/-!
# The order on signed quartics

The two double-double vertices each have one regular class above
them. All regular vertices have the triple vertex immediately below.
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

def level : Vertex → ℕ
  | .pure => 0
  | .regular _ => 2
  | _ => 1

def Below (w v : Vertex) : Prop :=
  w = v ∨ w = .pure ∨
    (w = triple ∧ ∃ t, v = regular t) ∨
    (w = plus ∧ v = regular (some 1)) ∨
    (w = minus ∧ v = regular (some (-1)))

theorem level_lt (h : Below w v) (hn : w ≠ v) : level w < level v := by
  rcases h with e|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hn e).elim
  · cases v <;> simp_all [level]
  all_goals simp [level]

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := Or.inl rfl
  le_antisymm w v h g := by
    by_contra hn
    exact (level_lt h hn).not_ge (level_lt g (Ne.symm hn)).le
  le_trans a b c hab hbc := by
    rcases hab with rfl|hp|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hbc
    · exact .inr (.inl hp)
    all_goals
      simp [Below] at hbc
      subst c
      simp [Below]

theorem below_iff : w ≤ v ↔ Below w v := Iff.rfl

def edge (v w : Vertex) : Prop := w ≤ v ∧ level w + 1 = level v

theorem level_strict (h : w < v) : level w < level v := level_lt h.le h.ne

theorem edge_iff : edge v w ↔ w ⋖ v := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨lt_of_le_of_ne h (fun he ↦ ?_),?_⟩
    · rw [he] at e
      omega
    · intro u i j
      have := level_strict i
      have := level_strict j
      omega
  · rintro ⟨h,hn⟩
    refine ⟨h.le,?_⟩
    have hr := level_strict h
    rcases below_iff.mp h.le with e|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (h.ne e).elim
    · cases v with
      | regular t =>
        exact (hn (c := triple) (by simp [lt_iff_le_not_ge,below_iff,Below])
          (by simp [lt_iff_le_not_ge,below_iff,Below])).elim
      | _ => simp_all [level]
    all_goals rfl

end TerminalGeometry.BinaryPencil

end

end SignedOrder

section SignedTests

/-!
# Closed polynomial conditions for the signed order
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

structure Poly {m : ℕ} (F : Law m → Point) : Prop where
  form : TerminalQuartic.Poly (fun β ↦ (F β).form)
  sign : PolyOn lawCoordinates (fun β ↦ (F β).sign)

def PolynomialTest (P : Point → ℂ) : Prop :=
  ∀ {m} {F : Law m → Point}, Poly F → PolyOn lawCoordinates (fun β ↦ P (F β))

def Specializes (p q : Point) : Prop :=
  ∀ P : Point → ℂ, PolynomialTest P → (∀ a b c d l, P (p.change a b c d l) = 0) → P q = 0

theorem Specializes.null (h : Specializes p q) (hz : p.sign = 0) : q.sign = 0 :=
  h Point.sign (fun {_ _} f ↦ f.sign) fun _ _ _ _ _ ↦ by rw [Point.change_sign,hz,mul_zero]

theorem Specializes.parameter (h : Specializes p q) (ht : p.form.J + t*p.sign^3 = 0) :
    q.form.J + t*q.sign^3 = 0 := by
  refine h (fun x ↦ x.form.J + t*x.sign^3)
    (fun {_ _} f ↦ (TerminalQuartic.poly_J f.form).add ((PolyOn.const _ t).mul (f.sign.pow 3))) ?_
  intro a b c d l
  simp only [Point.change_J,Point.change_sign]
  linear_combination ((a*d-b*c)^2*l)^3 * ht

theorem Specializes.pure (h : Specializes Vertex.pure.point q) : q.form.swap.minor = 0 := by
  refine h (fun x ↦ x.form.swap.minor)
    (fun {_ _} f ↦ (f.form.e.mul f.form.c).sub (f.form.d.pow 2)) ?_
  intros
  simp only [Vertex.point,Point.change,Q.swap,Q.minor,Q.times,Q.change]
  ring

theorem Specializes.square (h : Specializes p q) (hp : p.form = ⟨0,0,c,0,0⟩) :
    q.form.swap.squareTest = 0 := by
  refine h (fun x ↦ x.form.swap.squareTest) (fun {_ F} f ↦ TerminalQuartic.poly_squareTest
    (F := fun β ↦ (F β).form.swap) ⟨f.form.e,f.form.d,f.form.c,f.form.b,f.form.a⟩) ?_
  intros
  simp only [Point.change,hp,Q.swap,Q.squareTest,Q.times,Q.change]
  ring

theorem Specializes.below (h : Specializes v.point w.point) : w ≤ v := by
  rw [below_iff]
  rcases v with _|_|_|_|(_|t)
  · have h₁ := h.null rfl
    have h₂ := h.pure
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.swap,Q.minor,Below] at h₁ h₂ ⊢
  · have h₁ := h.null rfl
    have h₂ := h.parameter (t := 0) (by simp [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.J,Below] at h₁ h₂ ⊢
  · have h₁ := h.square (c := 1) rfl
    have h₂ := h.parameter (t := 1) (by simp [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.swap,Q.squareTest,Q.J,Below] at h₁ h₂ ⊢
  · have h₁ := h.square (c := -1) rfl
    have h₂ := h.parameter (t := -1) (by norm_num [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.swap,Q.squareTest,Q.J,Below] at h₁ h₂ ⊢
  · have h₁ := h.null rfl
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Below] at h₁ ⊢
  · have h₁ := h.parameter (t := t) (by simp [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.J,Below] at h₁ ⊢
    all_goals
      simp_all
      first | linear_combination h₁ | linear_combination -h₁

end TerminalGeometry.BinaryPencil

end

end SignedTests

section SignedObservation

/-!
# Polynomial observations in any basis of the radical
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {m : ℕ} {β : Law m} {F : Vec m →ₗ[ℂ] A.carrier}

def observe (β : Law m) (x y : Vec m) (f : Dual ℂ (Vec m)) : Four :=
  ⟨f (β (β x x) x),f (β (β x x) y),f (β x (β y y)),f (β (β y y) y)⟩

def extract (β : Law m) (x y : Vec m) (f g : Dual ℂ (Vec m)) : Point :=
  tag (observe β x y f) (observe β x y g)

theorem observe_model (hm : ∀ u v, F (β u v) = F u * F v)
    (x y : Vec m) (f : Dual ℂ A.carrier) :
    observe β x y (f.comp F) = read (A := A) f (F x) (F y) := by
  ext <;> simp only [observe,read,LinearMap.comp_apply,hm,pow_succ,pow_zero,one_mul]

theorem poly_linear {P : Law m → Vec m} (h : PolyVector P) (f : Dual ℂ (Vec m)) :
    PolyOn lawCoordinates (fun β ↦ f (P β)) := by
  let C := Pi.basisFun ℂ (Fin m)
  refine (PolyOn.sum (f := fun β i ↦ P β i * f (C i))
    (fun i ↦ (h i).mul (.const _ _))).congr (fun β ↦ ?_)
  have he := congrArg f (C.sum_repr (P β))
  simpa [C,map_sum] using he

theorem poly_bracket {x y : Law m → Vec m} (hx : PolyVector x) (hy : PolyVector y)
    (f g : Dual ℂ (Vec m)) :
    PolyOn lawCoordinates (fun β ↦ bracket (f (x β)) (f (y β)) (g (x β)) (g (y β))) :=
  ((poly_linear hx f).mul (poly_linear hy g)).sub ((poly_linear hy f).mul (poly_linear hx g))

theorem extract_poly (x y : Vec m) (f g : Dual ℂ (Vec m)) :
    Poly (fun β ↦ extract β x y f g) := by
  have a := PolyVector.const x
  have b := PolyVector.const y
  have r := (a.mul a).mul a
  have s := (a.mul a).mul b
  have t := a.mul (b.mul b)
  have u := (b.mul b).mul b
  have h₁ := poly_bracket r u f g
  have h₂ := (PolyOn.const lawCoordinates 3).mul (poly_bracket s t f g)
  refine ⟨⟨poly_bracket r s f g,?_,?_,?_,poly_bracket t u f g⟩,?_⟩
  all_goals simp only [extract,tag,observe,div_eq_mul_inv]
  · exact (poly_bracket r t f g).mul (.const _ _)
  · exact (h₁.add h₂).mul (.const _ _)
  · exact (poly_bracket s u f g).mul (.const _ _)
  · exact (h₁.sub h₂).mul (.const _ _)

end TerminalGeometry.BinaryPencil

end

end SignedObservation

section SignedSpecialization

/-!
# All class comparisons satisfy the signed polynomial tests
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {m : ℕ} {β : Law m} {F : Vec m →ₗ[ℂ] A.carrier}

theorem extract_model (h : Has A p) (ha : HasHilbert A H) (hm : ModelsLaw A β) :
    (∃ x y f g, extract β x y f g = p) ∧
    ∀ x y f g, ∃ a b c d l, extract β x y f g = p.change a b c d l := by
  obtain ⟨F,hi,hr,hF⟩ := hm
  have hh (u : A.carrier) : u ∈ LinearMap.range F ↔ u ∈ maximal A := by
    rw [hr,powerSpace,pow_one]
    rfl
  constructor
  · obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
    obtain ⟨u,rfl⟩ := (hh _).mpr hg.left
    obtain ⟨v,rfl⟩ := (hh _).mpr hg.right
    exact ⟨u,v,f.comp F,g.comp F,by rw [extract,observe_model hF,observe_model hF]⟩
  intro x y f g
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨a,b,c,d,l,he⟩ := h.evaluate ha ((hh _).mp ⟨x,rfl⟩) ((hh _).mp ⟨y,rfl⟩)
    (f.comp G) (g.comp G)
  rw [← observe_model hF,← observe_model hF,LinearMap.comp_assoc,LinearMap.comp_assoc,
    hG,LinearMap.comp_id,LinearMap.comp_id] at he
  exact ⟨a,b,c,d,l,he⟩

theorem specialize {X Y : Classes H} (h : Y ≤ X)
    (hx : Has X.out.val p) (hy : Has Y.out.val q) : Specializes p q := by
  intro P hp hs
  obtain ⟨x,y,f,g,he⟩ := (extract_model hy Y.out.property (rep_models Y)).1
  rw [← he]
  apply ((le_iff Y X).mp h).zero (hp (extract_poly x y f g))
  intro β hβ
  have hm := Parameters.change_model (rep_models X) hβ
  obtain ⟨a,b,c,d,l,hr⟩ := (extract_model hx X.out.property hm).2 x y f g
  exact (congrArg P hr).trans (hs a b c d l)

theorem reflect_order {v w : Vertex} (h : w.algebra ≤ v.algebra) : w ≤ v :=
  (specialize h v.has w.has).below

theorem injective : Function.Injective Vertex.algebra :=
  fun _ _ he ↦ le_antisymm (reflect_order he.le) (reflect_order he.ge)

end TerminalGeometry.BinaryPencil

end

end SignedSpecialization

section PencilNormal

/-!
# Exhaustion of the signed quartics by the proposed vertices
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

open Vertex

theorem null_last (hp : Point.valid ⟨⟨a,b,0,0,0⟩,k⟩) :
    Listed ⟨⟨a,b,0,0,0⟩,k⟩ := by
  have hk : k = 0 := by simpa [Q.I] using hp.2.symm
  subst k
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by
      rintro rfl
      exact hp.1 rfl
    refine ⟨Vertex.pure,?_⟩
    convert Moves.stretch (Point.mk ⟨a,0,0,0,0⟩ 0) one_ne_zero (inv_ne_zero ha) using 1
    ext <;> simp [point,Point.stretch,ha]
  let s := -a/(4*b)
  have ha : a+4*s*b = 0 := by unfold s; field_simp; ring
  refine ⟨triple,(Moves.shear _ s).trans ((Moves.swap _).trans ?_)⟩
  convert Moves.stretch (Point.mk ⟨0,0,0,b,0⟩ 0) one_ne_zero (inv_ne_zero hb) using 1
  · ext <;> simp [Point.swap,Point.shear,Q.swap,Q.shear,ha]
  ext <;> simp [point,Point.stretch,hb]

theorem signed_double (hk : k ≠ 0) (h : c^2 = k^2) :
    Listed ⟨⟨0,0,c,0,0⟩,k⟩ := by
  have hm := Moves.stretch (Point.mk ⟨0,0,c,0,0⟩ k) one_ne_zero (inv_ne_zero hk)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e|e
  · refine ⟨plus,?_⟩
    convert hm using 1
    ext <;> simp [point,Point.stretch,e,hk]
  refine ⟨minus,?_⟩
  convert hm using 1
  ext <;> simp [point,Point.stretch,e,hk]

theorem other_root (hc : c ≠ 0) (ha : a ≠ 0) (hp : Point.valid ⟨⟨a,0,c,0,0⟩,k⟩) :
    Listed ⟨⟨a,0,c,0,0⟩,k⟩ := by
  have hn : 6*c ≠ 0 := mul_ne_zero (by norm_num) hc
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-a/(6*c)) (by decide : 0 < 2)
  have he : a+6*s^2*c = 0 := by
    rw [hs]
    field_simp
    ring
  have hu : s ≠ 0 := fun h ↦ ha (by simpa [h] using he)
  let p : Point := ⟨⟨a,0,c,0,0⟩,k⟩
  have hm : Moves p ⟨⟨0,0,c,3*s*c,0⟩,k⟩ := by
    convert (Moves.shear p s).trans (.swap _) using 1
    ext <;> simp [p,Point.shear,Point.swap,Q.shear,Q.swap,he]
  exact hm.pull (simple (hm.valid hp) (by simp [hu,hc]))

theorem multiple (hp : Point.valid ⟨⟨a,b,c,0,0⟩,k⟩) :
    Listed ⟨⟨a,b,c,0,0⟩,k⟩ := by
  by_cases hc : c = 0
  · subst c
    exact null_last hp
  let p : Point := ⟨⟨a,b,c,0,0⟩,k⟩
  let s := -b/(3*c)
  have he : b+3*s*c = 0 := by unfold s; field_simp; ring
  let z := (p.shear s).form.a
  have hm : Moves p ⟨⟨z,0,c,0,0⟩,k⟩ := by
    convert Moves.shear p s using 1
    ext <;> simp [z,p,Point.shear,Q.shear,he]
  apply hm.pull
  by_cases hz : z = 0
  · rw [hz]
    have ht : c^2 = k^2 := by simpa [Q.I] using hp.2
    have hk : k ≠ 0 := fun h ↦ hc (by simpa [h] using ht)
    exact signed_double hk ht
  exact other_root hc hz (hm.valid hp)

theorem normalize (hp : p.valid) : Listed p := by
  obtain ⟨a,b,c,d,hm⟩ := with_root p
  apply hm.pull
  by_cases hd : d = 0
  · subst d
    exact multiple (hm.valid hp)
  exact simple (hm.valid hp) hd

end TerminalGeometry.BinaryPencil

end

end PencilNormal

section SignedDiagram

/-!
# All binary cubic pencils and their specialization order
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

theorem surjective : Function.Surjective Vertex.algebra := by
  intro X
  obtain ⟨p,hp,hv⟩ := exists_point X.out.property
  obtain ⟨v,hm⟩ := normalize hv
  exact ⟨v,((v.eq_iff X).mpr (hp.moves hm)).symm⟩

theorem compare_iff : w.algebra ≤ v.algebra ↔ w ≤ v := by
  refine ⟨reflect_order,fun h ↦ ?_⟩
  rcases below_iff.mp h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  · exact pure_below _
  · exact triple_below _
  · exact plus_below
  · exact minus_below

def diagram : Vertex ≃o Classes H where
  toEquiv := Equiv.ofBijective Vertex.algebra ⟨injective,surjective⟩
  map_rel_iff' := compare_iff

theorem diagram_has (v : Vertex) : Has (diagram v).out.val v.point := v.has

theorem arrow_iff (v w : Vertex) : Arrow (diagram v) (diagram w) ↔ edge v w :=
  (apply_covBy_apply_iff diagram).trans edge_iff.symm

theorem covers :
    Arrow (diagram v) (diagram w) ↔
      (w = .pure ∧ (v = triple ∨ v = plus ∨ v = minus)) ∨
      (w = triple ∧ ∃ t, v = regular t) ∨
      (w = plus ∧ v = regular (some 1)) ∨
      (w = minus ∧ v = regular (some (-1))) := by
  rw [arrow_iff]
  cases v <;> cases w <;> simp [edge,below_iff,Below,level]

end TerminalGeometry.BinaryPencil

end

end SignedDiagram

section ForgetSign

/-!
# Forgetting the sign of the quartic

The finite signed parameter t maps to −27/(64 t²), with the
usual conventions at zero and infinity.
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

abbrev Unsigned := TerminalQuartic.Vertex

def forgetParameter : Option ℂ → Option ℂ
  | none => some 0
  | some t => if t = 0 then none else some (TerminalQuartic.special/t^2)

def forget : Vertex → Unsigned
  | .pure => .pure
  | .triple => .triple
  | .plus | .minus => .double
  | .regular t => .regular (forgetParameter t)

theorem Moves.unsigned {A : LocalModel} (h : Moves p q)
    (hu : TerminalQuartic.Has A p.form) : TerminalQuartic.Has A q.form := by
  induction h with
  | refl _ => exact hu
  | swap _ => exact hu.swap
  | shear _ s => exact hu.shear s
  | @stretch p s l hs hl =>
    apply hu.scale (t := l⁻¹) one_ne_zero hs
    all_goals
      simp [Point.stretch]
      field_simp
    all_goals ring
  | trans _ _ ih jh => exact jh (ih hu)

theorem unsigned_normal (t : ℂ) :
    TerminalQuartic.Has (TerminalQuartic.diagram (forget (regular (some t)))).out.val
      (regular (some t)).point.form := by
  have h := TerminalQuartic.diagram_has (forget (regular (some t)))
  by_cases ht : t = 0
  · subst t
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3/4 : ℂ) (by decide : 0 < 2)
    have hn : r ≠ 0 := by rintro rfl; norm_num at hr
    simp only [forget,forgetParameter,if_pos rfl,TerminalQuartic.Vertex.form,Q.regular] at h
    simpa [hr,forget,forgetParameter,Vertex.point,TerminalQuartic.normal] using h.weight hn
  let s := TerminalQuartic.special/t^2
  have hs : s ≠ 0 := div_ne_zero TerminalQuartic.special_ne (pow_ne_zero _ ht)
  let r := t/(-3/4)
  have hr : r ≠ 0 := div_ne_zero ht (by norm_num)
  have h₁ : r^3*s = t := by unfold r s TerminalQuartic.special; field_simp; ring
  have h₂ : r^2*s = -3/4 := by unfold r s TerminalQuartic.special; field_simp; ring
  change TerminalQuartic.Has _ (TerminalQuartic.Vertex.regular _).form at h
  rw [TerminalQuartic.Vertex.form,forgetParameter,if_neg ht,Q.regular,if_neg hs] at h
  have he := h.weight hr
  rw [h₁,h₂] at he
  exact he

theorem unsigned_point (v : Vertex) :
    TerminalQuartic.Has (TerminalQuartic.diagram (forget v)).out.val v.point.form := by
  rcases v with _|_|_|_|(_|t)
  · exact TerminalQuartic.diagram_has _
  · exact TerminalQuartic.diagram_has _
  · exact TerminalQuartic.diagram_has _
  · apply (TerminalQuartic.diagram_has .double).scale (t := -1) one_ne_zero one_ne_zero
    all_goals norm_num [Vertex.point,TerminalQuartic.Vertex.form]
  · simpa [forget,forgetParameter,TerminalQuartic.Vertex.form,Q.regular,
      TerminalQuartic.normal,Vertex.point] using TerminalQuartic.diagram_has (.regular (some 0))
  exact unsigned_normal t

def project (X : Classes H) : Classes TerminalQuartic.H :=
  TerminalQuartic.diagram (forget (diagram.symm X))

theorem project_diagram (v : Vertex) :
    project (diagram v) = TerminalQuartic.diagram (forget v) := by simp [project]

theorem project_has {X : Classes H} (h : Has X.out.val p) :
    TerminalQuartic.Has (project X).out.val p.form := by
  obtain ⟨v,hm⟩ := normalize (h.valid X.out.property)
  have he : X = diagram v := (v.eq_iff X).mpr (h.moves hm)
  rw [he,project_diagram]
  exact hm.symm.unsigned (unsigned_point v)

end TerminalGeometry.BinaryPencil

end

end ForgetSign

section SignedReflection

/-!
# The involution changing the sign of the middle invariant
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

def Point.reverse (p : Point) : Point := ⟨p.form,-p.sign⟩

def Vertex.reverse : Vertex → Vertex
  | plus => minus
  | minus => plus
  | regular t => regular (t.map Neg.neg)
  | w => w

@[simp] theorem Vertex.involution (v : Vertex) : v.reverse.reverse = v := by
  rcases v with _|_|_|_|(_|t) <;> simp [reverse]

theorem Moves.reverse (hm : Moves p q) : Moves p.reverse q.reverse := by
  induction hm with
  | refl _ => exact .refl _
  | swap _ => exact .swap _
  | shear _ s => exact .shear _ s
  | @stretch p s l hs hl =>
    have he : (p.stretch s l).reverse = p.reverse.stretch s l := by
      simp [Point.reverse,Point.stretch]
    rw [he]
    exact .stretch _ hs hl
  | trans _ _ ih jh => exact ih.trans jh

theorem Vertex.reverse_point (v : Vertex) : Moves v.point.reverse v.reverse.point := by
  have hm (p : Point) := Moves.stretch p (s := 1) (l := -1) one_ne_zero (by norm_num)
  rcases v with _|_|_|_|(_|t)
  · simpa [point,reverse,Point.reverse] using Moves.refl Vertex.pure.point
  · simpa [point,reverse,Point.reverse] using Moves.refl triple.point
  · simpa [point,reverse,Point.reverse,Point.stretch] using hm plus.point.reverse
  · simpa [point,reverse,Point.reverse,Point.stretch] using hm minus.point.reverse
  · simpa [point,reverse,Point.reverse] using Moves.refl (regular none).point
  have h := Moves.stretch (regular (some t)).point.reverse (s := -1) (l := -1)
    (by norm_num) (by norm_num)
  simpa [point,reverse,Point.reverse,Point.stretch,show (-1 : ℂ)^3 = -1 by norm_num] using h

theorem reverse_mono : Monotone Vertex.reverse := by
  intro v w h
  rcases below_iff.mp h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [below_iff,Below,Vertex.reverse]

def reverse : Vertex ≃o Vertex where
  toFun := Vertex.reverse
  invFun := Vertex.reverse
  left_inv := Vertex.involution
  right_inv := Vertex.involution
  map_rel_iff' := ⟨fun h ↦ by simpa using reverse_mono h,fun h ↦ reverse_mono h⟩

def involution : Classes H ≃o Classes H := (diagram.symm.trans reverse).trans diagram

@[simp] theorem involution_diagram (v : Vertex) : involution (diagram v) = diagram v.reverse := by
  simp [involution,reverse]

theorem twice : Function.Involutive involution := by
  intro X
  obtain ⟨v,rfl⟩ := diagram.surjective X
  simp

theorem involution_has (h : Has X.out.val p) : Has (involution X).out.val p.reverse := by
  obtain ⟨v,hm⟩ := normalize (h.valid X.out.property)
  have he : X = diagram v := (v.eq_iff X).mpr (h.moves hm)
  rw [he,involution_diagram]
  exact (diagram_has v.reverse).moves (hm.reverse.trans v.reverse_point).symm

end TerminalGeometry.BinaryPencil

end

end SignedReflection

section SignedFibers

/-!
# Each quartic fiber is one orbit of the sign involution
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

theorem forget_eq {r s : Option ℂ} :
    forgetParameter s = forgetParameter r ↔ s = r ∨ s = r.map Neg.neg := by
  rcases s with _|s <;> rcases r with _|r
  · simp [forgetParameter]
  · by_cases hr : r = 0
    · simp [hr,forgetParameter]
    simp [forgetParameter,hr,Ne.symm (div_ne_zero TerminalQuartic.special_ne (pow_ne_zero 2 hr))]
  · by_cases hs : s = 0
    · simp [hs,forgetParameter]
    simp [forgetParameter,hs,TerminalQuartic.special_ne]
  by_cases hs : s = 0
  · subst s
    by_cases hr : r = 0 <;> simp [forgetParameter,hr,Ne.symm]
  by_cases hr : r = 0
  · subst r
    simp [forgetParameter,hs]
  simp only [forgetParameter,if_neg hr,if_neg hs,Option.map_some,Option.some.injEq]
  rw [div_eq_div_iff (pow_ne_zero _ hs) (pow_ne_zero _ hr),
    mul_right_inj' TerminalQuartic.special_ne,eq_comm,sq_eq_sq_iff_eq_or_eq_neg]

theorem forget_fiber : forget w = forget v ↔ w = v ∨ w = v.reverse := by
  cases v <;> cases w <;> simp [forget,Vertex.reverse,forget_eq]

theorem project_fiber {Y : Classes H} :
    project Y = project X ↔ Y = X ∨ Y = involution X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  obtain ⟨w,rfl⟩ := diagram.surjective Y
  simp [project_diagram,forget_fiber]

theorem onto : Function.Surjective project := by
  intro U
  obtain ⟨v,rfl⟩ := TerminalQuartic.diagram.surjective U
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (v.form.I/3) (by decide : 0 < 2)
  have hv : Point.valid ⟨v.form,k⟩ := ⟨v.nonzero,by simp only [hk]; ring⟩
  obtain ⟨X,hX,_⟩ := exists_unique hv
  exact ⟨X,(v.eq_iff _).mpr (project_has hX)⟩

theorem fixed (v : Vertex) : involution (diagram v) = diagram v ↔
    v = .pure ∨ v = .triple ∨ v = .regular none ∨ v = .regular (some 0) := by
  rcases v with _|_|_|_|(_|t) <;> simp [Vertex.reverse]
  exact neg_eq_self ℂ ℂ

end TerminalGeometry.BinaryPencil

end

end SignedFibers

section SignedQuotient

/-!
# The quartic order and Hasse diagram are both quotients by the sign involution
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

theorem branch_iff {t : Option ℂ} :
    forgetParameter t = some TerminalQuartic.special ↔ t = some 1 ∨ t = some (-1) := by
  simpa [show forgetParameter (some 1) = some TerminalQuartic.special by simp [forgetParameter]]
    using (forget_eq (s := t) (r := some 1))

theorem forget_le : forget w ≤ forget v ↔ w ≤ v ∨ w ≤ v.reverse := by
  cases v <;> cases w <;>
    simp [TerminalQuartic.le_def,TerminalQuartic.Below,forget,below_iff,Below,Vertex.reverse,
      branch_iff,forget_eq,Option.map_eq_some_iff,neg_eq_iff_eq_neg]
  exact or_comm

theorem forget_level (v : Vertex) : TerminalQuartic.level (forget v) = level v := by
  cases v <;> rfl

theorem reverse_level (v : Vertex) : level v.reverse = level v := by
  cases v <;> rfl

theorem edge_le {v w : TerminalQuartic.Vertex} :
    TerminalQuartic.edge v w ↔
      w ≤ v ∧ TerminalQuartic.level w+1 = TerminalQuartic.level v := by
  rw [TerminalQuartic.edge_iff]
  exact ⟨fun ⟨h,e⟩ ↦ ⟨h.le,e⟩,fun ⟨h,e⟩ ↦
    ⟨lt_of_le_of_ne h (fun h ↦ by rw [h] at e; omega),e⟩⟩

theorem forget_edge :
    TerminalQuartic.edge (forget v) (forget w) ↔ edge v w ∨ edge v.reverse w := by
  rw [edge_le,forget_le,forget_level,forget_level,or_and_right]
  simp only [edge,reverse_level]

theorem project_le {Y : Classes H} : project Y ≤ project X ↔ Y ≤ X ∨ Y ≤ involution X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  obtain ⟨w,rfl⟩ := diagram.surjective Y
  simp [project_diagram,forget_le]

theorem project_arrow {Y : Classes H} :
    Arrow (project X) (project Y) ↔ Arrow X Y ∨ Arrow (involution X) Y := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  obtain ⟨w,rfl⟩ := diagram.surjective Y
  simp only [project_diagram,involution_diagram,arrow_iff,TerminalQuartic.arrow_iff,forget_edge]

end TerminalGeometry.BinaryPencil

end

end SignedQuotient
