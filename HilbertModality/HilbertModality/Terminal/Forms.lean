import HilbertModality.CubicFlex

section CubicEquation

/-!
# The equation dual to the action of a matrix on cubics

We use the symmetry identities of PlaneCubic.Sym. The carrier V
can be any complex vector space.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

structure Solution (A : Module.End ℂ V) (t : ℂ) where
  val : V → V → V → ℂ
  first (x y z) : val x y z = val y x z
  last (x y z) : val x y z = val x z y
  add (x y z w) : val (x+y) z w = val x z w + val y z w
  smul (c : ℂ) (x y z) : val (c • x) y z = c * val x y z
  equation (x y z) : val (A x) y z + val x (A y) z + val x y (A z) = t * val x y z

abbrev Triple (V : Type) := V × V × V

def Bounds (A : Module.End ℂ V) (t : ℂ) (m : ℕ) : Prop :=
  ∃ S : Set (Triple V), S.Finite ∧ S.ncard ≤ m ∧
    ∀ C : Solution A t, (∀ p ∈ S, C.val p.1 p.2.1 p.2.2 = 0) → ∀ v, C.val v v v = 0

namespace Solution

variable (C : Solution A t)

theorem cycle (x y z : V) : C.val x y z = C.val y z x :=
  (C.first _ _ _).trans (C.last _ _ _)

theorem reverse (x y z : V) : C.val x y z = C.val z y x :=
  (C.last _ _ _).trans (C.cycle _ _ _)

def read (y z : V) : Dual ℂ V where
  toFun x := C.val x y z
  map_add' x w := C.add x w y z
  map_smul' c x := C.smul c x y z

theorem on_span {S : Set V} {y z : V} (h : ∀ x ∈ S, C.val x y z = 0)
    {x : V} (hx : x ∈ Submodule.span ℂ S) : C.val x y z = 0 :=
  (show Submodule.span ℂ S ≤ LinearMap.ker (C.read y z) from
    Submodule.span_le.mpr (fun v hv ↦ h v hv)) hx

theorem on_basis {ι : Type} {W : Submodule ℂ V} (b : Basis ι ℂ W) {y z : V}
    (h : ∀ i, C.val (b i).val y z = 0) {x : V} (hx : x ∈ W) : C.val x y z = 0 := by
  have he : Submodule.span ℂ (Set.range (W.subtype ∘ b)) = W := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  rw [← he] at hx
  apply C.on_span _ hx
  rintro _ ⟨i,rfl⟩
  exact h i

end Solution

end TerminalGeometry.Terminal.Cubic

end

end CubicEquation

section SignedForms

/-!
# Symmetric and alternating solutions of a centered equation

Write A = T - (t/2)I. The dual eigenspace at t on quadrics consists
of symmetric bilinear forms on which A is skew-adjoint. Passing to
the image of A exchanges symmetric and alternating forms.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}

abbrev Bilin (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] Dual ℂ V

def sign (s : Bool) : ℂ := if s then -1 else 1

def solutions (A : Module.End ℂ V) (s : Bool) : Submodule ℂ (Bilin V) where
  carrier := {C | (∀ x y, C y x = sign s * C x y) ∧
    ∀ x y, C (A x) y = -C x (A y)}
  zero_mem' := by simp
  add_mem' := by
    intro C E h g
    exact ⟨fun x y ↦ by
      simp only [LinearMap.add_apply,h.1 x y,g.1 x y,mul_add],
      fun x y ↦ by simp only [LinearMap.add_apply,h.2 x y,g.2 x y,neg_add]⟩
  smul_mem' := by
    intro c C h
    exact ⟨fun x y ↦ by
      simp only [LinearMap.smul_apply,smul_eq_mul,h.1 x y,mul_left_comm c],
      fun x y ↦ by simp only [LinearMap.smul_apply,smul_eq_mul,h.2 x y,mul_neg]⟩

abbrev size (A : Module.End ℂ V) (s : Bool) := finrank ℂ (solutions A s)

theorem opposite (C : solutions A s) (x y : V) :
    C.val y x = sign s * C.val x y := C.property.1 x y

theorem balanced (C : solutions A s) (x y : V) :
    C.val (A x) y = -C.val x (A y) := C.property.2 x y

theorem shift_eq (C : solutions A s) (a : ℂ) (x y : V) :
    C.val ((A-a • 1) x) y = -C.val x ((A+a • 1) y) := by
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_sub,map_add,map_smul,smul_eq_mul,balanced]
  ring

theorem vanishes (C : solutions A true) (x : V) : C.val x x = 0 := by
  have := opposite C x x
  rw [sign,if_pos rfl] at this
  linear_combination this / 2

end TerminalGeometry.Terminal.Quadrics

end

end SignedForms

section TriangleCount

/-!
# Upper-triangular entries, with and without the diagonal
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}

def triangle (n : ℕ) (s : Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ if s then p.1 < p.2 else p.1 ≤ p.2

theorem triangle_count (n : ℕ) :
    2 * (triangle n false).card = n^2+n ∧
    2 * (triangle n true).card + n = n^2 := by
  let F := fun s ↦ (triangle n s).image Prod.swap
  have hm (p : Fin n × Fin n) (s : Bool) : p ∈ F s ↔ p.swap ∈ triangle n s := by
    rw [show F s = _ from rfl,Finset.mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    exact fun hp ↦ ⟨_,hp,rfl⟩
  have hc (s : Bool) := Finset.card_union_add_card_inter (triangle n s) (F s)
  have hF (s : Bool) : (F s).card = (triangle n s).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  constructor
  · have hu : triangle n false ∪ F false = Finset.univ := by
      ext p
      rw [Finset.mem_union,hm]
      simp only [triangle,Finset.mem_filter,Finset.mem_univ,true_and,Prod.fst_swap,
        Prod.snd_swap,Bool.false_eq_true,if_false,iff_true]
      exact le_total _ _
    have hi : triangle n false ∩ F false = Finset.univ.diag := by
      ext p
      rw [Finset.mem_inter,hm]
      simp [triangle]
      omega
    have := hc false
    rw [hu,hi,hF,Finset.diag_card,Finset.card_univ,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,← sq] at this
    omega
  have hu : triangle n true ∪ F true = Finset.univ.offDiag := by
    ext p
    rw [Finset.mem_union,hm]
    simp [triangle]
  have hi : triangle n true ∩ F true = ∅ := by
    ext p
    rw [Finset.mem_inter,hm]
    simp [triangle]
    omega
  have := hc true
  rw [hu,hi,hF,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,
    Finset.card_empty,← sq] at this
  have : n ≤ n^2 := by nlinarith
  omega

end TerminalGeometry.Terminal.Quadrics

end

end TriangleCount

section QuadraticBudget

/-!
# Adding the costs of the successive matrix and form restrictions

The self step flips the sign. A pair of nonzero opposite eigenvalues
has a joint scalar cost of at most one.
-/
namespace TerminalGeometry.Terminal.Quadrics

def weight (s : Bool) (n z : ℕ) := if s then n+z else n-z

def Budget (s : Bool) (n z k u : ℕ) : Prop :=
  2*(k + 2*u) + weight s n z ≤ 2*(n^2+n)

variable {n m p h l z k u k' u' : ℕ}

theorem self_add (s : Bool) (hn : m + h = n) (hz : z ≤ h)
    (hc : k ≤ k' + 2*m*h) (hu : u ≤ u' + (triangle h s).card)
    (hb : Budget (!s) m z k' u') : Budget s n h k u := by
  subst n
  have hs := triangle_count h
  have he : (m+h)^2 = m^2 + 2*m*h + h^2 := by ring
  cases s <;> simp only [Budget,weight,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true] at hb ⊢ <;> omega

theorem two_square (hh : 0 < h) (l : ℕ) :
    4*h*l+2 ≤ 2*h^2+2*l^2+h+l := by
  rcases Nat.eq_zero_or_pos l with hl|hl
  · subst l
    nlinarith
  have hl' : 2 ≤ h+l := by omega
  rcases le_total h l with hle|hle <;>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle <;> nlinarith [Nat.zero_le (d^2)]

theorem paired_add (s : Bool) (hn : m+h = n) (hm : p+l = m) (hh : 0 < h)
    (hc : k ≤ k' + 2*p*l + 2*m*h + 1) (hu : u ≤ u' + h*l)
    (hb : Budget s p 0 k' u') : Budget s n 0 k u := by
  have he : n^2 = p^2 + 2*p*l + l^2 + 2*m*h + h^2 := by
    rw [← hn,← hm]
    ring
  have hh' : 4*(h*l)+2 ≤ 2*h^2+2*l^2+h+l := by
    rw [← mul_assoc]
    exact two_square hh l
  simp only [Budget,weight,Nat.sub_zero,add_zero,ite_self] at hb ⊢
  omega

end TerminalGeometry.Terminal.Quadrics

end QuadraticBudget

section MirrorPenalty

/-!
# The extra cost of a pair of opposite eigenvalues

If the two kernel dimensions are h and l, the loss in the doubled
bound is 2(h-l)²+h+l-2. This estimate allows zero as another
eigenvalue and includes the case of a missing opposite eigenvalue.
-/
namespace TerminalGeometry.Terminal.Quadrics

variable {n m p h l z y k u k' u' : ℕ}

theorem mirror_add (hn : m+h = n) (hm : p+l = m)
    (hy : y ≤ z) (hz : z ≤ n)
    (hc : k ≤ k' + 2*p*l + 2*m*h + 1) (hu : u ≤ u' + h*l)
    (hb : Budget false p y k' u') :
    2*(k+2*u) + (n-z) + 2*(h^2+l^2) + h+l ≤ 2*(n^2+n) + 4*(h*l)+2 := by
  have he : n^2 = p^2 + 2*p*l + l^2 + 2*m*h + h^2 := by
    rw [← hn,← hm]
    ring
  simp only [Budget,weight,Bool.false_eq_true,if_false] at hb
  omega

theorem penalty (h l : ℕ) : 2*h + 4*(h*l) ≤ 2*(h^2+l^2)+h+l := by
  rcases lt_or_ge l h with hl|hl
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
    nlinarith [Nat.zero_le (d^2)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  nlinarith [Nat.zero_le (d^2)]

theorem penalty_zero (hh : 0 < h) (he : 2*(h^2+l^2)+h+l ≤ 4*(h*l)+2) :
    h = 1 ∧ l = 1 := by
  have := penalty h l
  have ha : h = 1 := by omega
  subst h
  constructor
  · rfl
  nlinarith

end TerminalGeometry.Terminal.Quadrics

end MirrorPenalty
