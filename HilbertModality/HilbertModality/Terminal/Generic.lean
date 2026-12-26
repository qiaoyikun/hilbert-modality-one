import HilbertModality.AxisCount
import HilbertModality.LargeEmbedding
import HilbertModality.Terminal.Deficit
import HilbertModality.Terminal.Dimension
import HilbertModality.Terminal.Strings

section TwistTopology

/-!
# Field automorphisms act by homeomorphisms of the quotient topology

Transport the coefficients of a principal open along with the law.
No assumption on the number of classes is needed.
-/

noncomputable section
open HilbertModality MvPolynomial TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} (σ : ℂ ≃+* ℂ)

def twistLaw (b : LawSpace H) : LawSpace H :=
  ⟨conjugate σ b.val,conjugate_locus σ b.mem⟩

theorem twistLaw_basic (p : LawPoly (radicalDim H)) :
    twistLaw σ ⁻¹' LawSpace.basic (H := H) p =
      LawSpace.basic (MvPolynomial.map (σ.symm : ℂ →+* ℂ) p) := by
  ext b
  change eval (lawCoordinates (conjugate σ b.val)) p ≠ 0 ↔
    eval (lawCoordinates b.val) (MvPolynomial.map _ p) ≠ 0
  rw [coord_conjugate,← (map_ne_zero_iff σ.symm σ.symm.injective),
    ← RingEquiv.coe_toRingHom σ.symm,eval₂_comp,eval_map]
  rw [show (σ.symm : ℂ →+* ℂ) ∘ σ ∘ lawCoordinates b.val = lawCoordinates b.val
    from funext fun i ↦ σ.symm_apply_apply _]

theorem continuous_twistLaw (H : HF) : Continuous (twistLaw σ (H := H)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨p,rfl⟩
  rw [twistLaw_basic]
  exact LawSpace.basic_open _

theorem continuous_twistOrder (H : HF) : Continuous (twistOrder σ H) := by
  rw [(quotient_laws H).continuous_iff,
    show twistOrder σ H ∘ LawSpace.classOf = LawSpace.classOf ∘ twistLaw σ from
      funext fun b ↦ twistClass_law σ b.locus]
  exact (quotient_laws H).continuous.comp (continuous_twistLaw σ H)

def twistHomeomorph (H : HF) : Classes H ≃ₜ Classes H where
  toEquiv := (twistOrder σ H).toEquiv
  continuous_toFun := continuous_twistOrder σ H
  continuous_invFun := continuous_twistOrder σ.symm H

end TerminalGeometry.Parameters

end

end TwistTopology

section OpenInDense

/-!
# Dense constructible families contain a relative open

Use a principal open in law space and the openness of the map to
isomorphism classes. No Hausdorff or finiteness assumption is needed.
-/

open HilbertModality TerminalGeometry.Presentation MvPolynomial
namespace TerminalGeometry.Moduli

variable {H : HF} {S T : Set (Classes H)}

theorem Constructible.contains_open (hc : Constructible S) (hi : IsIrreducible T)
    (hs : S ⊆ T) (hd : T ⊆ closure S) :
    ∃ U : Set (Classes H), IsOpen U ∧ (T ∩ U).Nonempty ∧ T ∩ U ⊆ S := by
  have he := Set.Subset.antisymm (closure_mono hs) (closure_minimal hd isClosed_closure)
  have hir : IsIrreducible S := isIrreducible_iff_closure.mp (he.symm ▸ hi.closure)
  obtain ⟨p,hp,h⟩ := principal_open_of_constructible hc ((irreducible_iff_prime S).mp hir)
  refine ⟨_,open_laws H _ (LawSpace.basic_open p),?_,?_⟩
  · have hn : p ∉ equations (laws S) := hp
    rw [mem_equations] at hn
    push_neg at hn
    obtain ⟨b,hb,he⟩ := hn
    let x : LawSpace H := ⟨b,laws_subset _ hb⟩
    exact ⟨x.classOf,hs ((mem_laws S x.locus).mp hb),x,he,rfl⟩
  rintro _ ⟨ha,⟨b,hb,rfl⟩⟩
  have hv := h _ ((Moduli.mem_closure S b).mp (hd ha)) hb
  obtain ⟨c,hc,he⟩ := hv
  obtain rfl := lawCoordinates_injective he
  exact (mem_laws S b.locus).mp hc

theorem Constructible.meets_dense {V : Set (Classes H)} (hc : Constructible S)
    (hi : IsIrreducible T) (hs : S ⊆ T) (hd : T ⊆ closure S)
    (hv : V ⊆ T) (he : T ⊆ closure V) : (S ∩ V).Nonempty := by
  obtain ⟨U,hu,⟨x,hx,hxu⟩,h⟩ := hc.contains_open hi hs hd
  obtain ⟨a,ha,hv'⟩ := mem_closure_iff.mp (he hx) U hu hxu
  exact ⟨a,h ⟨hv hv',ha⟩,hv'⟩

end TerminalGeometry.Moduli

end OpenInDense

section DenseConjugates

/-!
# A criterion for a dense field-automorphism orbit

For an irreducible family of laws of dimension d a class with
Zariski-dense conjugates has parameter count plus orbit dimension d,
and the converse holds. The orbit dimensions in the family can vary.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli TerminalGeometry.Presentation
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)} {a : Classes H}

theorem FixedFamily.fixed_closure (hs : FixedFamily k ∅ S) :
    FixedFamily k ∅ (closure S) := fun σ hσ _ ha ↦
  Set.MapsTo.closure (f := twistOrder σ H) (hs σ hσ) (continuous_twistOrder σ H) ha

theorem fixed_classOrbit (k : Subfield ℂ) (a : Classes H) :
    FixedFamily k ∅ (classOrbit k a) := by
  intro σ hσ b hb
  rw [← classOrbit_eq_iff,hσ.classOrbit_eq]
  exact classOrbit_eq_iff.mpr hb

theorem FixedFamily.conjugates_subset (h : FixedFamily k ∅ S) (ha : a ∈ S) :
    classOrbit k a ⊆ S := by
  rintro _ ⟨σ,hσ,rfl⟩
  exact h σ hσ _ ha

theorem FixedFamily.dense_iff (hs : FixedFamily k ∅ S) (hi : IsIrreducible S)
    (ha : a ∈ S) :
    S ⊆ closure (classOrbit k a) ↔ natDim (tableMax k a) = lawDim (laws S) := by
  rw [dense_in_iff (hs.conjugates_subset ha) hi,← classOrbit_law,family_shift,family_shift]
  exact (add_natDim_injective (offset H)).eq_iff.symm

end TerminalGeometry.Parameters

end

end DenseConjugates

section GenericClasses

/-!
# Dense conjugacy in an irreducible space of classes

In the equality case the presentation dimension must already be
maximal. The parameter count is then the generic dimension difference.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Parameters

variable {H : HF} {d : ℕ} (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (k : Subfield ℂ) (a : Classes H)

theorem fixed_top : FixedFamily k ∅ (topLevel H) := by
  rw [topLevel_eq]
  exact fixed_stratum k H _

include hi in
theorem irreducible_top : IsIrreducible (topLevel H) :=
  ⟨topLevel_nonempty ⟨hi.1.choose⟩,hi.2.open_subset (topLevel_open _) (Set.subset_univ _)⟩

theorem dense_mem_top (h : Dense (classOrbit k a)) : a ∈ topLevel H := by
  obtain ⟨_,ha,σ,hσ,rfl⟩ := h.inter_open_nonempty _ (topLevel_open H)
    (topLevel_nonempty ⟨a⟩)
  exact (fixed_top k).conjugates_subset ha (classOrbit_eq_iff.mp (hσ.classOrbit_eq a))

include hi hd

theorem dense_count : Dense (classOrbit k a) ↔ count k a + fiberDimension a = d := by
  rw [dense_iff_closure_eq,← Set.univ_subset_iff,dense_in_iff (Set.subset_univ _) hi,
    classOrbit_presentation,hd]
  exact ⟨fun he ↦ le_antisymm (natDim_le_natDim.mp he.le) (natDim_le_natDim.mp he.ge),
    fun he ↦ congrArg natDim he⟩

theorem dense_top : Dense (classOrbit k a) ↔
    a ∈ topLevel H ∧ count k a = d - maxFiber H := by
  have hl := maxFiber_bound ⟨hi.1.choose⟩ hd
  constructor
  · intro ha
    have ht := dense_mem_top k a ha
    have he := (dense_count hi hd k a).mp ha
    rw [show fiberDimension a = maxFiber H from ht] at he
    exact ⟨ht,by omega⟩
  rintro ⟨ha,hc⟩
  exact (dense_count hi hd k a).mpr (by
    rw [hc,show fiberDimension a = maxFiber H from ha,Nat.sub_add_cancel hl])

end TerminalGeometry.Parameters

end

end GenericClasses

section NonmaximalCounts

open HilbertModality TerminalGeometry.Presentation
namespace TerminalGeometry.Parameters

variable {H : HF}
variable {d : ℕ} (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)

include hd in
theorem count_plus_fiber (k : Subfield ℂ) (a : Classes H) :
    count k a + fiberDimension a ≤ d := by
  rw [← natDim_le_natDim,← hd,← classOrbit_presentation]
  exact idealDim_mono (Set.image_mono (Set.preimage_mono (Set.subset_univ _)))

end TerminalGeometry.Parameters

end NonmaximalCounts

section BoundarySaving

/-!
# A class bound away from the full projective orbit dimension
-/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

def Saving (H : HF) (r b : ℕ) : Prop := ∀ (k : Subfield ℂ) (x : Classes H),
  fiberDimension x < embDim H ^ 2 - 1 →
    count k x + embDim H ^ 2 ≤ r * lastSize H + b

variable {b : ℕ}
include h

theorem below_projective {x : Classes H} (hx : x ∉ topLevel H) :
    fiberDimension x < embDim H ^ 2 - 1 :=
  (lt_of_le_of_ne (le_maxFiber x) hx).trans_le
    (h.maximum_le.trans (min_le_right _ _))

theorem saving_upper (hs : Saving H r b) (hb : b ≤ 1) (k : Subfield ℂ) (x : Classes H) :
    count k x + embDim H ^ 2 ≤ r * lastSize H + 1 := by
  rcases lt_or_ge (fiberDimension x) (embDim H ^ 2 - 1) with hx|hx
  · exact (hs k x hx).trans (by omega)
  have := count_plus_fiber h.total_dimension k x
  omega

theorem saving_exact (hs : Saving H r b) (hb : b ≤ 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  letI := prime_countable
  refine ⟨h.deficit,(atMost_iff ⊥ _ _).mpr fun x ↦ (count_le_iff _ _).mp ?_⟩
  have := h.saving_upper hs hb ⊥ x
  omega

theorem saving_boundary (hs : Saving H r 0) (k : Subfield ℂ) {x : Classes H}
    (hx : x ∉ topLevel H) : count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have := hs k x (h.below_projective hx)
  omega

theorem saving_dense (hs : Saving H r 0) (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_count h.irreducible_classes h.total_dimension]
  have hn : 0 < embDim H ^ 2 := pow_pos h.letters_pos _
  have hm := h.projective_bound x
  have hl := h.saving_upper hs (by decide) k x
  rcases lt_or_ge (fiberDimension x) (embDim H ^ 2 - 1) with hx|hx
  · have := hs k x hx
    omega
  have := count_plus_fiber h.total_dimension k x
  omega

end TerminalGeometry.Terminal.Shape

end

end BoundarySaving

section TerminalArithmeticCases

/-!
# Small products of complementary dimensions

Use the smaller of the two last entries. The inequality
k(q+r) ≤ qr + k² for k ≤ q,r avoids enumeration of large ranges.
-/

open HilbertModality
namespace TerminalGeometry.Terminal

variable {n d q r : ℕ}

theorem product_bound {k : ℕ} (hl : k ≤ q) (hr : k ≤ r) :
    k * (q+r) ≤ q*r + k^2 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith only [Nat.zero_le (a*b)]

theorem two_letters (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (hs : q+r = monomialCount n d) : 2 ≤ n := by
  by_contra! h
  obtain rfl : n = 1 := by omega
  simp [monomialCount] at hs
  omega

theorem small_quadratic (hn : 2 ≤ n) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n 2) (hp : q*r ≤ n^2) :
    q = 1 ∨ (n = 3 ∧ q = 2 ∧ r = 4) ∨ (n = 3 ∧ q = 3 ∧ r = 3) ∨
    (n = 4 ∧ q = 2 ∧ r = 8) := by
  by_cases h : q = 1
  · exact Or.inl h
  have hl : 2 ≤ q := by omega
  have ht := product_bound hl (hl.trans ho)
  rw [hs,mul_comm,Rows.quad_twice,mul_add,mul_one,← sq] at ht
  have hu : 3 ≤ q → 3 * (q+r) ≤ q*r + 9 := fun he ↦ product_bound he (he.trans ho)
  rcases show n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl|rfl|rfl
  · change q+r = 3 at hs
    omega
  · change q+r = 6 at hs
    omega
  change q+r = 10 at hs
  omega

theorem small_higher (hn : 2 ≤ n) (hd : 3 ≤ d) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n d) (hp : q*r ≤ n^2) :
    (n = 2 ∧ d = 3 ∧ q = 1 ∧ r = 3) ∨ (n = 2 ∧ d = 3 ∧ q = 2 ∧ r = 2) ∨
    (n = 2 ∧ d = 4 ∧ q = 1 ∧ r = 4) ∨ (n = 3 ∧ d = 3 ∧ q = 1 ∧ r = 9) := by
  have hu := product_bound (show 1 ≤ q from hq) (hq.trans_le ho)
  have ht : 2 ≤ q → 2 * (q+r) ≤ q*r + 4 := fun he ↦ product_bound he (he.trans ho)
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl|rfl|ha
  · rw [Rows.binary_monomials] at hs
    omega
  · have hd' : d = 3 := by
      have hm := strictMono_nat_of_lt_succ (Rows.monomial_step (by decide : 2 ≤ 3))
      by_contra! he
      have hh : 15 ≤ monomialCount 3 d := hm.monotone (by omega : 4 ≤ d)
      omega
    subst d
    change q+r = 10 at hs
    omega
  have hh := LargeEmbedding.large_last ha hd
  rw [← sq] at hh
  omega

end TerminalGeometry.Terminal

end TerminalArithmeticCases

section ImageLoss

/-!
# The cost of an invariant plane compared with an arbitrary plane

Split the two complementary dimensions into x+y and a+b. If the
rank and nullity of the operator are both at least k, the missing
cross terms total at least k(x+y) - floor(k²/2).
-/
namespace TerminalGeometry.Terminal.Flow

variable {x y a b k : ℕ}

theorem ordered_loss (hs : x+y ≤ a+b) (h : x ≤ y) (hk : k ≤ x+a) :
    k * (x+y) ≤ x*b + y*a + k^2/2 := by
  have hb : x*(x+y) + (y-x)*a ≤ x*b + y*a := by
    rw [Nat.sub_mul]
    have h1 := Nat.mul_le_mul_left x hs
    have h2 := Nat.mul_le_mul_right a h
    rw [mul_add x a] at h1
    omega
  rcases le_total k x with he|he
  · exact (Nat.mul_le_mul_right _ he).trans
      ((Nat.le_add_right _ _).trans (hb.trans (Nat.le_add_right _ _)))
  have hr : k - x ≤ a := by omega
  have hc := Nat.mul_le_mul_left (y-x) hr
  have ht : 2 * (k * (x+y)) ≤ 2 * (x*(x+y) + (y-x)*(k-x)) + k^2 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    nlinarith only [sq_nonneg ((x : ℤ) - v)]
  omega

theorem split_loss (hs : x+y ≤ a+b) (hk : k ≤ x+a) (hl : k ≤ y+b) :
    k * (x+y) ≤ x*b + y*a + k^2/2 := by
  rcases le_total x y with h|h
  · exact ordered_loss hs h hk
  rw [add_comm] at hs
  rw [add_comm a b] at hs
  rw [add_comm x y,add_comm (x*b)]
  exact ordered_loss hs h hl

theorem image_loss {r q R L z : ℕ} (hs : r ≤ q)
    (hd : R + L = r + q) (hw : x+y = r) (hx : x ≤ R) (hy : y ≤ L)
    (hr : k ≤ R) (hl : k ≤ L) (hz : z ≤ x * (R-x) + y * (L-y)) :
    z + k*r ≤ r*q + k^2/2 := by
  have he : (R-x) + (L-y) = q := by omega
  have hm := split_loss (x := x) (y := y) (a := R-x) (b := L-y) (k := k)
    (by omega) (by omega) (by omega)
  have hp : r*q = x*(R-x) + y*(L-y) + (x*(L-y) + y*(R-x)) := by
    rw [← hw,← he]
    ring
  rw [hw] at hm
  omega

end TerminalGeometry.Terminal.Flow

end ImageLoss

section InvariantLoss

/-!
# Subtracting a uniform loss from the dimension of a Grassmannian
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

theorem invariant_loss [Fintype ι] (A : Module.End ℂ V) {r q k : ℕ}
    (hw : W.map A ≤ W) (hd : finrank ℂ V = r+q)
    (he : finrank ℂ W = r) (hs : r ≤ q)
    (hr : k ≤ finrank ℂ (LinearMap.range A)) (hl : k ≤ finrank ℂ (LinearMap.ker A)) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard + k*r ≤ r*q + k^2/2 ∧
      ∀ σ : ℂ ≃+* ℂ, C.commutes A σ → (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  obtain ⟨Z,hz,hc,hf⟩ := C.invariant_cost A hw
  have hi : W.map A ≤ LinearMap.range A := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  exact ⟨Z,hz,Terminal.Flow.image_loss hs (A.finrank_range_add_finrank_ker.trans hd)
    ((image_rank A W).trans he) (Submodule.finrank_mono hi)
    (Submodule.finrank_mono inf_le_right) hr hl hc,hf⟩

end TerminalGeometry.Coordinates.Transport

end

end InvariantLoss

section StablePlaneCost

/-!
# Parameter loss from a bound on all eigenspaces

Choose the operator after algebraic closure of the given coefficient
field. Its eigenvalue choices cost no transcendence degree.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {k : Subfield ℂ} {B : Set ℂ} {D : Module.End ℂ V} {R l : ℕ}

theorem choose_operator (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ) (hl : 2*l ≤ R+1) :
    ∃ A : Module.End ℂ V, W.map A ≤ W ∧
      (∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ) ∧
      l ≤ finrank ℂ (LinearMap.range A) ∧ l ≤ finrank ℂ (LinearMap.ker A) := by
  let P := fun A : Module.End ℂ V ↦
    (∀ x ∈ W, A x ∈ W) ∧ ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ
  have hone : P 1 := ⟨fun _ hx ↦ hx,fun _ _ _ ↦ rfl⟩
  have hs : ∀ A, P A → ∀ t, D.HasEigenvalue t → P ((D-t • 1).comp A) := by
    intro A hA t ht
    constructor
    · intro x hx
      exact W.sub_mem (hw _ (hA.1 _ hx)) (W.smul_mem t (hA.1 _ hx))
    intro σ hσ v
    have hσ' : Fixes k B σ :=
      ⟨fun z hz ↦ hσ.1 z (base_le k B hz),fun z hz ↦ hσ.1 z (subset_fieldOf k B hz)⟩
    have hc := C.shift_commutes (h σ hσ') (hσ.1 t (C.eigen_field h ht))
    rw [LinearMap.comp_apply,hc,hA.2 σ hσ,LinearMap.comp_apply]
  obtain ⟨A,hA,hr,hker⟩ := balanced_operator hd P hone hs hl
  refine ⟨A,?_,hA.2,hr,hker⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hA.1 v hv

theorem plane_parameters [Fintype ι] {r q : ℕ} (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ) (hl : 2*l ≤ R+1)
    (hv : finrank ℂ V = r+q) (he : finrank ℂ W = r) (hs : r ≤ q) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard + l*r ≤ r*q + l^2/2 ∧
      ∀ σ, Fixes (fieldOf k B) Z σ → C.preserves σ W := by
  obtain ⟨A,ha,hc,hr,hker⟩ := C.choose_operator hw hd h hl
  obtain ⟨Z,hz,hb,hf⟩ := C.invariant_loss A ha hv he hs hr hker
  exact ⟨Z,hz,hb,fun σ hσ ↦ hf σ (hc σ (hσ.mono (Set.empty_subset _))) hσ.2⟩

end TerminalGeometry.Coordinates.Transport

end

end StablePlaneCost
