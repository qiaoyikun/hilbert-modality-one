import HilbertModality.Terminal.Forms
import HilbertModality.Terminal.PlaneCost

section PairedFactor

/-!
# Opposite nonzero eigenvalues of the centered operator

The factors A-a and A+a are negative adjoints, so their product
is self-adjoint for every solution.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}

variable {a : ℂ}

def factor (A : Module.End ℂ V) (a : ℂ) : Module.End ℂ V := A - a • 1

def paired (A : Module.End ℂ V) (a : ℂ) : Module.End ℂ V :=
  (factor A (-a)).comp (factor A a)

theorem factor_apply (A : Module.End ℂ V) (a : ℂ) (x : V) :
    factor A a x = A x - a • x := rfl

theorem neg_apply (A : Module.End ℂ V) (a : ℂ) (x : V) :
    factor A (-a) x = A x + a • x := by
  rw [factor_apply,neg_smul,sub_neg_eq_add]

theorem paired_eq (A : Module.End ℂ V) (a : ℂ) (x : V) :
    factor A a (factor A (-a) x) = paired A a x := by
  rw [paired,LinearMap.comp_apply,neg_apply,neg_apply,factor_apply,factor_apply,
    map_add,map_sub,map_smul,smul_add,smul_sub]
  abel

theorem factor_move (C : solutions A s) (a : ℂ) (x y : V) :
    C.val (factor A a x) y = -C.val x (factor A (-a) y) := by
  rw [factor,shift_eq,factor,neg_smul,sub_neg_eq_add]

theorem factor_unmove (C : solutions A s) (a : ℂ) (x y : V) :
    C.val (factor A (-a) x) y = -C.val x (factor A a y) := by
  rw [factor_move,neg_neg]

theorem paired_move (C : solutions A s) (a : ℂ) (x y : V) :
    C.val (paired A a x) y = C.val x (paired A a y) := by
  rw [paired,LinearMap.comp_apply,LinearMap.comp_apply,factor_unmove,factor_move,neg_neg]

theorem kills (ha : a ≠ 0) (C : solutions A s)
    (h : ∀ x y, C.val (factor A (-a) x) y = 0) : C = 0 := by
  have hm (x y : V) : C.val (factor A a x) y = 0 := by
    rw [factor_move,opposite C (factor A (-a) y),h,mul_zero,neg_zero]
  apply Subtype.ext
  ext x y
  have h₁ := h x y
  have h₂ := hm x y
  rw [neg_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h₁
  rw [factor_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h₂
  change C.val x y = 0
  exact (mul_eq_zero.mp (show a * C.val x y = 0 by linear_combination (h₁-h₂)/2)).resolve_left ha

end TerminalGeometry.Terminal.Quadrics

end

end PairedFactor

section TransferForms

/-!
# Transfer along a polynomial in the centered operator

For a surjection R with kernel killed by P, the value C(Px,y)
depends only on R x and R y. This defines the next bilinear form.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}

structure Step (A : Module.End ℂ V) (D : Module.End ℂ W) (R : V →ₗ[ℂ] W)
    (P : Module.End ℂ V) (e : Bool) : Prop where
  onto : Function.Surjective R
  factors : ∀ x y, R x = R y → P x = P y
  intertwine : ∀ x, R (A x) = D (R x)
  commute : ∀ x, P (A x) = A (P x)
  adjoint : ∀ {s} (C : solutions A s) (x y : V), C.val (P x) y = sign e * C.val x (P y)

def liftForm (P : Module.End ℂ V) (L : W →ₗ[ℂ] V) (C : Bilin V) : Bilin W :=
  (C.comp (P.comp L)).compl₂ L

namespace Step

variable (h : Step A D R P e) {L : W →ₗ[ℂ] V}
include h

theorem eval (hl : ∀ w, R (L w) = w) (C : solutions A s) (x y : V) :
    liftForm P L C.val (R x) (R y) = C.val (P x) y := by
  change C.val (P (L (R x))) (L (R y)) = _
  rw [h.factors _ _ (hl _),h.adjoint,h.factors (L (R y)) y (hl _),← h.adjoint]

theorem lift_mem (hl : ∀ w, R (L w) = w) (C : solutions A s) :
    liftForm P L C.val ∈ solutions D (s ^^ e) := by
  constructor
  · intro v w
    obtain ⟨x,rfl⟩ := h.onto v
    obtain ⟨y,rfl⟩ := h.onto w
    rw [h.eval hl,h.eval hl,h.adjoint C y x,opposite C (P x) y]
    cases s <;> cases e <;> simp [sign]
  intro v w
  obtain ⟨x,rfl⟩ := h.onto v
  obtain ⟨y,rfl⟩ := h.onto w
  rw [← h.intertwine,← h.intertwine,h.eval hl,h.eval hl,h.commute,balanced]

theorem transfer (s : Bool) :
    ∃ F : solutions A s →ₗ[ℂ] solutions D (s ^^ e),
      ∀ C x y, (F C).val (R x) (R y) = C.val (P x) y := by
  obtain ⟨L,hl⟩ := LinearMap.exists_rightInverse_of_surjective R
    (LinearMap.range_eq_top.mpr h.onto)
  have he (w) : R (L w) = w := DFunLike.congr_fun hl w
  exact ⟨{ toFun := fun C ↦ ⟨liftForm P L C.val,h.lift_mem he C⟩
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl },h.eval he⟩

end Step

end TerminalGeometry.Terminal.Quadrics

end

end TransferForms

section QuadraticImages

/-!
# Restricting to an invariant subspace and taking shifted images
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}

def Stable (A : Module.End ℂ V) (U : Submodule ℂ V) : Prop := ∀ x ∈ U, A x ∈ U

def part (h : Stable A U) : Module.End ℂ U := A.restrict h

def send (U : Submodule ℂ V) (P : Module.End ℂ V) : U →ₗ[ℂ] ↥(U.map P) :=
  (P.comp U.subtype).codRestrict _ (fun x ↦ ⟨x.val,x.property,rfl⟩)

theorem sends (U : Submodule ℂ V) (P : Module.End ℂ V) :
    Function.Surjective (send U P) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

namespace Stable

variable (h : Stable A U)
include h

theorem shift (a : ℂ) : U.map (factor A a) ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact U.sub_mem (h _ hx) (U.smul_mem a hx)

theorem image : Stable A (U.map A) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h _ hx,rfl⟩

theorem shifted (a : ℂ) : Stable A (U.map (factor A a)) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨A x,h _ hx,by rw [factor_apply,factor_apply,map_sub,map_smul]⟩

theorem unshifted : U.map A ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem self : Step (part h) (part h.image) (send U A) (part h) true := by
  refine ⟨sends _ _,fun _ _ he ↦ by
    have he' := congrArg Subtype.val he
    exact Subtype.ext he',
    fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  intro s C x y
  rw [balanced,sign,if_pos rfl,neg_one_mul]

theorem double (a : ℂ) :
    Step (part h) (part ((h.shifted a).shifted (-a)))
      ((send (U.map (factor A a)) (factor A (-a))).comp (send U (factor A a)))
      (paired (part h) a) false := by
  refine ⟨(sends _ _).comp (sends _ _),fun _ _ he ↦ by
    have he' := congrArg Subtype.val he
    exact Subtype.ext he',
    ?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change factor A (-a) (factor A a (A x.val)) =
      A (factor A (-a) (factor A a x.val))
    simp only [factor_apply,map_sub,map_smul]
  · intro x
    simp only [paired,LinearMap.comp_apply,factor_apply,map_sub,map_smul]
  intro s C x y
  rw [paired_move,sign,if_neg (by decide),one_mul]

end Stable

end TerminalGeometry.Terminal.Quadrics

end

end QuadraticImages

section QuotientProbes

/-!
# Coefficients on a quotient

Use a basis of V / im B for linear functions annihilating im B.
Each kernel dimension estimate below is an injection into a tuple
of evaluations indexed by such bases.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}

variable [FiniteDimensional ℂ V]

def nullity (B : Module.End ℂ V) := finrank ℂ (LinearMap.ker B)

theorem probes (B : Module.End ℂ V) :
    ∃ v : Fin (nullity B) → V, ∀ f : Dual ℂ V, (∀ x, f (B x) = 0) →
      (∀ i, f (v i) = 0) → ∀ x, f x = 0 := by
  let U := LinearMap.range B
  have hd : finrank ℂ (V ⧸ U) = nullity B := by
    have h₁ := U.finrank_quotient_add_finrank
    have h₂ : finrank ℂ U + nullity B = finrank ℂ V := B.finrank_range_add_finrank_ker
    omega
  let b := finBasisOfFinrankEq ℂ (V ⧸ U) hd
  choose v hv using fun i ↦ U.mkQ_surjective (b i)
  refine ⟨v,fun f hf hg x ↦ ?_⟩
  have h : U ≤ LinearMap.ker f := by
    rintro _ ⟨y,rfl⟩
    exact hf y
  have he : U.liftQ f h = 0 := by
    apply b.ext
    intro i
    rw [← hv]
    exact hg i
  exact DFunLike.congr_fun he (U.mkQ x)

omit [FiniteDimensional ℂ V] in
theorem measure_le {ι : Type} [Fintype ι] {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (F : X →ₗ[ℂ] Y) (r : X →ₗ[ℂ] (ι → ℂ))
    (h : ∀ x, F x = 0 → (∀ i, r x i = 0) → x = 0) :
    finrank ℂ X ≤ finrank ℂ Y + Fintype.card ι := by
  have hi : Function.Injective (F.prod r) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x he
    exact h x (congrArg Prod.fst he) (congrFun (congrArg Prod.snd he) ·)
  simpa only [Module.finrank_prod,Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective hi

omit [FiniteDimensional ℂ V] in
theorem evaluations {ι : Type} [Fintype ι] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] (F : solutions A s →ₗ[ℂ] Y) (v w : ι → V)
    (h : ∀ C, F C = 0 → (∀ i, C.val (v i) (w i) = 0) → C = 0) :
    size A s ≤ finrank ℂ Y + Fintype.card ι := by
  let r : solutions A s →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun C i ↦ C.val (v i) (w i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact measure_le (X := ↥(solutions A s)) (Y := Y) (ι := ι) F r h

omit [FiniteDimensional ℂ V] in
theorem solution_zero (C : solutions A s) (h : ∀ x y, C.val x y = 0) : C = 0 :=
  Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y)

end TerminalGeometry.Terminal.Quadrics

end

end QuotientProbes

section RankDrops

/-!
# Ranks after removing one or two eigenvalues

A shift by a nonzero eigenvalue leaves the opposite eigenspace
intact. Under the zero shift the next kernel can only decrease.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}

open TerminalGeometry.Coordinates.Transport

variable [FiniteDimensional ℂ V]

theorem restricted_rank (h : Stable A U) :
    finrank ℂ (U.map A) + nullity (part h) = finrank ℂ U := by
  have he := (send U A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (sends U A),finrank_top] at he
  have hk : LinearMap.ker (send U A) = LinearMap.ker (part h) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff,Subtype.ext_iff]
    rfl
  rwa [hk] at he

theorem restricted_nullity (h : Stable A U) :
    nullity (part h) = finrank ℂ (U ⊓ LinearMap.ker A : Submodule ℂ V) :=
  Nat.add_left_cancel ((restricted_rank h).trans (image_rank A U).symm)

theorem shifted_rank (h : Stable A U) (a : ℂ) :
    finrank ℂ (U.map (factor A a)) + nullity (factor (part h) a) = finrank ℂ U := by
  have hf : Stable (factor A a) U := fun x hx ↦ h.shift a ⟨x,hx,rfl⟩
  have he : part hf = factor (part h) a := LinearMap.ext fun _ ↦ rfl
  rw [← he]
  exact restricted_rank hf

theorem shifted_nullity (h : Stable A U) (a : ℂ) :
    nullity (factor (part h) a) =
      finrank ℂ (U ⊓ LinearMap.ker (factor A a) : Submodule ℂ V) :=
  Nat.add_left_cancel ((shifted_rank h a).trans (image_rank (factor A a) U).symm)

theorem nullity_decreases (h : Stable A U) :
    nullity (part h.image) ≤ nullity (part h) := by
  rw [restricted_nullity,restricted_nullity]
  exact Submodule.finrank_mono (inf_le_inf_right _ h.unshifted)

omit [FiniteDimensional ℂ V] in
theorem preserved_kernel (h : Stable A U) (ha : a ≠ 0) :
    U.map (factor A a) ⊓ LinearMap.ker (factor A (-a)) =
      U ⊓ LinearMap.ker (factor A (-a)) := by
  refine le_antisymm (inf_le_inf_right _ (h.shift a)) (le_inf ?_ inf_le_right)
  intro x hx
  have he : A x + a • x = 0 := (neg_apply A a x).symm.trans hx.2
  have hn : -(a+a) ≠ 0 := neg_ne_zero.mpr (by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha)
  apply ((U.map (factor A a)).smul_mem_iff hn).mp
  refine ⟨x,hx.1,?_⟩
  rw [factor_apply,eq_neg_of_add_eq_zero_left he,neg_smul,add_smul]
  abel

theorem paired_rank (h : Stable A U) (ha : a ≠ 0) :
    finrank ℂ ((U.map (factor A a)).map (factor A (-a))) + nullity (factor (part h) (-a)) =
      finrank ℂ (U.map (factor A a)) := by
  have he := shifted_rank (h.shifted a) (-a)
  rw [shifted_nullity,preserved_kernel h ha,← shifted_nullity] at he
  exact he

end TerminalGeometry.Terminal.Quadrics

end

end RankDrops

section ImageRecord

/-!
# Matrix parameters on one or two shifted images
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℂ V] (C : Transport V ι)

theorem lift_zero (h : Stable A U) {Z : Set ℂ} (hf : Z.Finite)
    (hz : C.records A (U.map A) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A U Y ∧
      Y.ncard ≤ Z.ncard + 2 * finrank ℂ (U.map A) * nullity (part h) := by
  obtain ⟨Y,hy,hs,he⟩ := C.extra h.unshifted
  refine ⟨Z ∪ Y,hf.union hy,?_,(Set.ncard_union_le _ _).trans (Nat.add_le_add le_rfl ?_)⟩
  · intro σ hσ hY
    obtain ⟨hr,hu⟩ := he σ hσ (fun z hy ↦ hY z (.inr hy))
    exact hu (hz σ hr (fun z hz ↦ hY z (.inl hz)))
  rwa [Nat.sub_eq_of_eq_add' (restricted_rank h).symm] at hs

theorem lift_two (h : Stable A U) (ha : a ≠ 0) {Z : Set ℂ} (hf : Z.Finite)
    (hz : C.records A ((U.map (factor A a)).map (factor A (-a))) Z) :
    let R := U.map (factor A a)
    let S := R.map (factor A (-a))
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A U Y ∧
      Y.ncard ≤ Z.ncard + 2 * finrank ℂ S * nullity (factor (part h) (-a)) +
        2 * finrank ℂ R * nullity (factor (part h) a) + 1 := by
  let R := U.map (factor A a)
  let S := R.map (factor A (-a))
  obtain ⟨Y,hy,_,hs,he⟩ := Transport.records.lift C ((h.shifted a).shift (-a)) hz hf
  have he' : C.records A R (insert a Y) := by
    intro σ hr hσ
    exact he σ hr (fun z hz ↦ hσ z (Set.mem_insert_of_mem _ hz))
      (by rw [map_neg,hσ a (Set.mem_insert _ _)])
  obtain ⟨X,hx,hm,hc,hg⟩ := Transport.records.lift C (h.shift a) he' (hy.insert a)
  refine ⟨X,hx,fun σ hu hσ ↦ hg σ hu hσ (hσ _ (hm (Set.mem_insert _ _))),?_⟩
  have hi := Set.ncard_insert_le a Y
  change Y.ncard ≤ Z.ncard + 2 * finrank ℂ S * (finrank ℂ R - finrank ℂ S) at hs
  change X.ncard ≤ _ + 2 * finrank ℂ R * (finrank ℂ U - finrank ℂ R) at hc
  rw [Nat.sub_eq_of_eq_add' (paired_rank h ha).symm] at hs
  rw [Nat.sub_eq_of_eq_add' (shifted_rank h a).symm] at hc
  unfold S at hs
  unfold R at hs hc
  omega

end TerminalGeometry.Terminal.Quadrics

end

end ImageRecord

section SymmetricStep

/-!
# The cost of the zero eigenvalue

The kernel of transfer through A consists of solutions descending
to V / im A. Record the upper triangle there, omitting the diagonal
for alternating solutions.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem all_pairs {n : ℕ} (v : Fin n → V) (C : solutions A s)
    (h : ∀ p ∈ triangle n s, C.val (v p.1) (v p.2) = 0) (i j : Fin n) :
    C.val (v i) (v j) = 0 := by
  rcases lt_trichotomy i j with hij|hij|hij
  · exact h (i,j) (by cases s <;> simp [triangle,hij,hij.le])
  · subst j
    cases s
    · exact h (i,i) (by simp [triangle])
    exact vanishes C _
  rw [opposite C (v j) (v i),h (j,i) (by cases s <;> simp [triangle,hij,hij.le])]
  exact mul_zero _

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem on_cokernel (C : solutions A s) (hc : ∀ x y, C.val (A x) y = 0)
    {n : ℕ} (v : Fin n → V)
    (hv : ∀ f : Dual ℂ V, (∀ x, f (A x) = 0) → (∀ i, f (v i) = 0) → ∀ x, f x = 0)
    (h : ∀ p ∈ triangle n s, C.val (v p.1) (v p.2) = 0) : C = 0 := by
  have hz (x y) : C.val x (A y) = 0 := by rw [opposite C (A y),hc,mul_zero]
  apply solution_zero
  intro x y
  apply hv (C.val x) (hz x) _ y
  intro i
  rw [opposite C (v i)]
  rw [hv (C.val (v i)) (hz _) (all_pairs v C h i) x,mul_zero]

theorem Step.self_bound (h : Step A D R A true) (s : Bool) :
    size A s ≤ size D (!s) + (triangle (nullity A) s).card := by
  obtain ⟨F,hF⟩ := h.transfer s
  obtain ⟨v,hv⟩ := probes A
  have he : size A s ≤ size D (s ^^ true) + Fintype.card ↥(triangle (nullity A) s) := by
    apply evaluations (Y := ↥(solutions D (s ^^ true))) F
      (fun p : ↥(triangle (nullity A) s) ↦ v p.val.1) (fun p ↦ v p.val.2)
    intro C hc he
    apply on_cokernel C _ v hv (fun p hp ↦ he ⟨p,hp⟩)
    intro x y
    rw [← hF,hc]
    rfl
  simpa only [Fintype.card_coe,Bool.xor_true] using he

end TerminalGeometry.Terminal.Quadrics

end

end SymmetricStep

section OppositeStep

/-!
# A rectangular array for two opposite factors

If C is killed by (A+a)(A-a), the values C((A+a)x,y) factor
through V / im(A-a) and V / im(A+a). They determine C when a ≠ 0.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}
variable {a : ℂ}

theorem opposite_zero (ha : a ≠ 0) (C : solutions A s)
    (hc : ∀ x y, C.val (paired A a x) y = 0)
    {m n : ℕ} (v : Fin m → V) (w : Fin n → V)
    (hv : ∀ f : Dual ℂ V, (∀ x, f (factor A a x) = 0) → (∀ i, f (v i) = 0) → ∀ x, f x = 0)
    (hw : ∀ f : Dual ℂ V, (∀ x, f (factor A (-a) x) = 0) → (∀ i, f (w i) = 0) → ∀ x, f x = 0)
    (h : ∀ i j, C.val (factor A (-a) (v i)) (w j) = 0) : C = 0 := by
  apply kills ha
  intro x y
  apply hv ((C.val.flip y).comp (factor A (-a))) (fun x ↦ hc x y) _ x
  intro i
  apply hw (C.val (factor A (-a) (v i))) _ (h i) y
  intro z
  rw [factor_unmove,paired_eq,← paired_move,hc,neg_zero]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Step.pair_bound (h : Step A D R (paired A a) false) (ha : a ≠ 0) (s : Bool) :
    size A s ≤ size D s + nullity (factor A a) * nullity (factor A (-a)) := by
  obtain ⟨F,hF⟩ := h.transfer s
  obtain ⟨v,hv⟩ := probes (factor A a)
  obtain ⟨w,hw⟩ := probes (factor A (-a))
  let ι := Fin (nullity (factor A a)) × Fin (nullity (factor A (-a)))
  have he : size A s ≤ size D (s ^^ false) + Fintype.card ι := by
    apply evaluations (Y := ↥(solutions D (s ^^ false))) F
      (fun p : ι ↦ factor A (-a) (v p.1)) (fun p ↦ w p.2)
    intro C hc he
    apply opposite_zero ha C _ v w hv hw (fun i j ↦ he (i,j))
    intro x y
    rw [← hF,hc]
    rfl
  simpa only [ι,Fintype.card_prod,Fintype.card_fin,Bool.xor_false] using he

end TerminalGeometry.Terminal.Quadrics

end

end OppositeStep

section MatrixBudget

/-!
# Simultaneous estimate for the linear operator and balanced forms

On a stable subspace of dimension n, record the operator using k scalars
relative to the subspace. If u is the dimension of its balanced forms,
then 2(k + 2u) plus the sign-dependent correction is at most 2(n²+n).
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [FiniteDimensional ℂ V] (C : Transport V ι)

def Charged (h : Stable A U) (s : Bool) : Prop :=
  ∃ Z : Set ℂ, Z.Finite ∧ C.records A U Z ∧
    Budget s (finrank ℂ U) (nullity (part h)) Z.ncard (size (part h) s)

theorem charged_zero (h : Stable A U) (hn : finrank ℂ U = 0) (s : Bool) :
    Charged C h s := by
  letI : Subsingleton U := finrank_zero_iff.mp hn
  have hs : size (part h) s = 0 := by
    letI : Subsingleton (solutions (part h) s) := by
      refine ⟨fun f g ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
      rw [Subsingleton.elim x 0,map_zero,map_zero]
    exact finrank_zero_of_subsingleton (R := ℂ) (M := ↥(solutions (part h) s))
  have hz : nullity (part h) = 0 := finrank_zero_of_subsingleton
  refine ⟨∅,Set.finite_empty,?_,?_⟩
  · intro σ hσ _ x hx
    have hx' : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : U) 0)
    have he : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
    rw [hx',map_zero,he,map_zero]
  simp [Budget,weight,hs,hz,hn]

variable [Fintype ι]

theorem charged_self (h : Stable A U) (hi : Charged C h.image (!s)) :
    Charged C h s := by
  obtain ⟨Z,hf,hz,hb⟩ := hi
  obtain ⟨Y,hy,hr,hc⟩ := lift_zero C h hf hz
  exact ⟨Y,hy,hr,self_add s (restricted_rank h) (nullity_decreases h) hc
    (h.self.self_bound s) hb⟩

theorem charged_pair (h : Stable A U) (hz : nullity (part h) = 0)
    (ha : a ≠ 0) (hh : 0 < nullity (factor (part h) a))
    (hi : Charged C ((h.shifted a).shifted (-a)) s) :
    Charged C h s := by
  obtain ⟨Z,hf,hr,hb⟩ := hi
  obtain ⟨Y,hy,hr',hc⟩ := lift_two C h ha hf hr
  have hz' : nullity (part ((h.shifted a).shifted (-a))) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← hz,restricted_nullity,restricted_nullity]
    exact Submodule.finrank_mono
      (inf_le_inf_right _ (((h.shifted a).shift (-a)).trans (h.shift a)))
  rw [hz'] at hb
  refine ⟨Y,hy,hr',?_⟩
  rw [hz]
  exact paired_add s (shifted_rank h a) (paired_rank h ha) hh hc
    ((h.double a).pair_bound ha s) hb

omit [Fintype ι] in
theorem nonzero_shift (h : Stable A U) (hn : 0 < finrank ℂ U)
    (hz : nullity (part h) = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ 0 < nullity (factor (part h) a) := by
  letI : Nontrivial U := finrank_pos_iff.mp hn
  obtain ⟨a,ha⟩ := (part h).exists_eigenvalue
  have hp : 0 < nullity (factor (part h) a) := by
    apply Nat.pos_of_ne_zero
    intro he
    apply Module.End.hasEigenvalue_iff.mp ha
    rw [Module.End.eigenspace_def]
    exact Submodule.finrank_eq_zero.mp he
  refine ⟨a,?_,hp⟩
  rintro rfl
  simp only [factor,zero_smul,sub_zero,hz,lt_self_iff_false] at hp

theorem charge (h : Stable A U) (s : Bool) : Charged C h s := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U s with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · exact charged_zero C h hn s
    rcases Nat.eq_zero_or_pos (nullity (part h)) with hz|hz
    · obtain ⟨a,ha,hh⟩ := nonzero_shift h (by omega) hz
      apply charged_pair C h hz ha hh
      have h₁ := shifted_rank h a
      have h₂ := paired_rank h ha
      exact ih _ (by exact lt_of_le_of_lt (Nat.le.intro h₂) (show
        finrank ℂ (U.map (factor A a)) < n by omega)) _ _ rfl
    apply charged_self C h
    have he := restricted_rank h
    exact ih _ (show finrank ℂ (U.map A) < n by omega) _ _ rfl

end TerminalGeometry.Terminal.Quadrics

end

end MatrixBudget

section SharpBudget

/-!
# Keeping the overlap of kernel and image in the symmetric bound

Apply the sign-changing step once at the start. The alternating
estimate on the image retains its nullity as an extra term.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [FiniteDimensional ℂ V] (C : Transport V ι)

def overlap (A : Module.End ℂ V) : ℕ :=
  finrank ℂ (LinearMap.range A ⊓ LinearMap.ker A : Submodule ℂ V)

theorem overlap_rank (A : Module.End ℂ V) :
    overlap A ≤ finrank ℂ (LinearMap.range A) :=
  Submodule.finrank_mono inf_le_left

theorem overlap_nullity (A : Module.End ℂ V) :
    overlap A ≤ nullity A :=
  Submodule.finrank_mono inf_le_right


theorem charge_symm [Fintype ι] (h : Stable A U) :
    ∃ Z : Set ℂ, Z.Finite ∧ C.records A U Z ∧
      2*(Z.ncard+2*size (part h) false) + finrank ℂ (U.map A) +
        nullity (part h.image) ≤ 2*((finrank ℂ U)^2+finrank ℂ U) := by
  obtain ⟨Z,hf,hr,hb⟩ := charge C h.image true
  obtain ⟨Y,hy,hg,hc⟩ := lift_zero C h hf hr
  refine ⟨Y,hy,hg,?_⟩
  have hu := h.self.self_bound false
  simp only [Bool.not_false] at hu
  have hs := triangle_count (nullity (part h))
  simp only [Budget,weight,if_true] at hb
  rw [← restricted_rank h,add_sq]
  omega

end TerminalGeometry.Terminal.Quadrics

end

end SharpBudget

section AmbientMatrix

/-!
# The simultaneous estimate in ambient coordinates
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [FiniteDimensional ℂ V] (C : Transport V ι)

omit [FiniteDimensional ℂ V] in
theorem stable_top (A : Module.End ℂ V) : Stable A ⊤ := fun _ _ ↦ Submodule.mem_top

def topMap (A : Module.End ℂ V) (s : Bool) :
    solutions A s →ₗ[ℂ] solutions (part (stable_top A)) s where
  toFun f :=
    ⟨(f.val.comp (⊤ : Submodule ℂ V).subtype).compl₂ (⊤ : Submodule ℂ V).subtype,
      fun x y ↦ f.property.1 x y,fun x y ↦ f.property.2 x y⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

omit [FiniteDimensional ℂ V] in
theorem top_injective (A : Module.End ℂ V) (s : Bool) :
    Function.Injective (topMap A s) := by
  intro f g he
  refine Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  exact congrArg (fun a : solutions (part (stable_top A)) s ↦
    a.val ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩) he

variable [Fintype ι]

theorem ambient (A : Module.End ℂ V) :
    ∃ Z : Set ℂ, Z.Finite ∧ C.records A ⊤ Z ∧
      2*(Z.ncard+2*size A false) + finrank ℂ (LinearMap.range A) + overlap A ≤
        2*((finrank ℂ V)^2 + finrank ℂ V) := by
  obtain ⟨Z,hf,hr,hb⟩ := charge_symm C (stable_top A)
  refine ⟨Z,hf,hr,?_⟩
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  rw [restricted_nullity,Submodule.map_top,finrank_top] at hb
  unfold overlap
  omega

end TerminalGeometry.Terminal.Quadrics

end

end AmbientMatrix

section MirrorRecord

/-!
# Recording a prescribed pair even in the presence of a zero eigenvalue
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℂ V] (C : Transport V ι)

theorem charge_pair (h : Stable A U) (ha : a ≠ 0) :
    let m := finrank ℂ U
    let b := nullity (factor (part h) a)
    let l := nullity (factor (part h) (-a))
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A U Y ∧
      2*(Y.ncard+2*size (part h) false) + (m-nullity (part h)) +
        2*(b^2+l^2) + b+l ≤ 2*(m^2+m) + 4*(b*l)+2 := by
  obtain ⟨Z,hz,hr,hb⟩ := charge C ((h.shifted a).shifted (-a)) false
  obtain ⟨Y,hy,he,hc⟩ := lift_two C h ha hz hr
  refine ⟨Y,hy,he,mirror_add (shifted_rank h a) (paired_rank h ha) ?_ ?_ hc
    ((h.double a).pair_bound ha false) hb⟩
  · rw [restricted_nullity,restricted_nullity]
    exact Submodule.finrank_mono
      (inf_le_inf_right _ (((h.shifted a).shift (-a)).trans (h.shift a)))
  have := restricted_rank h
  omega

theorem ambient_pair (A : Module.End ℂ V) (ha : a ≠ 0) :
    let m := finrank ℂ V
    let b := nullity (factor A a)
    let l := nullity (factor A (-a))
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A ⊤ Y ∧
      2*(Y.ncard+2*size A false) + finrank ℂ (LinearMap.range A) +
        2*(b^2+l^2) + b+l ≤ 2*(m^2+m) + 4*(b*l)+2 := by
  obtain ⟨Y,hy,he,hc⟩ := charge_pair C (stable_top A) ha
  refine ⟨Y,hy,he,?_⟩
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  rw [shifted_nullity,shifted_nullity,restricted_nullity,
    top_inf_eq,top_inf_eq,top_inf_eq,finrank_top] at hc
  have he := A.finrank_range_add_finrank_ker
  unfold nullity
  omega

end TerminalGeometry.Terminal.Quadrics

end

end MirrorRecord
