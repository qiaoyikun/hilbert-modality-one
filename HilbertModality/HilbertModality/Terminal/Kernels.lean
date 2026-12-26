import HilbertModality.Terminal.Strings
import HilbertModality.Terminal.Weights

section AllImages

/-!
# Successive images of an invariant plane

On the current ambient image choose an eigenvalue of the restricted
operator. Applying the corresponding linear factor strictly decreases
the ambient dimension and retains the invariant plane condition.
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {u : ℕ} {k : Subfield ℂ} {B : Set ℂ} {A D : Module.End ℂ V}
variable [Fintype ι]

omit [Fintype ι] [FiniteDimensional ℂ V] in
theorem range_step (ha : ∀ v, A (D v) = D (A v)) (t : ℂ) :
    LinearMap.range ((D-t • 1).comp A) ≤ LinearMap.range A := by
  rintro _ ⟨v,rfl⟩
  exact ⟨D v - t • v,by simp [ha]⟩

theorem layers_on_image (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (LinearMap.range A ⊓ D.eigenspace t : Submodule ℂ V) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hx : W ≤ LinearMap.range A)
    (ha : ∀ v, A (D v) = D (A v))
    (hc : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ) :
    C.Layered u (fieldOf k B) (LinearMap.range A) W := by
  induction en : finrank ℂ (LinearMap.range A) using Nat.strong_induction_on generalizing A W with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n
      have hr : LinearMap.range A = ⊥ := Submodule.finrank_eq_zero.mp hn
      have he := le_bot_iff.mp (hx.trans hr.le)
      rw [hr,he]
      refine ⟨0,∅,Set.finite_empty,by simp,by simpa using (Layers.nil (u := u)),?_⟩
      intro σ _
      intro x hx
      rw [Submodule.mem_bot] at hx
      rw [Submodule.mem_bot,hx]
      apply C.injective
      funext l
      rw [C.coord,map_zero,Pi.zero_apply,map_zero]
    obtain ⟨t,ht,hl,_⟩ := drop_rank ha (by omega)
    let F := D-t • 1
    have hf : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes F σ := by
      intro σ hσ
      have hσ' : Fixes k B σ :=
        ⟨fun z hz ↦ hσ.1 z (base_le k B hz),fun z hz ↦ hσ.1 z (subset_fieldOf k B hz)⟩
      exact C.shift_commutes (h σ hσ') (hσ.1 t (C.eigen_field h ht))
    have hfW : W.map F ≤ W := by
      rintro _ ⟨x,hx,rfl⟩
      exact W.sub_mem (hw _ hx) (W.smul_mem t hx)
    have ht' := hd t
    rw [Module.End.eigenspace_def] at ht'
    apply C.layer_lift (A := F) hx hfW ht' hf (fun σ hs ↦ (hc σ hs).range C A)
    rw [← LinearMap.range_comp]
    apply ih _ (hl.trans_eq en) _ _ _ _ _ rfl
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨D v,hw v hv,by
        simp [F,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]⟩
    · exact fun s ↦ (Submodule.finrank_mono (inf_le_inf_right _ (range_step ha t))).trans (hd s)
    · rw [LinearMap.range_comp]
      exact Submodule.map_mono hx
    · exact commute_step ha t
    intro σ hs v
    rw [LinearMap.comp_apply,hf σ hs,hc σ hs,LinearMap.comp_apply]

theorem layers (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hx : W ≤ LinearMap.range A)
    (ha : ∀ v, A (D v) = D (A v))
    (hc : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ) :
    C.Layered u (fieldOf k B) (LinearMap.range A) W := by
  exact C.layers_on_image hw (fun t ↦ (Submodule.finrank_mono inf_le_right).trans (hd t))
    h hx ha hc

theorem full_layers {r q : ℕ} (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hv : finrank ℂ V = r+q) (he : finrank ℂ W = r) :
    ∃ (c : ℕ) (Z : Set ℂ), Z.Finite ∧ Z.ncard ≤ c ∧ Layers u r q c ∧
      ∀ σ, Fixes (fieldOf k B) Z σ → C.preserves σ W := by
  have hr : LinearMap.range (1 : Module.End ℂ V) = ⊤ :=
    LinearMap.range_eq_top.mpr fun v ↦ ⟨v,rfl⟩
  have hl := C.layers hw hd h (A := 1) (by rw [hr]; exact le_top)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  unfold Layered Profiled at hl
  rwa [hr,finrank_top,hv,he,Nat.add_sub_cancel_left] at hl

end TerminalGeometry.Coordinates.Transport

end

end AllImages

section FirstImage

/-!
# Start with a specified eigenvalue, then work on its shifted image
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Parameters
namespace TerminalGeometry.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {u : ℕ} {k : Subfield ℂ} {B : Set ℂ} {A D : Module.End ℂ V}
variable [Fintype ι]

variable {t : ℂ}

theorem first_profile (hw : ∀ x ∈ W, D x ∈ W) (ht : D.HasEigenvalue t)
    (hd : ∀ s : ℂ, finrank ℂ (LinearMap.range (D-t • 1) ⊓
      D.eigenspace s : Submodule ℂ V) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ) :
    C.Profiled (Leading (finrank ℂ (D.eigenspace t)) u) (fieldOf k B) ⊤ W := by
  let F := D-t • 1
  have hf : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes F σ := by
    intro σ hσ
    have hσ' : Fixes k B σ :=
      ⟨fun z hz ↦ hσ.1 z (base_le k B hz),fun z hz ↦ hσ.1 z (subset_fieldOf k B hz)⟩
    exact C.shift_commutes (h σ hσ') (hσ.1 t (C.eigen_field h ht))
  have hfW : W.map F ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact W.sub_mem (hw _ hx) (W.smul_mem t hx)
  refine C.profile_lift (P := Layers u) le_top hfW ?_ hf (fun _ _ _ _ ↦ trivial) ?_
  · intro _ _ _ _ _ hl he
    rw [top_inf_eq] at he
    rw [Module.End.eigenspace_def]
    exact .step hl he
  rw [Submodule.map_top]
  refine C.layers_on_image ?_ hd h ?_ ?_ hf
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨D v,hw v hv,by
      simp [F,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]⟩
  · rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  intro v
  simp [F,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]

theorem first_layers {r q : ℕ} (hw : ∀ x ∈ W, D x ∈ W) (ht : D.HasEigenvalue t)
    (hd : ∀ s : ℂ, finrank ℂ (LinearMap.range (D-t • 1) ⊓
      D.eigenspace s : Submodule ℂ V) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hv : finrank ℂ V = r+q) (he : finrank ℂ W = r) :
    ∃ (c : ℕ) (Z : Set ℂ), Z.Finite ∧ Z.ncard ≤ c ∧
      Leading (finrank ℂ (D.eigenspace t)) u r q c ∧
      ∀ σ, Fixes (fieldOf k B) Z σ → C.preserves σ W := by
  have hl := C.first_profile hw ht hd h
  unfold Profiled at hl
  rwa [finrank_top,hv,he,Nat.add_sub_cancel_left] at hl

end TerminalGeometry.Coordinates.Transport

end

end FirstImage

section ImageHeights

/-!
# The two largest successive drops for an endomorphism
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Flow

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def remainder (D : Module.End ℂ V) (t s : ℂ) : ℕ :=
  finrank ℂ (LinearMap.range (D-t • 1) ⊓ D.eigenspace s : Submodule ℂ V)

variable [FiniteDimensional ℂ V]

theorem widest_plane (S : ℂ → Submodule ℂ V) :
    ∃ t, ∀ s, finrank ℂ (S s) ≤ finrank ℂ (S t) := by
  classical
  let P := fun r : ℕ ↦ ∃ t, finrank ℂ (S t) = r
  have h : P (finrank ℂ (S 0)) := ⟨0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.findGreatest_spec (S 0).finrank_le h
  refine ⟨t,fun s ↦ ?_⟩
  rw [ht]
  exact Nat.le_findGreatest (S s).finrank_le ⟨s,rfl⟩

theorem widest (D : Module.End ℂ V) :
    ∃ t, ∀ s, finrank ℂ (D.eigenspace s) ≤ finrank ℂ (D.eigenspace t) :=
  widest_plane D.eigenspace

theorem widest_pair (D : Module.End ℂ V) [Nontrivial V] :
    ∃ t s : ℂ, D.HasEigenvalue t ∧
      (∀ a, finrank ℂ (D.eigenspace a) ≤ finrank ℂ (D.eigenspace t)) ∧
      (∀ a, remainder D t a ≤ remainder D t s) := by
  obtain ⟨t,ht⟩ := widest D
  obtain ⟨s,hs⟩ := widest_plane (fun a ↦ LinearMap.range (D-t • 1) ⊓ D.eigenspace a)
  refine ⟨t,s,?_,ht,hs⟩
  obtain ⟨a,ha⟩ := D.exists_eigenvalue
  apply Module.End.hasEigenvalue_iff.mpr
  intro he
  have hh := ht a
  rw [he,finrank_bot] at hh
  exact Module.End.hasEigenvalue_iff.mp ha (Submodule.finrank_eq_zero.mp
    (Nat.eq_zero_of_le_zero hh))

theorem remainder_le (D : Module.End ℂ V) (t s : ℂ) :
    remainder D t s ≤ finrank ℂ (D.eigenspace s) :=
  Submodule.finrank_mono inf_le_right

theorem remainder_sum (D : Module.End ℂ V) (t s : ℂ) :
    finrank ℂ (D.eigenspace t) + remainder D t s ≤ finrank ℂ V := by
  rw [Module.End.eigenspace_def,add_comm]
  exact (Nat.add_le_add_right (Submodule.finrank_mono inf_le_left) _).trans_eq
    (D-t • 1).finrank_range_add_finrank_ker

end TerminalGeometry.Terminal.Flow

end

end ImageHeights

section TwoStepDual

/-!
# Dual functions vanishing on a twice shifted image
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Coordinates TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def twiceShift (D : Module.End ℂ V) (t s : ℂ) : Module.End ℂ V :=
  (D-s • 1).comp (D-t • 1)

def pairDual (D : Module.End ℂ V) (t s : ℂ) : Submodule ℂ (Dual ℂ V) :=
  LinearMap.ker (twiceShift D t s).dualMap

theorem probe_zero {D : Module.End ℂ V} {s t : ℂ} (f : pairDual D t s) (x : V)
    (hx : f.val x = 0) (hd : f.val (D x) = 0) : f.val (D (D x)) = 0 := by
  have he : f.val (twiceShift D t s x) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) x
  simpa only [twiceShift,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,map_smul,hx,hd,smul_zero,sub_zero] using he

theorem probe_dimension [FiniteDimensional ℂ V] (D : Module.End ℂ V) (t s : ℂ) :
    finrank ℂ (pairDual D t s) = finrank ℂ (D.eigenspace t) + remainder D t s := by
  unfold pairDual remainder
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,Module.End.eigenspace_def,
    Module.End.eigenspace_def]
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (twiceShift D t s))
  have ha := Transport.image_rank (D-s • 1) (LinearMap.range (D-t • 1))
  rw [← LinearMap.range_comp] at ha
  have ht := (D-t • 1).finrank_range_add_finrank_ker
  unfold twiceShift at he ⊢
  omega

end TerminalGeometry.Terminal.Quadrics

end

end TwoStepDual

section QuadraticSystem

/-!
# The second dual kernel on quadrics supplies a symmetric system
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic TerminalGeometry.Terminal.Flow
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
variable (T : Square (embDim H)) (t : ℂ)

abbrev Space := pairDual (induced h T) t t

def initial : Space h T t →ₗ[ℂ] Bilin (Vec (embDim H)) where
  toFun f := evaluate hd f.val
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

def derivative : Space h T t →ₗ[ℂ] Bilin (Vec (embDim H)) where
  toFun f := evaluate hd (f.val.comp (induced h T - t • 1))
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem eval_rule (f : Dual ℂ (Flow.Forms (embDim H) (lastDegree H)))
    (x y : Vec (embDim H)) :
    evaluate hd f ((letters T - (t/2) • 1) x) y +
    evaluate hd f x ((letters T - (t/2) • 1) y) =
      evaluate hd (f.comp (induced h T - t • 1)) x y := by
  have he : evaluate hd (f.comp (induced h T - t • 1)) x y =
      evaluate hd f (letters T x) y + evaluate hd f x (letters T y) -
        t * evaluate hd f x y := by
    change f ((induced h T - t • 1) (product hd x y)) =
      f (product hd (letters T x) y) + f (product hd x (letters T y)) - t * f (product hd x y)
    rw [LinearMap.sub_apply,product_action,LinearMap.smul_apply,Module.End.one_apply,map_sub,
      map_add,map_smul,smul_eq_mul]
  rw [he]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    smul_eq_mul]
  ring

theorem system (f : Space h T t) :
    System (letters T - (t/2) • 1) (initial hd h T t f) (derivative hd h T t f) := by
  constructor
  · intro x y
    exact congrArg f.val (show product hd x y = product hd y x from Subtype.ext (mul_comm _ _))
  · intro x y
    exact congrArg (f.val.comp (induced h T - t • 1))
      (show product hd x y = product hd y x from Subtype.ext (mul_comm _ _))
  · exact eval_rule hd h T t f.val
  intro x y
  exact (eval_rule hd h T t (f.val.comp (induced h T - t • 1)) x y).trans
    (DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) (product hd x y))

theorem initial_zero (f : Space h T t) (hf : ∀ x y, initial hd h T t f x y = 0) :
    f = 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    exact (DFunLike.congr_fun hg (product hd x x)).trans (hf x x)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun hg v).symm.trans
    (show g v.val = 0 from hspan (forms_span (H := H) v.property))

include hd in
theorem quadratic_bound {hs : Stable (letters T - (t/2) • 1) ⊤} (F : Family hs) :
    2*(finrank ℂ ((induced h T).eigenspace t) + remainder (induced h T) t t) ≤ cost F := by
  rw [← probe_dimension]
  exact dimension (system hd h T t) F (initial_zero hd h T t)

end TerminalGeometry.Terminal.Quadrics.Strings

end

end QuadraticSystem

section JordanComplement

/-!
# The additional length-one generators of a shifted image
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

theorem relative_generators {P Q : Submodule ℂ V} (h : Q ≤ P) :
    ∃ v : Fin (finrank ℂ P - finrank ℂ Q) → V, (∀ i, v i ∈ P) ∧
      ∀ R : Submodule ℂ V, Q ≤ R → (∀ i, v i ∈ R) → P ≤ R := by
  obtain ⟨D,hd⟩ := Q.exists_isCompl
  let L := D ⊓ P
  have hu : Q ⊔ L = P := by
    rw [← sup_inf_assoc_of_le D h,hd.sup_eq_top,top_inf_eq]
  have hl : finrank ℂ L = finrank ℂ P - finrank ℂ Q := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq Q L
    rw [hu,(hd.disjoint.inf_right P).eq_bot,finrank_bot,add_zero] at he
    omega
  let b := finBasisOfFinrankEq ℂ L hl
  refine ⟨fun i ↦ (b i).val,fun i ↦ (b i).property.2,?_⟩
  intro R hR hv
  have hz : R.mkQ.comp L.subtype = 0 := by
    apply b.ext
    intro i
    exact (Submodule.Quotient.mk_eq_zero R).mpr (hv i)
  rw [← hu]
  refine sup_le hR ?_
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero R).mp
    (DFunLike.congr_fun hz (⟨x,hx⟩ : L))

def newCount (h : Stable A U) (a : ℂ) :=
  nullity (factor (part h) a) - nullity (factor (part (h.shifted a)) a)

theorem new_generators (h : Stable A U) (a : ℂ) :
    ∃ v : Fin (newCount h a) → V, (∀ i, v i ∈ U ⊓ LinearMap.ker (factor A a)) ∧
      ∀ R : Submodule ℂ V, U.map (factor A a) ≤ R → (∀ i, v i ∈ R) →
        U ⊓ LinearMap.ker (factor A a) ≤ R := by
  rw [newCount,shifted_nullity,shifted_nullity]
  obtain ⟨v,hv,he⟩ := relative_generators (inf_le_inf_right (LinearMap.ker (factor A a))
    (h.shift a))
  exact ⟨v,hv,fun R hl ↦ he R (inf_le_left.trans hl)⟩

theorem count_add (h : Stable A U) (a : ℂ) :
    nullity (factor (part (h.shifted a)) a) + newCount h a =
      nullity (factor (part h) a) := by
  unfold newCount
  apply Nat.add_sub_of_le
  rw [shifted_nullity,shifted_nullity]
  exact Submodule.finrank_mono (inf_le_inf_right _ (h.shift a))

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanComplement

section JordanLift

/-!
# Lifting generators from a shifted image
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

omit [FiniteDimensional ℂ V] in
theorem retained (h : Stable A U) (hne : b ≠ a) {x : V} (hx : x ∈ U)
    {m : ℕ} (hk : ((factor A b)^m) x = 0) : x ∈ U.map (factor A a) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    rw [hk]
    exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    have he := ih (h.shift b ⟨x,hx,rfl⟩) hk
    have hf : factor A a x ∈ U.map (factor A a) := ⟨x,hx,rfl⟩
    apply ((U.map (factor A a)).smul_mem_iff (sub_ne_zero.mpr hne)).mp
    rw [show (b-a) • x = factor A a x - factor A b x by
      rw [factor_apply,factor_apply,sub_smul]; abel]
    exact Submodule.sub_mem _ hf he

def extendBlock (a : ℂ) (x : Block) : Block :=
  ⟨x.root,if x.root = a then x.len+1 else x.len⟩

theorem trim_extend (a : ℂ) (x : Block) : trim a (extendBlock a x) = x := by
  cases x with
  | mk b l =>
    by_cases e : b = a <;> simp [trim,extendBlock,e]

variable {h : Stable A U}

omit [FiniteDimensional ℂ V] in
theorem lift_generator (G : Family (h.shifted a)) (i : G.I) :
    ∃ x ∈ U, ((factor A (extendBlock a (G.block i)).root) ^
      (extendBlock a (G.block i)).len) x = 0 ∧
      ∀ R : Submodule ℂ V, Stable A R → x ∈ R → G.gen i ∈ R ∧
        G.gen i ∈ R.map (factor A a) := by
  by_cases e : (G.block i).root = a
  · obtain ⟨x,hx,he⟩ := G.mem i
    refine ⟨x,hx,?_,fun R hr hy ↦
      ⟨hr.shift a ⟨x,hy,he⟩,⟨x,hy,he⟩⟩⟩
    have hu := G.killed i
    rw [e] at hu
    simp only [extendBlock,e,if_true,pow_succ,Module.End.mul_apply,he,hu]
  refine ⟨G.gen i,h.shift a (G.mem i),?_,fun R hr hy ↦
    ⟨hy,retained hr e hy (G.killed i)⟩⟩
  simpa only [extendBlock,e,if_false] using G.killed i

omit [FiniteDimensional ℂ V] in
theorem lifted_span (G : Family (h.shifted a)) (R : Submodule ℂ V) (hr : Stable A R)
    (he : ∀ i, G.gen i ∈ R ⊓ U ∧ G.gen i ∈ (R ⊓ U).map (factor A a))
    (hk : U.map (factor A a) ≤ R → U ⊓ LinearMap.ker (factor A a) ≤ R) : U ≤ R := by
  have hp : Stable A (R ⊓ U) := fun x hx ↦ ⟨hr x hx.1,h x hx.2⟩
  have hm := G.spans _ (hp.shifted a) (fun i ↦ (he i).2)
  have hl := hk (G.spans _ hr (fun i ↦ (he i).1.1))
  intro x hx
  obtain ⟨y,hy,heq⟩ := hm (show factor A a x ∈ U.map (factor A a) from ⟨x,hx,rfl⟩)
  have hz : x-y ∈ LinearMap.ker (factor A a) := by
    rw [LinearMap.mem_ker,map_sub,heq,sub_self]
  have hw := hl (show x-y ∈ U ⊓ LinearMap.ker (factor A a) from ⟨U.sub_mem hx hy.2,hz⟩)
  exact (R.sub_mem_iff_left hy.1).mp hw

theorem lifted_counts (G : Family (h.shifted a)) (b : ℂ) :
    ∑ i : G.I ⊕ Fin (newCount h a),
      hits b (Sum.elim (fun j ↦ extendBlock a (G.block j)) (fun _ ↦ ⟨a,1⟩) i) =
      nullity (factor (part h) b) := by
  have he : ∀ i, hits b (extendBlock a (G.block i)) = hits b (G.block i) := by
    intro i
    by_cases e : (G.block i).root = a <;> simp [hits,extendBlock,e,G.pos]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,he,G.number,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  by_cases hb : b = a
  · subst b
    simpa [hits] using count_add h a
  simp [hits,Ne.symm hb,nullity_retained h hb]

theorem extend (G : Family (h.shifted a)) :
    ∃ F : Family h, Tracks F a G := by
  choose x hx hk hr using lift_generator (h := h) G
  obtain ⟨v,hv,hw⟩ := new_generators h a
  let L : G.I ⊕ Fin (newCount h a) → Block :=
    Sum.elim (fun i ↦ extendBlock a (G.block i)) (fun _ ↦ ⟨a,1⟩)
  let y := Sum.elim x v
  have hp : ∀ i, 0 < (L i).len := by
    rintro (i|i)
    · by_cases e : (G.block i).root = a <;> simp [L,extendBlock,e,G.pos]
    exact Nat.one_pos
  have hm : ∀ i, y i ∈ U := by
    rintro (i|i)
    · exact hx i
    exact (hv i).1
  have ht : ∀ i, ((factor A (L i).root) ^ (L i).len) (y i) = 0 := by
    rintro (i|i)
    · exact hk i
    simpa [L,y] using LinearMap.mem_ker.mp (hv i).2
  have hs : ∀ R : Submodule ℂ V, Stable A R → (∀ i, y i ∈ R) → U ≤ R := by
    intro R hR hgen
    have hu : Stable A (R ⊓ U) := fun x hx ↦ ⟨hR x hx.1,h x hx.2⟩
    exact lifted_span (h := h) G R hR (fun i ↦ hr i _ hu ⟨hgen (.inl i),hx i⟩)
      (fun he ↦ hw R he (fun i ↦ hgen (.inr i)))
  let F : Family h := ⟨G.I ⊕ Fin (newCount h a),L,y,hp,hm,ht,hs,lifted_counts (h := h) G⟩
  refine ⟨F,fun w hw' ↦ ?_⟩
  change ∑ i, w (trim a (L i)) = _
  rw [Fintype.sum_sum_type]
  have he : w (trim a ⟨a,1⟩) = 0 := hw' _ (by simp [trim])
  simp [L,trim_extend,he]

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanLift

section RootRecord

/-!
# The scalar needed for a pair of opposite roots

When at least one of the roots survives in the next image, the
existing record already determines both roots.
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

def remembers (h : Stable A U) (Z : Set ℂ) : Prop :=
  ∀ b, Root (part h) b → pinned Z b

omit [FiniteDimensional ℂ V] in
theorem pin_neg {Z : Set ℂ} (hp : pinned Z a) : pinned Z (-a) :=
  fun σ hσ ↦ by rw [map_neg,hp σ hσ]

omit [FiniteDimensional ℂ V] in
theorem remembers_mono {Z Y : Set ℂ} {h : Stable A U} (hr : remembers h Z)
    (hi : Z ⊆ Y) : remembers h Y := fun b hb ↦ pinned_mono (hr b hb) hi

theorem remembers_of_shift {Z : Set ℂ} {h : Stable A U}
    (hr : remembers (h.shifted a) Z) (hp : pinned Z a) : remembers h Z := by
  intro b hb
  by_cases e : b = a
  · rwa [e]
  exact hr b (show 0 < nullity (factor (part (h.shifted a)) b) from
    (nullity_retained h e).symm ▸ (show 0 < nullity (factor (part h) b) from hb))

def survives (h : Stable A U) (a : ℂ) :=
  Root (part ((h.shifted a).shifted (-a))) a ∨ Root (part ((h.shifted a).shifted (-a))) (-a)

omit [FiniteDimensional ℂ V] in
theorem root_record {Z : Set ℂ} (h : Stable A U) (a : ℂ) (hz : Z.Finite)
    (hr : remembers ((h.shifted a).shifted (-a)) Z) :
    ∃ X : Set ℂ, X.Finite ∧ Z ⊆ X ∧ pinned X a ∧
      X.ncard ≤ Z.ncard + (if survives h a then 0 else 1) := by
  by_cases he : survives h a
  · refine ⟨Z,hz,Set.Subset.rfl,?_,by simp [he]⟩
    rcases he with h₁|h₂
    · exact hr a h₁
    simpa using pin_neg (hr (-a) h₂)
  exact ⟨insert a Z,hz.insert _,Set.subset_insert _ _,pinned_mem (Set.mem_insert _ _),
    by simpa [he] using Set.ncard_insert_le a Z⟩

theorem new_payment {x y u v : ℕ} {p : Prop} [Decidable p] (hx : 0 < x)
    (h : ¬p → u = x ∧ v = y) :
    (if p then 0 else 1) + 2*(x*y) ≤ x^2+y^2+u*v := by
  split_ifs with he
  · nlinarith [sq_nonneg ((x:ℤ)-y)]
  obtain ⟨rfl,rfl⟩ := h he
  rcases Nat.eq_zero_or_pos v with h₀|h₀
  · subst v
    nlinarith
  nlinarith [sq_nonneg ((u:ℤ)-v),Nat.mul_pos hx h₀]

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem extend_record {Z : Set ℂ} (h : Stable A U) (ha : a ≠ 0) (hz : Z.Finite)
    (hr : remembers ((h.shifted a).shifted (-a)) Z)
    (hc : C.records A ((U.map (factor A a)).map (factor A (-a))) Z) :
    ∃ X : Set ℂ, X.Finite ∧ remembers h X ∧ C.records A U X ∧
      X.ncard + (finrank ℂ ((U.map (factor A a)).map (factor A (-a))))^2 +
        (nullity (factor (part h) a))^2 + (nullity (factor (part h) (-a)))^2 ≤
          Z.ncard + (if survives h a then 0 else 1) + (finrank ℂ U)^2 := by
  obtain ⟨Y,hy,hz',hp,hs⟩ := root_record h a hz hr
  obtain ⟨X,hx,hm,hc',hk⟩ := lift_pinned_pair C h ha hy hp
    (fun σ he hf ↦ hc σ he (fun z hh ↦ hf z (hz' hh)))
  refine ⟨X,hx,?_,hc',hk.trans (Nat.add_le_add_right hs _)⟩
  apply remembers_mono _ hm
  apply remembers_of_shift (h := h) _ hp
  exact remembers_of_shift (h := h.shifted a) (remembers_mono hr hz') (pin_neg hp)

end TerminalGeometry.Terminal.Quadrics.Strings

end

end RootRecord

section JordanRecord

/-!
# A simultaneous bound for an operator and its chain-pair coefficients
-/
noncomputable section
open Module TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {h : Stable A U}

theorem first_layer {F : Family h} {G : Family (h.shifted a)}
    {L : Family ((h.shifted a).shifted (-a))} (ha : a ≠ 0)
    (e : Tracks F a G) (f : Tracks G (-a) L) (hn : ¬survives h a) :
    singles F a = nullity (factor (part h) a) ∧
      singles F (-a) = nullity (factor (part h) (-a)) := by
  have hne : -a ≠ a := fun e ↦ ha (by linear_combination -e/2)
  have h₁ := count_length_one e
  have h₂ := count_length_one f
  unfold survives Root at hn
  rw [nullity_retained (h.shifted a) hne.symm] at hn
  have he : singles F (-a) = singles G (-a) := by
    have hh := e (short (-a)) (fun x h ↦ by simp [short,h])
    unfold singles
    rw [← hh]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : (F.block i).root = -a <;> simp [short,trim,hx,hne]
  rw [he]
  unfold singles
  rw [nullity_retained h hne] at h₂
  omega

variable {ι : Type} [Fintype ι] (C : Transport V ι)

def Recorded (h : Stable A U) : Prop :=
  ∃ (F : Family h) (Z : Set ℂ), Z.Finite ∧ remembers h Z ∧ C.records A U Z ∧
    2*Z.ncard + cost F ≤ 2*(finrank ℂ U)^2

theorem record_pair (h : Stable A U) (ha : a ≠ 0) (hp : 0 < nullity (factor (part h) a))
    (ih : Recorded C ((h.shifted a).shifted (-a))) : Recorded C h := by
  obtain ⟨L,Z,hz,hr,hc,hk⟩ := ih
  obtain ⟨G,f⟩ := extend (h := h.shifted a) L
  obtain ⟨F,e⟩ := extend (h := h) G
  obtain ⟨X,hx,hr',hc',he⟩ := extend_record C h ha hz hr hc
  refine ⟨F,X,hx,hr',hc',?_⟩
  have := cost_pair ha e f
  have := new_payment hp (first_layer ha e f)
  omega

theorem record_zero_root (h : Stable A U) (ih : Recorded C (h.shifted 0)) :
    Recorded C h := by
  obtain ⟨G,Z,hz,hr,hc,hk⟩ := ih
  obtain ⟨F,e⟩ := extend (h := h) G
  have hp : pinned Z 0 := fun σ _ ↦ map_zero σ
  obtain ⟨X,hx,hi,hc',he⟩ := lift_pinned C h hz hp hc
  refine ⟨F,X,hx,remembers_mono (remembers_of_shift (h := h) hr hp) hi,hc',?_⟩
  have := cost_zero e
  omega

omit [Fintype ι] in
theorem record_empty (h : Stable A U) (hn : finrank ℂ U = 0) : Recorded C h := by
  have hh : ∀ a, nullity (factor (part h) a) = 0 := by
    intro a
    have := shifted_rank h a
    omega
  have he : U = ⊥ := Submodule.finrank_eq_zero.mp hn
  let F : Family h := ⟨Fin 0,Fin.elim0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,
    fun i ↦ i.elim0,fun _ _ _ ↦ he.le.trans bot_le,fun a ↦ by simp [hh]⟩
  refine ⟨F,∅,Set.finite_empty,fun b hb ↦ ?_,?_,by simp [cost,F]⟩
  · exact False.elim (Nat.ne_of_gt hb (hh b))
  intro σ _ _ x hx
  rw [he,Submodule.mem_bot] at hx
  have h₀ : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
  rw [hx,map_zero,h₀,map_zero]

theorem record (h : Stable A U) : Recorded C h := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · exact record_empty C h hn
    rcases Nat.eq_zero_or_pos (nullity (part h)) with he|he
    · obtain ⟨a,ha,hh⟩ := nonzero_shift h (by omega) he
      apply record_pair C h ha hh
      have := shifted_rank h a
      have := paired_rank h ha
      exact ih (finrank ℂ ((U.map (factor A a)).map (factor A (-a)))) (by omega) _ rfl
    apply record_zero_root C h
    have hf := shifted_rank h 0
    rw [show factor (part h) 0 = part h by simp [factor]] at hf
    exact ih (finrank ℂ (U.map (factor A 0))) (by omega) _ rfl

end TerminalGeometry.Terminal.Quadrics.Strings

end

end JordanRecord

section DualKernelBound

/-!
# Joint bound for the two drops at a repeated quadratic weight

Record the centered matrix and use the chain probes for the second
dual kernel. Recovering the original operator costs just the center.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem repeated_cost (k : Subfield ℂ) (T : Square (embDim H)) (t : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t t ≤ (embDim H)^2 + 1 := by
  obtain ⟨F,Z,hz,_,hr,hb⟩ := Strings.record (vectorTransport (embDim H))
    (stable_top (letters T - (t/2) • 1))
  have := Strings.quadratic_bound hd h T t F
  have := entries_bound k hz hr
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at hb
  omega

end TerminalGeometry.Terminal.Quadrics

end

end DualKernelBound

section QuadraticPairCost

/-!
# The first two image drops on quadrics in arbitrary dimension
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

open scoped Classical

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem two_drops (k : Subfield ℂ) (T : Square (embDim H)) (t s : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s ≤ (embDim H)^2 + (if t = s then 1 else 2) := by
  split_ifs with he
  · subst s
    exact repeated_cost hd h k T t
  exact (Nat.add_le_add_left (remainder_le _ _ _) _).trans (distinct_cost hd h k T he)

theorem one_drop (k : Subfield ℂ) (T : Square (embDim H)) (hT : ¬ Scalar T) (t : ℂ) :
    trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t) ≤
      2*monomialCount (embDim H) (lastDegree H) := by
  have := cost hd h k T t
  have : 0 < shiftRank T t := rank_pos hT _
  omega

theorem quadratic_drops (k : Subfield ℂ) (T : Square (embDim H)) (hT : ¬ Scalar T)
    (hn : 4 ≤ embDim H) (t s : ℂ) :
    let u := finrank ℂ ((induced h T).eigenspace t)
    let v := remainder (induced h T) t s
    trSize k (Flow.entries T) + max (2*u) (u+v+2) ≤
      2*monomialCount (embDim H) (lastDegree H) := by
  have := one_drop hd h k T hT t
  have := two_drops hd h k T t s
  have he := twice (embDim H)
  have := congrArg (monomialCount (embDim H)) hd
  dsimp only
  rw [max_def]
  split_ifs at * <;> omega

end TerminalGeometry.Terminal.Quadrics

end

end QuadraticPairCost

section LeadingPlane

/-!
# Reducing to a pencil while retaining the first two image bounds
-/
namespace TerminalGeometry.Coordinates.Leading

variable {u v m q c j d : ℕ}

theorem remove (h : Leading u v m q c) (hm : 0 < m) (hd : q ≤ m+d) :
    ∃ c', Leading u v (m-1) (q+1) c' ∧ c ≤ c'+d+1 := by
  cases h with
  | @step m q c a b h he =>
    by_cases hg : 0 < a ∧ b ≤ a+d
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.1.ne'
      refine ⟨c+a*(b+1),?_,?_⟩
      · rw [show m+a.succ-1=m+a by omega,add_assoc q b 1]
        exact .step h (by omega)
      rw [Nat.succ_mul,mul_add,mul_one]
      omega
    obtain ⟨c',hc',hl⟩ := h.remove (d := d) (by omega) (by omega)
    refine ⟨c'+a*b,?_,by omega⟩
    rw [show m+a-1=m-1+a by omega,show q+b+1=q+1+b by omega]
    exact .step hc' he

theorem reduce (h : Leading u v m q c) (hj : j ≤ m) (hm : m ≤ q) :
    ∃ c', Leading u v j (q+(m-j)) c' ∧ c+j*(q+(m-j)) ≤ m*q+c' := by
  induction m, hj using Nat.le_induction generalizing q c with
  | base =>
    rw [Nat.sub_self,add_zero]
    exact ⟨c,h,by omega⟩
  | succ m hj ih =>
    obtain ⟨c₀,hc₀,he⟩ := h.remove (d := q-(m+1)) (by omega) (by omega)
    rw [Nat.succ_sub_one] at hc₀
    obtain ⟨c',hc',hi⟩ := ih hc₀ (by omega)
    rw [show q+(m.succ-j) = q+1+(m-j) by omega]
    refine ⟨c',hc',?_⟩
    rw [mul_add m,mul_one] at hi
    rw [Nat.succ_mul]
    omega

theorem plane (h : Leading u v m q c) (hv : v ≤ u) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    c + 2*(m+q) ≤ m*q + max (2*u) (u+v+2) := by
  have he : ∃ c', Leading u v 2 (m+q-2) c' ∧ c + 2*(m+q-2) ≤ m*q + c' := by
    rcases le_total m q with ho|ho
    · rw [show m+q-2=q+(m-2) by omega]
      exact h.reduce hm ho
    rw [show m+q-2=m+(q-2) by omega,mul_comm m q]
    exact h.swap.reduce hq ho
  obtain ⟨c',hc',hi⟩ := he
  rcases hc'.pair rfl hv with h'|h' <;> omega

end TerminalGeometry.Coordinates.Leading

end LeadingPlane

section NetCount

/-!
# Six quadratic monomials, three relations and three outputs
-/
namespace TerminalGeometry.Coordinates.Leading

variable {m q u v c : ℕ}

theorem net (hl : Leading u v m q c) (hm : m = 3) (hq : q = 3)
    (hu : u ≤ 3) (hv : v ≤ u) :
    c+2 ≤ u+v ∨ (u = 2 ∧ v = 2 ∧ c ≤ 3) := by
  cases hl with
  | @step m q c a b hl hs =>
    have hc := hl.cost
    have hd := hl.swap.cost
    have hm' : m ≤ 3 := by omega
    have hq' : q ≤ 3 := by omega
    interval_cases m <;> interval_cases q <;>
      obtain rfl : a = 3-_ := (Nat.sub_eq_of_eq_add' hm.symm).symm <;>
      obtain rfl : b = 3-_ := (Nat.sub_eq_of_eq_add' hq.symm).symm <;>
      omega

end TerminalGeometry.Coordinates.Leading

end NetCount

section DiagonalRecursion

/-!
# A second-order relation on the diagonals of a table

Once shorter diagonals vanish, each new diagonal has zero second
differences after alternating the signs. Zero values at the two
ends force the entire diagonal to vanish.
-/
namespace TerminalGeometry.Terminal.Quadrics

variable {P : ℕ → ℕ → ℂ}

def DiagonalRule (P : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, P i j = 0 → P (i+1) j = 0 → P i (j+1) = 0 →
    P (i+2) j + 2 * P (i+1) (j+1) + P i (j+2) = 0

theorem diagonal_step (hp : DiagonalRule P) (hz : ∀ j, P 0 j = 0)
    {n : ℕ} (hl : ∀ i j, i+j < n → P i j = 0)
    (i j : ℕ) (he : i+j+1 = n) :
    (i : ℂ) * P (i+1) j + ((i : ℂ)+1) * P i (j+1) = 0 := by
  induction i generalizing j with
  | zero => simp [hz]
  | succ i ih =>
    have hr := hp i j (hl _ _ (by omega)) (hl _ _ (by omega)) (hl _ _ (by omega))
    have hi := ih (j+1) (by omega)
    rw [Nat.cast_succ]
    linear_combination ((i : ℂ)+1)*hr - hi

theorem table_zero (hp : DiagonalRule P) (hz : ∀ j, P 0 j = 0) (hv : ∀ i, P i 0 = 0) :
    ∀ i j, P i j = 0 := by
  suffices hh : ∀ n i j, i+j = n → P i j = 0 from fun i j ↦ hh _ i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j
    induction j generalizing i with
    | zero => exact fun _ ↦ hv i
    | succ j hj =>
      intro he
      have hr := diagonal_step hp hz (n := n)
        (fun a b h ↦ ih (a+b) h _ _ rfl) i j (by omega)
      rw [hj (i+1) (by omega),mul_zero,zero_add] at hr
      exact (mul_eq_zero.mp hr).resolve_left (by
        rw [← Nat.cast_succ]
        exact_mod_cast Nat.succ_ne_zero i)

end TerminalGeometry.Terminal.Quadrics

end DiagonalRecursion

section CyclicVector

/-!
# A cyclic vector for an operator with one-dimensional eigenspaces

Normalize one eigenfunctional for each eigenvalue of the dual
operator to take value 1 on a single vector. Its invariant span
has no nonzero eigenfunctional in the annihilator.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable [FiniteDimensional ℂ V]

theorem separates (h : ∀ t, finrank ℂ (A.eigenspace t) ≤ 1) :
    ∃ v : V, ∀ t (f : Dual ℂ V), Module.End.HasEigenvector A.dualMap t f → f v ≠ 0 := by
  let B : Module.End ℂ (Dual ℂ V) := A.dualMap
  let S := {t | B.HasEigenvalue t}
  choose g hg using fun t : S ↦ Module.End.HasEigenvalue.exists_hasEigenvector
    (show B.HasEigenvalue t.val from t.property)
  let b := Basis.span (B.eigenvectors_linearIndependent S g hg)
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (b.constr ℂ (fun _ ↦ (1 : ℂ)))
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ V).surjective l
  have he (t : S) : g t v = 1 := by
    have ha := DFunLike.congr_fun hl (b t)
    rw [Basis.constr_basis,LinearMap.comp_apply,Submodule.subtype_apply] at ha
    rw [show (b t).val = g t from Basis.span_apply _ t] at ha
    exact ha
  refine ⟨v,fun t f hf h0 ↦ ?_⟩
  let i : S := ⟨t,Module.End.hasEigenvalue_of_hasEigenvector hf⟩
  have hle : Submodule.span ℂ {f} ≤ B.eigenspace t :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hf.1
  have eq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_singleton hf.2]
    exact (dual_dimension A t).trans_le (h t))
  have hm : g i ∈ Submodule.span ℂ {f} := eq.symm ▸ (hg i).1
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have := he i
  rw [← ha,LinearMap.smul_apply,h0,smul_zero] at this
  exact zero_ne_one this


def Cyclic (A : Module.End ℂ V) (v : V) : Prop :=
  ∀ W : Submodule ℂ V, v ∈ W → (∀ x ∈ W, A x ∈ W) → W = ⊤

theorem cyclic (h : ∀ t, finrank ℂ (A.eigenspace t) ≤ 1) :
    ∃ v, Cyclic A v := by
  obtain ⟨v,hv⟩ := separates h
  refine ⟨v,fun W hw ha ↦ ?_⟩
  by_contra he
  let N := W.dualAnnihilator
  let B : Module.End ℂ (Dual ℂ V) := A.dualMap
  have hn : N ≠ ⊥ := fun h ↦ he (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  letI : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hp (f : Dual ℂ V) (hf : f ∈ N) : B f ∈ N := by
    rw [show N = W.dualAnnihilator from rfl, Submodule.mem_dualAnnihilator]
    exact fun x hx ↦ (Submodule.mem_dualAnnihilator f).mp hf _ (ha x hx)
  let D : Module.End ℂ N := B.restrict hp
  obtain ⟨t,ht⟩ := D.exists_eigenvalue
  obtain ⟨f,hf⟩ := ht.exists_hasEigenvector
  have hfm : B f.val = t • f.val := congrArg Subtype.val hf.apply_eq_smul
  have hfn : f.val ≠ 0 := fun h0 ↦ hf.2 (Subtype.ext h0)
  exact hv t f.val ⟨Module.End.mem_eigenspace_iff.mpr hfm,hfn⟩
    ((Submodule.mem_dualAnnihilator f.val).mp f.property v hw)

variable {v : V}

def chain (A : Module.End ℂ V) (v : V) (i : ℕ) := (A^i) v

omit [FiniteDimensional ℂ V] in
theorem chain_next (i : ℕ) : chain A v (i+1) = A (chain A v i) := by
  rw [chain,pow_succ',Module.End.mul_apply]
  rfl

theorem Cyclic.span (h : Cyclic A v) {n : ℕ} (hn : finrank ℂ V ≤ n) :
    Submodule.span ℂ (chain A v '' Set.Iio n) = ⊤ := by
  let W := fun k : ℕ ↦ Submodule.span ℂ (chain A v '' Set.Iio k)
  have hm {i k : ℕ} (hi : i < k) : chain A v i ∈ W k :=
    Submodule.subset_span (Set.mem_image_of_mem _ hi)
  have inc (k : ℕ) : W k ≤ W (k+1) :=
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
  have step (k : ℕ) (he : W k = W (k+1)) : W k = ⊤ := by
    have hv : v ∈ W k := by
      rw [he]
      simpa only [chain,pow_zero,Module.End.one_apply] using
        (hm (i := 0) (k := k+1) (Nat.zero_lt_succ _))
    have ha : W k ≤ (W (k+1)).comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change A (chain A v i) ∈ W (k+1)
      rw [← chain_next]
      exact hm (Nat.succ_lt_succ hi)
    rw [← he] at ha
    exact h _ hv (fun _ hx ↦ ha hx)
  have hr (k : ℕ) (hk : W k ≠ ⊤) : k ≤ finrank ℂ (W k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hne : W k ≠ ⊤ := fun he ↦ hk
        (top_unique (he ▸ inc k : ⊤ ≤ W (k+1)))
      have ht : finrank ℂ (W k) < finrank ℂ (W (k+1)) := lt_of_not_ge fun hg ↦
        hne (step k (Submodule.eq_of_le_of_finrank_le (inc k) hg))
      exact (ih hne).trans_lt ht
  by_contra he
  exact he (Submodule.eq_top_of_finrank_eq ((W n).finrank_le.antisymm (hn.trans (hr n he))))

end TerminalGeometry.Terminal.Cubic

end

end CyclicVector

section CyclicPairRule

/-!
# One row determines a form subject to a quadratic equation on a cyclic space
-/
noncomputable section
open HilbertModality Module
open TerminalGeometry.Terminal.Cubic
namespace TerminalGeometry.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {v : V}

theorem chain_kills (hv : Cyclic A v) (f : Dual ℂ V)
    (hf : ∀ i, f (chain A v i) = 0) (x : V) : f x = 0 := by
  have he : Submodule.span ℂ (chain A v '' Set.Iio (finrank ℂ V)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact hf i
  rw [hv.span le_rfl] at he
  exact he (Submodule.mem_top (x := x))

theorem row_kills (hv : Cyclic A v) (B : Bilin V)
    (hs : ∀ x y, B y x = B x y)
    (h : ∀ x y, B x y = 0 → B (A x) y = 0 → B x (A y) = 0 →
      B (A (A x)) y + 2*B (A x) (A y) + B x (A (A y)) = 0)
    (hz : ∀ x, B v x = 0) (x y : V) : B x y = 0 := by
  let P := fun i j ↦ B (chain A v i) (chain A v j)
  have hr : DiagonalRule P := by
    intro i j
    simp only [P,chain_next]
    exact h _ _
  have hu : ∀ j, P 0 j = 0 := by
    intro j
    simp [P,chain,hz]
  have hw : ∀ i, P i 0 = 0 := fun i ↦ (hs _ _).trans (hu i)
  have ht := table_zero hr hu hw
  rw [hs]
  apply chain_kills hv (B y)
  intro j
  rw [hs]
  exact chain_kills hv (B (chain A v j)) (ht j) y

end TerminalGeometry.Terminal.Quadrics

end

end CyclicPairRule

section PairEvaluation

/-!
# The second-order equation on products of letters
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {H : HF} {n : ℕ} {t : ℂ}
variable (hd : lastDegree H = 2)

variable {h : 2 ≤ lastDegree H} {T : Square (embDim H)} {s : ℂ}

theorem pair_equation (f : pairDual (induced h T) t s)
    (x y : Vec (embDim H)) (hx : evaluate hd f.val x y = 0)
    (ha : evaluate hd f.val (letters T x) y = 0)
    (hb : evaluate hd f.val x (letters T y) = 0) :
    evaluate hd f.val (letters T (letters T x)) y +
      2 * evaluate hd f.val (letters T x) (letters T y) +
      evaluate hd f.val x (letters T (letters T y)) = 0 := by
  have h₁ : f.val ((induced h T) (product hd x y)) = 0 := by
    rw [product_action,map_add]
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
  have he := probe_zero f (product hd x y) hx h₁
  change f.val (induced h T (induced h T (product hd x y))) = 0 at he
  rw [product_action,map_add,product_action,product_action,map_add,map_add,map_add] at he
  change f.val (product hd (letters T (letters T x)) y) +
    2*f.val (product hd (letters T x) (letters T y)) +
    f.val (product hd x (letters T (letters T y))) = 0
  linear_combination he

def rowMap (T : Square (embDim H)) (t s : ℂ) (h : 2 ≤ lastDegree H)
    (v : Vec (embDim H)) :
    pairDual (induced h T) t s →ₗ[ℂ] Dual ℂ (Vec (embDim H)) where
  toFun f := evaluate hd f.val v
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

theorem row_zero {v : Vec (embDim H)} (hv : Cubic.Cyclic (letters T) v)
    {f : pairDual (induced h T) t s} (hf : rowMap hd T t s h v f = 0) :
    f = 0 := by
  have hs (x y) : evaluate hd f.val y x = evaluate hd f.val x y :=
    congrArg f.val (show product hd y x = product hd x y from Subtype.ext (mul_comm _ _))
  have hr := row_kills hv (evaluate hd f.val) hs (pair_equation hd f)
    (fun x ↦ DFunLike.congr_fun hf x)
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    exact (DFunLike.congr_fun hg (product hd x x)).trans (hr x x)
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  exact (DFunLike.congr_fun hg w).symm.trans
    (show g w.val = 0 from hspan (forms_span (H := H) w.property))

include hd in
theorem cyclic_pair (h : 2 ≤ lastDegree H) (T : Square (embDim H))
    (hc : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1) (t s : ℂ) :
    finrank ℂ ((induced h T).eigenspace t) + remainder (induced h T) t s ≤ embDim H := by
  obtain ⟨v,hv⟩ := Cubic.cyclic hc
  have hi : Function.Injective (rowMap hd T t s h v) := by
    intro f g he
    apply sub_eq_zero.mp
    apply row_zero hd hv
    rw [map_sub,he,sub_self]
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin] at he
  rwa [← probe_dimension]

end TerminalGeometry.Terminal.Quadrics

end

end PairEvaluation
