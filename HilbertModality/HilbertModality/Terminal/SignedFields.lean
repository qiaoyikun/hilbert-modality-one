import HilbertModality.Terminal.Classes
import HilbertModality.Terminal.Codes
import HilbertModality.Terminal.Models
import HilbertModality.Terminal.SignedDiagram

section SignedConjugation

/-!
# A chart for every label, compatible with field automorphisms
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Parameters Moduli

def Vertex.move (σ : ℂ ≃+* ℂ) : Vertex → Vertex
  | regular t => regular (t.map σ)
  | v => v

theorem Vertex.move_eq (v : Vertex) (σ : ℂ ≃+* ℂ) :
    v.move σ = v ↔ σ v.value = v.value := by
  rcases v with _|_|_|_|(_|t) <;> simp [move,value]

def Point.act (σ : ℂ ≃+* ℂ) (p : Point) : Point :=
  ⟨⟨σ p.form.a,σ p.form.b,σ p.form.c,σ p.form.d,σ p.form.e⟩,σ p.sign⟩

def Vertex.start (v : Vertex) : Point :=
  if v.point.form.a = 0 then v.point.shear 1 else v.point

theorem Vertex.start_has (v : Vertex) : Has (diagram v).out.val v.start := by
  unfold start
  split
  · exact v.has.moves (.shear _ _)
  exact v.has

theorem Vertex.first (v : Vertex) : v.start.form.a ≠ 0 := by
  unfold start
  split
  · rename_i h
    rcases v with _|_|_|_|(_|s) <;> norm_num [point,Point.shear,Q.shear] at h ⊢
    norm_num [h]
  exact ‹_›

theorem Vertex.chart_eq (v : Vertex) : diagram v = ofLaw (chart v.start) :=
  (chart_iff _ (v.start_has.valid (diagram v).out.property) v.first).mp v.start_has

variable (σ : ℂ ≃+* ℂ)

theorem Vertex.move_point (v : Vertex) : (v.move σ).point = v.point.act σ := by
  rcases v with _|_|_|_|(_|t) <;> simp [move,point,Point.act,map_ofNat]

theorem Vertex.move_start (v : Vertex) : (v.move σ).start.unit = v.start.unit.act σ := by
  simp only [start,move_point,Point.act,map_eq_zero]
  split <;> ext <;> simp [Point.unit,Point.shear,Q.shear,Point.act,map_ofNat]

theorem twist_B (i : Fin 7) : twist σ _ (B i) = B i := by
  rw [B,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_word (p : Point) (i j : ℕ) :
    twist σ _ (word p i j) = word (p.act σ) i j := by
  unfold word
  split <;> simp only [map_add,LinearEquiv.map_smulₛₗ,twist_B,Point.act,map_zero,
    map_neg,map_sub,map_mul,map_ofNat]
  all_goals rfl

theorem conjugate_law (p : Point) :
    conjugate σ (law p) = law (p.act σ) := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  have ht := conjugate_mul σ (law p) (B i) (B j)
  rw [twist_B,twist_B,law_basis,twist_word] at ht
  exact ht.trans (law_basis _ _ _).symm

def Vertex.table (v : Vertex) : Table H := lawCoordinates (chart v.start).val

theorem Vertex.represents (v : Vertex) : Encodes v.table (diagram v) := by
  rw [v.chart_eq]
  exact encodes_law _

theorem Vertex.move_table (v : Vertex) : (v.move σ).table = σ ∘ v.table := by
  unfold table chart
  simp only
  rw [move_start,← conjugate_law,coord_conjugate]

theorem twist_diagram (v : Vertex) :
    twistOrder σ H (diagram v) = diagram (v.move σ) := by
  have h := twist_encodes σ v.represents
  rw [← Vertex.move_table] at h
  exact h.unique (v.move σ).represents

theorem fixed_iff (v : Vertex) :
    twistOrder σ H (diagram v) = diagram v ↔ σ v.value = v.value := by
  rw [twist_diagram,diagram.injective.eq_iff,v.move_eq]

end TerminalGeometry.BinaryPencil

end

end SignedConjugation

section ParameterRecovery

/-!
# Recovering parameters from a finite set of coordinates

Fixing the coordinates must fix the class. The class stabilizer
may permute the coordinates, with no prescribed bound on the group.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {H : HF} {a : Classes H}

theorem count_of_coordinates (hf : B.Finite) (he : classField k a = fieldOf k B) :
    count k a = trSize k B := by
  rw [← code_rank]
  apply le_antisymm
  · apply trSize_le_of_subset k hf
    rw [← he,classField_code]
    exact subset_fieldOf _ _
  apply trSize_le_of_subset k (Set.finite_range _)
  rw [← classField_code,he]
  exact subset_fieldOf _ _

theorem recover_coordinates (hf : B.Finite)
    (fix : ∀ σ, Fixes k B σ → twistOrder σ H a = a)
    (perm : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ z ∈ B, σ z ∈ B) :
    classField k a = fieldOf k B ∧ count k a = trSize k B := by
  suffices he : classField k a = fieldOf k B from ⟨he,count_of_coordinates hf he⟩
  apply le_antisymm
  · apply (classField_le_iff (base_le k B)).mpr
    apply form_iff_fixed.mpr
    intro σ hσ
    exact fix σ ⟨fun z hz ↦ hσ.1 z (base_le _ _ hz),
      fun z hz ↦ hσ.1 z (subset_fieldOf _ _ hz)⟩
  apply fieldOf_le_closed (base_le_classField k a)
  intro z hz
  have hm : z ∈ fieldOf (classField k a) ∅ :=
    algebraic_of_finite hf fun σ hσ ↦ perm σ
      ⟨fun z h ↦ hσ.1 z (base_le_classField _ _ h),hσ.2⟩ hσ.classField_fixed z hz
  rw [(closed_iff _).mp inferInstance] at hm
  exact hm

end TerminalGeometry.Parameters

end

end ParameterRecovery

section ScalarInvariant

/-! Coordinates with the same stabilizer as a class determine its fields and parameter count. -/
noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {H : HF} {A : Classes H} {z : ℂ}

/-- The stabilizer of the class fixes exactly the same data as pointwise
fixation of the specified scalars. No simultaneous choice over all classes is needed. -/
def StabilizerCoordinates (A : Classes H) (B : Set ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, twistOrder σ H A = A ↔ ∀ z ∈ B, σ z = z

namespace StabilizerCoordinates

variable {B : Set ℂ} (h : StabilizerCoordinates A B) (k : Subfield ℂ)
include h

theorem moduli :
    moduliField k A = (IntermediateField.adjoin k B).toSubfield := by
  ext x
  rw [mem_moduliField,← fixed_iff_mem]
  simp_rw [fixes_adjoin_iff,h _]
  exact ⟨fun hs σ hx ↦ hs σ (hx.mono (Set.empty_subset _)) hx.2,
    fun hs σ hx he ↦ hs σ ⟨hx.1,he⟩⟩

theorem field : classField k A = fieldOf k B := by
  rw [classField_moduliField,h.moduli,fieldOf_adjoin]

theorem rank (hb : B.Finite) : count k A = trSize k B :=
  count_of_coordinates hb (h.field k)

end StabilizerCoordinates

def ScalarInvariant (A : Classes H) (z : ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, twistOrder σ H A = A ↔ σ z = z

variable (h : ScalarInvariant A z) (k : Subfield ℂ)
include h

theorem ScalarInvariant.singleton : StabilizerCoordinates A {z} := by
  intro σ
  simpa using h σ

theorem ScalarInvariant.mem : z ∈ moduliField k A :=
  mem_moduliField.mpr fun σ _ hA ↦ (h σ).mp hA

theorem ScalarInvariant.fixed :
    (∀ σ, Fixes k ∅ σ → twistOrder σ H A = A) ↔ z ∈ k := by
  simp_rw [h _]
  exact fixed_iff_mem

theorem ScalarInvariant.moduli :
    moduliField k A = (IntermediateField.adjoin k {z}).toSubfield :=
  h.singleton.moduli k

theorem ScalarInvariant.field : classField k A = fieldOf k {z} :=
  h.singleton.field k

theorem ScalarInvariant.rank : count k A = trSize k {z} :=
  h.singleton.rank k (Set.finite_singleton _)

theorem ScalarInvariant.algebraic : count k A = 0 ↔ IsAlgebraic k z := by
  rw [count_zero,form_iff_fixed,h.fixed,mem_algebraic_iff]

theorem ScalarInvariant.transcendental : count k A = 1 ↔ Transcendental k z := by
  refine ⟨fun he ha ↦ (show (0 : ℕ) ≠ 1 by decide)
    (((h.algebraic k).mpr ha).symm.trans he),fun hn ↦ ?_⟩
  rw [h.rank]
  simpa using trSize_insert_new k Set.finite_empty (mt (mem_algebraic_iff k).mp hn)

end TerminalGeometry.Parameters

end

end ScalarInvariant

section SignedFields

/-!
# Scalar descent, field of moduli and parameter count for a cubic pencil
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Parameters Moduli

open Descent
variable (k : Subfield ℂ)

theorem invariant (v : Vertex) : ScalarInvariant (diagram v) v.value := fun σ ↦ fixed_iff σ v

theorem field_of_moduli (v : Vertex) :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  (invariant v).moduli k

theorem table_over (v : Vertex) (hv : v.value ∈ k) : Set.range v.table ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have h := Vertex.move_table σ v
  rw [(v.move_eq σ).mpr (hσ.1 _ hv)] at h
  exact congrFun h.symm i

theorem hasForm_iff (v : Vertex) : HasForm k (diagram v) ↔ v.value ∈ k := by
  constructor
  · exact fun h ↦ (moduliField_le_of_form le_rfl h) ((invariant v).mem k)
  exact fun hv ↦ form_of_table (encodes_iff_tables.mp v.represents) (table_over k v hv)

theorem descends (a : Classes H) : HasForm (moduliField k a) a := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  exact (hasForm_iff _ v).mpr ((invariant v).mem k)

theorem fixed_descent (a : Classes H) :
    HasForm k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  exact (hasForm_iff k v).trans ((invariant v).fixed k).symm

theorem class_field (v : Vertex) : classField k (diagram v) = fieldOf k {v.value} :=
  (invariant v).field k

theorem scalar_count (v : Vertex) : count k (diagram v) = trSize k {v.value} :=
  (invariant v).rank k

theorem count_zero_iff (v : Vertex) : count k (diagram v) = 0 ↔ IsAlgebraic k v.value :=
  (invariant v).algebraic k

theorem count_one_iff (v : Vertex) : count k (diagram v) = 1 ↔ Transcendental k v.value :=
  (invariant v).transcendental k

end TerminalGeometry.BinaryPencil

end

end SignedFields

section ScalarConjugate

/-!
# Coefficientwise conjugation for every scalar-tail multiplication table
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.ScalarTail

variable {e d m : ℕ} (σ : ℂ ≃+* ℂ) {B : Frame e d m}
  (hf : ∀ i, twist σ _ (B i) = B i)

include hf

theorem twist_W (c : Coeff) (p q : ℕ) :
    twist σ _ (W B c p q) = W B (σ ∘ c) p q := by
  have hp (n) : twist σ _ (P B n) = P B n := by
    unfold P
    split
    · exact hf _
    exact map_zero _
  unfold W
  split_ifs
  · exact hf _
  · rw [LinearEquiv.map_smulₛₗ,hp]
    rfl
  · exact map_zero _
  exact hp _

theorem conjugate_scalar (c : Coeff) :
    conjugate σ (law B c) = law B (σ ∘ c) := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  have ht := conjugate_mul σ (law B c) (B i) (B j)
  rw [hf,hf,law_basis,twist_W σ hf] at ht
  exact ht.trans (law_basis _ _ _ _).symm

end TerminalGeometry.ScalarTail

end

end ScalarConjugate

section QuarticConjugates

/-!
# A representative in a fixed basis, commuting with all automorphisms

For the four constant vertices first shear by one. Every other
normal form already belongs to the x⁴ chart.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters TerminalGeometry.Moduli
namespace TerminalGeometry.TerminalQuartic

open Vertex

def Vertex.move (σ : ℂ ≃+* ℂ) : Vertex → Vertex
  | regular t => regular (t.map σ)
  | v => v

/-- The scalar used for field adjunction. It need not separate the
constant vertices. -/
def Vertex.value : Vertex → ℂ
  | regular (some t) => t
  | _ => 0

theorem Vertex.move_eq (v : Vertex) (σ : ℂ ≃+* ℂ) :
    v.move σ = v ↔ σ v.value = v.value := by
  cases v with
  | regular t => cases t <;> simp [move,value]
  | _ => simp [move,value]

def Vertex.point : Vertex → Q
  | regular (some t) => Q.regular (some t)
  | v => v.form.shear 1

theorem Vertex.point_has (v : Vertex) : Has (diagram v).out.val v.point := by
  cases v with
  | regular t =>
    cases t with
    | none => exact (diagram_has _).shear _
    | some _ => exact diagram_has _
  | _ => exact (diagram_has _).shear _

theorem Vertex.point_nonzero (v : Vertex) : v.point.a ≠ 0 := by
  cases v with
  | regular t =>
    cases t with
    | none => norm_num [point,form,Q.regular,Q.shear,normal]
    | some t =>
      simp only [point,Q.regular]
      split <;> simp_all [normal]
  | _ => norm_num [point,form,Q.shear,normal]

theorem Vertex.chart_eq (v : Vertex) : diagram v = ofLaw (chart v.point) :=
  (chart_iff _ v.point_nonzero).mp v.point_has

def Vertex.table (v : Vertex) : Table H := lawCoordinates (chart v.point).val

theorem Vertex.represents (v : Vertex) : Encodes v.table (diagram v) := by
  rw [v.chart_eq]
  exact encodes_law _

theorem Vertex.move_point (σ : ℂ ≃+* ℂ) (v : Vertex) :
    (v.move σ).point = ⟨σ v.point.a,σ v.point.b,σ v.point.c,σ v.point.d,σ v.point.e⟩ := by
  cases v with
  | regular t =>
    cases t with
    | none => simp [map_ofNat,move,point,form,Q.regular,Q.shear,normal]
    | some t =>
      by_cases h : t = 0 <;> simp [move,point,Q.regular,h,normal]
  | _ => simp [map_ofNat,move,point,form,Q.shear,normal]

theorem Vertex.move_coeff (σ : ℂ ≃+* ℂ) (v : Vertex) :
    (v.move σ).point.coeff = σ ∘ v.point.coeff := by
  rw [move_point]
  funext i
  simp only [Q.coeff,Function.comp_apply]
  split_ifs <;> simp


section
open ScalarTail
variable (σ : ℂ ≃+* ℂ)

theorem twist_frame (i : Idx 4 4) : twist σ _ (frame i) = frame i := by
  rw [frame,Basis.reindex_apply,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_word (c : Coeff) (p q : ℕ) :
    twist σ _ (W frame c p q) = W frame (σ ∘ c) p q :=
  twist_W σ (twist_frame σ) c p q

theorem conjugate_law (c : Coeff) :
    conjugate σ (law frame c) = law frame (σ ∘ c) :=
  conjugate_scalar σ (twist_frame σ) c

theorem Vertex.move_table (v : Vertex) :
    (v.move σ).table = σ ∘ v.table := by
  unfold table TerminalQuartic.chart
  simp only
  rw [move_coeff,← conjugate_law,coord_conjugate]

theorem twist_diagram (v : Vertex) :
    twistOrder σ H (diagram v) = diagram (v.move σ) := by
  have h := twist_encodes σ v.represents
  rw [← Vertex.move_table] at h
  exact h.unique (v.move σ).represents

theorem fixed_iff (v : Vertex) :
    twistOrder σ H (diagram v) = diagram v ↔ σ v.value = v.value := by
  rw [twist_diagram,diagram.injective.eq_iff,move_eq]

end

end TerminalGeometry.TerminalQuartic

end

end QuarticConjugates

section QuarticFields

/-!
# No obstruction to descent for a terminal binary quartic

Use the same table over every subfield containing the parameter.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters TerminalGeometry.Descent
namespace TerminalGeometry.TerminalQuartic

variable (k : Subfield ℂ) (v : Vertex)

theorem invariant : ScalarInvariant (diagram v) v.value := fun σ ↦ fixed_iff σ v

theorem value_mem : v.value ∈ moduliField k (diagram v) :=
  (invariant v).mem k

theorem fixed_value :
    (∀ σ, Fixes k ∅ σ → twistOrder σ H (diagram v) = diagram v) ↔ v.value ∈ k :=
  (invariant v).fixed k

theorem table_over (hv : v.value ∈ k) : Set.range v.table ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have h := Vertex.move_table σ v
  rw [(v.move_eq σ).mpr (hσ.1 _ hv)] at h
  exact congrFun h.symm i

theorem hasForm_iff : HasForm k (diagram v) ↔ v.value ∈ k := by
  constructor
  · exact fun h ↦ (moduliField_le_of_form le_rfl h) (value_mem k v)
  exact fun hv ↦ form_of_table (encodes_iff_tables.mp v.represents) (table_over k v hv)

theorem field_of_moduli :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  (invariant v).moduli k

theorem descends (a : Classes H) : HasForm (moduliField k a) a := by
  obtain ⟨w,rfl⟩ := diagram.surjective a
  exact (hasForm_iff _ w).mpr (value_mem k w)

theorem fixed_descent (a : Classes H) :
    HasForm k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a := by
  obtain ⟨w,rfl⟩ := diagram.surjective a
  exact (hasForm_iff k w).trans (fixed_value k w).symm

theorem class_field : classField k (diagram v) = fieldOf k {v.value} :=
  (invariant v).field k

theorem scalar_count : count k (diagram v) = trSize k {v.value} :=
  (invariant v).rank k

theorem count_zero_iff : count k (diagram v) = 0 ↔ IsAlgebraic k v.value :=
  (invariant v).algebraic k

theorem count_one_iff : count k (diagram v) = 1 ↔ Transcendental k v.value :=
  (invariant v).transcendental k

end TerminalGeometry.TerminalQuartic

end

end QuarticFields

section SignedProjectionFields

/-!
# The square parameter of the unsigned orbit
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

open Parameters Descent

theorem forget_move (σ : ℂ ≃+* ℂ) (v : Vertex) :
    forget (v.move σ) = (forget v).move σ := by
  rcases v with _|_|_|_|(_|t) <;>
    simp [Vertex.move,forget,forgetParameter,TerminalQuartic.Vertex.move]
  split <;> simp [TerminalQuartic.special,map_ofNat]

theorem project_twist (σ : ℂ ≃+* ℂ) (X : Classes H) :
    project (twistOrder σ H X) = twistOrder σ TerminalQuartic.H (project X) := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  rw [twist_diagram,project_diagram,project_diagram,TerminalQuartic.twist_diagram,forget_move]

theorem project_invariant (v : Vertex) :
    ScalarInvariant (project (diagram v)) (v.value^2) := by
  intro σ
  rw [← project_twist,project_fiber,involution_diagram,twist_diagram,map_pow]
  rcases v with _|_|_|_|(_|t) <;>
    simp [Vertex.move,Vertex.value,Vertex.reverse,sq_eq_sq_iff_eq_or_eq_neg]

variable (k : Subfield ℂ)

theorem project_moduli (v : Vertex) :
    moduliField k (project (diagram v)) = (IntermediateField.adjoin k {v.value^2}).toSubfield :=
  (project_invariant v).moduli k

theorem project_form (v : Vertex) :
    HasForm k (project (diagram v)) ↔ v.value^2 ∈ k :=
  (TerminalQuartic.fixed_descent k _).trans ((project_invariant v).fixed k)

theorem project_count (X : Classes H) : count k (project X) = count k X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  by_cases h : IsAlgebraic k v.value
  · rw [((project_invariant v).algebraic k).mpr (h.pow 2),(count_zero_iff k v).mpr h]
  have ht : Transcendental k (v.value^2) := fun ha ↦ h (.of_pow (by decide : 0 < 2) ha)
  rw [((project_invariant v).transcendental k).mpr ht,(count_one_iff k v).mpr h]

theorem lift_criterion (v : Vertex) :
    (∃ X, project X = project (diagram v) ∧ HasForm k X) ↔ v.value ∈ k := by
  refine ⟨?_,fun hv ↦ ⟨_,rfl,(hasForm_iff _ _).mpr hv⟩⟩
  rintro ⟨X,h,hX⟩
  rcases project_fiber.mp h with rfl|rfl
  · exact (hasForm_iff k _).mp hX
  rw [involution_diagram,hasForm_iff] at hX
  rcases v with _|_|_|_|(_|t) <;> simp_all [Vertex.reverse,Vertex.value]

end TerminalGeometry.BinaryPencil

end

end SignedProjectionFields
