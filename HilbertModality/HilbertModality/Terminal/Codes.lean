import HilbertModality.Terminal.Models

section ClassField

/-!
# The least algebraically closed field of definition

This concerns the unmarked unital algebra. We make no descent
assumption about the intersection of arbitrary fields of definition.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {k L : Subfield ℂ} {H : HF} {a : Classes H} {x : Table H}

def classField (k : Subfield ℂ) (a : Classes H) : Subfield ℂ :=
  sInf {L : Subfield ℂ | k ≤ L ∧ IsAlgClosed L ∧ Descent.HasForm L a}

theorem MinimumTable.le_of_form (hx : MinimumTable k a x)
    [IsAlgClosed L] (hk : k ≤ L) (hf : Descent.HasForm L a) :
    fieldOf k (Set.range x) ≤ L := by
  obtain ⟨B,_,hl,hs⟩ := form_parameters hf k
  obtain ⟨_,ht,y,hy,ha,_⟩ := representative k (a := a) (j := orbitDimension a) rfl
  have he := coordinates_algebraic hs ht.stable (ht.finite _) ⟨ha,hy⟩
  exact (hx.field_le ha).trans ((fieldOf_le he).trans (fieldOf_le_closed hk hl))

theorem MinimumTable.classField_eq (hx : MinimumTable k a x) :
    classField k a = fieldOf k (Set.range x) := by
  apply le_antisymm
  · exact sInf_le ⟨base_le _ _,inferInstance,form_of_table hx.mem (subset_fieldOf k _)⟩
  refine le_sInf fun L h ↦ ?_
  letI := h.2.1
  exact hx.le_of_form h.1 h.2.2

theorem classField_isLeast (k : Subfield ℂ) (a : Classes H) :
    IsLeast {L : Subfield ℂ | k ≤ L ∧ IsAlgClosed L ∧ Descent.HasForm L a} (classField k a) := by
  obtain ⟨x,hx⟩ := minimum_table k a
  refine ⟨?_,fun _ h ↦ sInf_le h⟩
  rw [hx.classField_eq]
  exact ⟨base_le _ _,inferInstance,form_of_table hx.mem (subset_fieldOf k _)⟩

instance classField_isAlgClosed (k : Subfield ℂ) (a : Classes H) :
    IsAlgClosed (classField k a) := (classField_isLeast k a).1.2.1

instance classField_countable (k : Subfield ℂ) [Countable k] (a : Classes H) :
    Countable (classField k a) := by
  obtain ⟨x,hx⟩ := minimum_table k a
  rw [hx.classField_eq]
  exact (field_countable k (Set.countable_range _)).to_subtype

theorem classField_le_iff [IsAlgClosed L] (hk : k ≤ L) :
    classField k a ≤ L ↔ Descent.HasForm L a := by
  refine ⟨fun h ↦ ?_,fun hf ↦ (classField_isLeast k a).2 ⟨hk,inferInstance,hf⟩⟩
  obtain ⟨x,hx⟩ := minimum_table k a
  rw [hx.classField_eq] at h
  exact form_of_table hx.mem fun _ hz ↦ h (subset_fieldOf _ _ hz)


theorem base_le_classField (k : Subfield ℂ) (a : Classes H) :
    k ≤ classField k a := (classField_isLeast k a).1.1

theorem classField_form (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm (classField k a) a := (classField_isLeast k a).1.2.2

theorem classField_le_iff_zero [IsAlgClosed L] (hk : k ≤ L) :
    classField k a ≤ L ↔ count L a = 0 := by
  rw [classField_le_iff hk,count_zero,(closed_iff _).mp inferInstance]

theorem Fixes.class_of_form {σ : ℂ ≃+* ℂ} {B : Set ℂ} (h : Fixes L B σ)
    (hf : Descent.HasForm L a) : twistOrder σ H a = a := by
  obtain ⟨C,_,hc,hs⟩ := form_parameters hf L
  have h' : Fixes L C σ := ⟨h.1,fun z hz ↦ h.1 _ (hc hz)⟩
  have he := encodes_rep a
  exact (twist_encodes σ he).unique
    (encodes_iff_tables.mpr (hs σ h' _ (encodes_iff_tables.mp he)))

theorem Fixes.classField_fixed {σ : ℂ ≃+* ℂ} {B : Set ℂ}
    (h : Fixes (classField k a) B σ) : twistOrder σ H a = a :=
  h.class_of_form (classField_form _ _)

end TerminalGeometry.Parameters

end

end ClassField

section SelectedTables

/-!
# A uniformly bounded finite set of tables for each algebra

The same rational coordinate planes work simultaneously in every
Hilbert stratum of a fixed radical dimension. Each selected table is
minimal for every base field.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H} {x : Table H}

def lawSection (d : ℕ) : Multisection (rel d) :=
  (law_invariant (⊥ : Subfield ℂ) d).multisection.some

def normalLocus (d : ℕ) := selected (rel d) (lawSection d).planes

theorem normal_section (k : Subfield ℂ) (d : ℕ) :
    Section k (rel d) Set.univ (normalLocus d) :=
  selected_section (law_invariant k d) _

def selectedTables (a : Classes H) : Set (Table H) :=
  tablesOf a ∩ normalLocus (radicalDim H)

theorem selected_nonempty (a : Classes H) : (selectedTables a).Nonempty :=
  (lawSection _).hits _

theorem selectedTables_finite (a : Classes H) : (selectedTables a).Finite :=
  (normal_section ⊥ _).finite _

theorem selected_bound (a : Classes H) :
    (selectedTables a).ncard ≤ (lawSection (radicalDim H)).bound :=
  (lawSection _).size _

theorem selected_complete : selectedTables a = selectedTables b ↔ a = b := by
  refine ⟨fun h ↦ ?_,congrArg selectedTables⟩
  obtain ⟨z,hz⟩ := selected_nonempty a
  have hu : z ∈ selectedTables b := h ▸ hz
  exact (encodes_iff_tables.mpr hz.1).unique (encodes_iff_tables.mpr hu.1)

theorem selected_minimum (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    MinimumTable k a x := by
  refine ⟨hx.1,fun y hy ↦ ?_⟩
  have hs := (law_invariant k _).over_point y
  rw [rel_table k hy] at hs
  exact coordinates_algebraic hs (normal_section k _).stable
    (selectedTables_finite a) hx

theorem selected_field (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    classField k a = fieldOf k (Set.range x) :=
  (selected_minimum k hx).classField_eq

theorem selected_rank (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    trSize k (Set.range x) = count k a :=
  (selected_minimum k hx).rank

theorem selected_algebraic {L : Subfield ℂ} (hf : Descent.HasForm L a)
    (hx : x ∈ selectedTables a) (i : Tensor H) : IsAlgebraic L (x i) := by
  obtain ⟨B,_,hL,hs⟩ := form_parameters hf ⊥
  have he := coordinates_algebraic hs (normal_section ⊥ _).stable
    (selectedTables_finite a) hx
  have hm : fieldOf ⊥ B ≤ fieldOf L ∅ := fieldOf_le_closed bot_le (hL.trans (base_le L _))
  exact (mem_algebraic_iff L).mp (hm (he (Set.mem_range_self i)))

theorem normal_twist (σ : ℂ ≃+* ℂ) (d : ℕ) {z : LawIndex d → ℂ} (hz : z ∈ normalLocus d) :
    σ ∘ z ∈ normalLocus d := by
  exact (normal_section ⊥ d).stable σ (fixes_prime σ) _ hz

theorem selected_twist (σ : ℂ ≃+* ℂ) (hx : x ∈ selectedTables a) :
    σ ∘ x ∈ selectedTables (twistOrder σ H a) :=
  ⟨encodes_iff_tables.mp (twist_encodes σ (encodes_iff_tables.mpr hx.1)),normal_twist _ _ hx.2⟩

theorem selected_image (σ : ℂ ≃+* ℂ) (a : Classes H) :
    (fun z ↦ σ ∘ z) '' selectedTables a = selectedTables (twistOrder σ H a) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact selected_twist _ hy
  intro hz
  have h := selected_twist σ.symm hz
  rw [show twistOrder σ.symm H (twistOrder σ H a) = a from twistClass_cancel _ _] at h
  exact ⟨_,h,funext fun i ↦ σ.apply_symm_apply _⟩

end TerminalGeometry.Parameters

end

end SelectedTables

section ClassPolynomial

/-!
# A complete polynomial invariant of the isomorphism class

Every radical table selected on the finite rational section contributes
one factor. The product does not distinguish the ordering of those
tables. The two degrees are bounded in terms of the radical dimension.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}

def sample (a : Classes H) := (selectedTables_finite a).toFinset

@[simp] theorem mem_sample {x : Table H} : x ∈ sample a ↔ x ∈ selectedTables a :=
  Set.Finite.mem_toFinset _

def classPolynomial (a : Classes H) : Polynomial (Polynomial ℂ) :=
  Codes.pack (sample a)

theorem classPolynomial_monic (a : Classes H) : (classPolynomial a).Monic :=
  Codes.pack_monic _

theorem classPolynomial_degree (a : Classes H) :
    (classPolynomial a).natDegree = (selectedTables a).ncard := by
  rw [classPolynomial,Codes.pack_degree,Set.ncard_eq_toFinset_card _ (selectedTables_finite a)]
  rfl

theorem degree_bounds (a : Classes H) :
    0 < (classPolynomial a).natDegree ∧
    (classPolynomial a).natDegree ≤ (lawSection (radicalDim H)).bound := by
  rw [classPolynomial_degree]
  exact ⟨(Set.ncard_pos (selectedTables_finite a)).mpr (selected_nonempty a),selected_bound a⟩

theorem entry_degree (a : Classes H) (j : ℕ) :
    ((classPolynomial a).coeff j).natDegree ≤
      (lawSection (radicalDim H)).bound * (radicalDim H)^3 := by
  apply (Codes.inner_degree (sample a) j).trans
  have he : Fintype.card (Tensor H) = (radicalDim H)^3 := by
    simp [Tensor,LawIndex,pow_succ,mul_assoc]
  apply Nat.mul_le_mul
  · rw [← Codes.pack_degree]
    exact (degree_bounds a).2
  rw [he]
  exact Nat.sub_le _ _

theorem classPolynomial_root (a : Classes H) (x : Table H) :
    (classPolynomial a).eval (Codes.vector x) = 0 ↔ x ∈ selectedTables a :=
  (Codes.pack_root _ _).trans mem_sample

theorem classPolynomial_injective : Function.Injective (classPolynomial (H := H)) := by
  intro a b he
  apply selected_complete.mp
  ext x
  rw [← classPolynomial_root,← classPolynomial_root,he]

theorem sample_map (σ : ℂ ≃+* ℂ) (a : Classes H) :
    (sample a).map (Codes.mapVector σ.toRingHom) = sample (twistOrder σ H a) := by
  ext x
  rw [Finset.mem_map,mem_sample,← selected_image]
  simp only [mem_sample]
  rfl

theorem classPolynomial_twist (σ : ℂ ≃+* ℂ) (a : Classes H) :
    classPolynomial (twistOrder σ H a) =
      (classPolynomial a).map (Polynomial.mapRingHom σ.toRingHom) := by
  rw [classPolynomial,classPolynomial,Codes.pack_map,sample_map]

end TerminalGeometry.Parameters

end

end ClassPolynomial

section ClassCode

/-!
# A finite coordinate list for the polynomial invariant
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}

abbrev Box (d : ℕ) :=
  Fin ((lawSection d).bound + 1) × Fin ((lawSection d).bound * d^3 + 1)

/-- The coefficients ordered first by the outer degree. -/
def code (a : Classes H) (i : Box (radicalDim H)) :=
  ((classPolynomial a).coeff i.1.val).coeff i.2.val

theorem code_injective : Function.Injective (code (H := H)) := by
  intro x y h
  apply classPolynomial_injective
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ (lawSection (radicalDim H)).bound
  · apply Polynomial.ext
    intro j
    by_cases hj : j ≤ (lawSection (radicalDim H)).bound * (radicalDim H)^3
    · exact congrFun h (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((entry_degree x i).trans_lt (lt_of_not_ge hj)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((entry_degree y i).trans_lt (lt_of_not_ge hj))]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_bounds x).2.trans_lt (lt_of_not_ge hi)),
    Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_bounds y).2.trans_lt (lt_of_not_ge hi))]

theorem code_twist (σ : ℂ ≃+* ℂ) (a : Classes H) :
    code (twistOrder σ H a) = σ ∘ code a := by
  funext i
  rw [code,classPolynomial_twist,Polynomial.coeff_map]
  exact Polynomial.coeff_map σ.toRingHom _

theorem code_fixed (σ : ℂ ≃+* ℂ) (a : Classes H) :
    twistOrder σ H a = a ↔ ∀ z ∈ Set.range (code a), σ z = z := by
  rw [← code_injective.eq_iff,code_twist]
  exact ⟨fun h _ ⟨i,hi⟩ ↦ hi ▸ congrFun h i,fun h ↦ funext fun i ↦ h _ (Set.mem_range_self i)⟩

end TerminalGeometry.Parameters

end

end ClassCode

section CodeGraph

/-!
# A constructible realization of the set of isomorphism classes

The function on all bilinear laws is convenient for taking images
and inverse images. On the locus with Hilbert function H it takes a
table representing a to the coefficient tuple of a.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}
variable {x : Table H} {S : Set (Classes H)}

abbrev Coordinates (H : HF) := Box (radicalDim H) → ℂ

def tableCode (d : ℕ) : (LawIndex d → ℂ) → Box d → ℂ :=
  Codes.packed (fun x ↦ rel d x ∩ normalLocus d) (normal_section ⊥ d).finite
    (fun p ↦ p.1.val) (fun p ↦ p.2.val)

theorem tableCode_graph (d : ℕ) : ConstructibleMap (tableCode d) :=
  Codes.packed_graph (graph_cut (law_invariant ⊥ d).graph
    (normal_section ⊥ d).constructible) _ _ _

theorem tableCode_eq (hx : Encodes x a) : tableCode _ x = code a := by
  have he : rel _ x ∩ normalLocus _ = selectedTables a := by
    rw [rel_table ⊥ (encodes_iff_tables.mp hx)]
    rfl
  have hf : ((normal_section ⊥ _).finite x).toFinset = sample a := by
    ext y
    rw [Set.Finite.mem_toFinset,mem_sample,he]
  funext i
  rw [tableCode,Codes.packed,hf]
  rfl

theorem tableCode_image (S : Set (Classes H)) :
    tableCode _ '' (lawCoordinates '' Presentation.laws S) = code '' S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,he⟩ := (tables_iff _ _).mp hx
    exact ⟨_,ha,(tableCode_eq he).symm⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,((encodes_rep a).mem_iff S).mpr ha,tableCode_eq (encodes_rep a)⟩

theorem code_constructible_iff :
    ConstructibleSet (code '' S) ↔ Constructible S := by
  constructor
  · intro h
    unfold Constructible
    convert (constructible_X H).inter ((tableCode_graph _).preimage h) using 1
    ext x
    rw [tables_iff]
    constructor
    · rintro ⟨a,ha,he⟩
      refine ⟨?_,a,ha,(tableCode_eq he).symm⟩
      obtain ⟨b,hb,_⟩ := he
      exact ⟨_,b.property,hb⟩
    rintro ⟨⟨b,hb,rfl⟩,a,ha,e⟩
    let u : Locus H := ⟨b,hb⟩
    have hu : ofLaw u = a := code_injective ((tableCode_eq (encodes_law u)).symm.trans e.symm)
    exact ⟨_,hu.symm ▸ ha,encodes_law u⟩
  intro h
  rw [← tableCode_image]
  exact (tableCode_graph _).image h


theorem code_range (H : HF) : ConstructibleSet (Set.range (code (H := H))) := by
  rw [← Set.image_univ,code_constructible_iff]
  exact constructible_classes H

end TerminalGeometry.Parameters

end

end CodeGraph

section CofiniteCoordinate

/-!
# A cofinite coordinate on any infinite constructible family of classes
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli Cardinal
namespace TerminalGeometry.Parameters

variable {ι : Type} [Fintype ι] {H : HF} {S : Set (Classes H)}

theorem cofinite_coordinate {U : Set (ι → ℂ)} (hu : ConstructibleSet U) (hi : U.Infinite) :
    ∃ i : ι, ((fun x ↦ x i) '' U)ᶜ.Finite := by
  have hm : ∃ i : ι, ((fun x ↦ x i) '' U).Infinite := by
    by_contra! he
    apply hi
    have hf (i : ι) : ((fun x ↦ x i) '' U).Finite := not_not.mp (he i)
    exact (Set.Finite.pi' hf).subset fun x hx i ↦ ⟨x,hx,rfl⟩
  obtain ⟨i,h⟩ := hm
  let f (x : ι → ℂ) : Empty ⊕ Unit → ℂ := fun _ ↦ x i
  have hc := hu.image (f := f) (fun _ ↦ PolyOn.coord id _)
  let t : Empty → ℂ := Empty.elim
  have he : lineFiber (f '' U) t = (fun x ↦ x i) '' U := by
    ext z
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,hx,congrFun e (.inr ())⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,by funext j; cases j with
      | inl j => exact j.elim
      | inr j => rfl⟩
  have ht := fiber_dichotomy hc t
  rw [he] at ht
  exact ⟨i,ht.resolve_left h⟩

theorem cofinite_code (hs : Constructible S) (hi : S.Infinite) :
    ∃ i : Box (radicalDim H), ((fun a ↦ code a i) '' S)ᶜ.Finite := by
  obtain ⟨i,he⟩ := cofinite_coordinate (code_constructible_iff.mpr hs)
    (hi.image code_injective.injOn)
  rw [Set.image_image] at he
  exact ⟨i,he⟩


/-- Removing a finite exceptional set still leaves continuum many
values outside any proper subfield, even an uncountable one. -/
theorem many_outside {L : Subfield ℂ} (hl : L ≠ ⊤) {T : Set ℂ} (ht : T.Finite) :
    #ℂ ≤ #↥((L : Set ℂ)ᶜ \ T) := by
  have hn : ∃ z : ℂ, z ∉ L := by
    by_contra! he
    exact hl (top_le_iff.mp (fun z _ ↦ he z))
  obtain ⟨z,hz⟩ := hn
  obtain ⟨e⟩ := complement_equiv hz
  letI := e.infinite_iff.mp inferInstance
  have hi := Set.infinite_coe_iff.mp (inferInstance : Infinite ↥((L : Set ℂ)ᶜ))
  letI := Set.infinite_coe_iff.mpr (hi.diff ht)
  have hm := aleph0_le_mk ↥((L : Set ℂ)ᶜ \ T)
  exact (mk_congr e).le.trans ((le_mk_diff_add_mk _ _).trans_eq
    (add_eq_left hm (ht.countable.le_aleph0.trans hm)))

theorem many_off_field {L : Subfield ℂ} (hl : L ≠ ⊤) (hs : Constructible S)
    (hi : S.Infinite) {P : Classes H → Prop}
    (h : ∀ a ∈ S, (∃ i, code a i ∉ L) → P a) :
    Nonempty (↥{a ∈ S | P a} ≃ ℂ) := by
  obtain ⟨i,hf⟩ := cofinite_code hs hi
  let U := ((L : Set ℂ)ᶜ \ ((fun a ↦ code a i) '' S)ᶜ)
  have he (u : U) : ∃ a ∈ S, code a i = u.val := not_not.mp u.property.2
  choose g hg hge using he
  let f : U → {a ∈ S | P a} := fun u ↦ ⟨g u,hg u,h _ (hg u)
    ⟨i,by rw [hge]; exact u.property.1⟩⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have e : g u = g v := congrArg Subtype.val huv
    exact Subtype.ext ((hge u).symm.trans ((congrArg (fun a ↦ code a i) e).trans (hge v)))
  exact continuum_of_finite_fibres (f := f) (fun a ↦ (Set.finite_singleton a).preimage hinj.injOn)
    (many_outside hl hf) ((mk_set_le _).trans (classes_le_complex H))

theorem distinct_twists (hs : Constructible S) (hi : S.Infinite) {σ τ : ℂ ≃+* ℂ}
    (hσ : σ ≠ τ) :
    Nonempty (↥{a ∈ S | twistOrder σ H a ≠ twistOrder τ H a} ≃ ℂ) := by
  let L := σ.toRingHom.eqLocusField τ.toRingHom
  have hl : L ≠ ⊤ := by
    intro he
    apply hσ
    apply RingEquiv.ext
    intro z
    exact (show z ∈ L from he.symm ▸ Subfield.mem_top z)
  apply many_off_field hl hs hi
  rintro a _ ⟨i,h⟩ ha
  have e := congrArg code ha
  rw [code_twist,code_twist] at e
  exact h (congrFun e i)

theorem moved_continuum (hs : Constructible S) (hi : S.Infinite) {σ : ℂ ≃+* ℂ}
    (hσ : σ ≠ RingEquiv.refl ℂ) :
    Nonempty (↥{a ∈ S | twistOrder σ H a ≠ a} ≃ ℂ) := by
  have he (a : Classes H) : twistOrder (RingEquiv.refl ℂ) H a = a :=
    (code_fixed _ a).mpr fun _ _ ↦ rfl
  simpa only [he] using distinct_twists hs hi hσ

theorem twist_injective (H : HF) [Infinite (Classes H)] :
    Function.Injective (fun σ ↦ twistOrder σ H) := by
  intro σ τ he
  by_contra hn
  obtain ⟨e⟩ := distinct_twists (constructible_classes H) Set.infinite_univ hn
  exact (e.symm 0).property.2 (DFunLike.congr_fun he _)

end TerminalGeometry.Parameters

end

end CofiniteCoordinate

section ModuliField

/-!
# Field of moduli of an unmarked local algebra

The finite polynomial invariant generates exactly the fixed field of
the stabilizer. This characterization removes all choices of planes
and orderings from the resulting field.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}
variable {k L : Subfield ℂ} {σ : ℂ ≃+* ℂ} {z : ℂ}

def moduliField (k : Subfield ℂ) (a : Classes H) :=
  (IntermediateField.adjoin k (Set.range (code a))).toSubfield

theorem base_le_moduliField (k : Subfield ℂ) (a : Classes H) : k ≤ moduliField k a :=
  IntermediateField.adjoin_contains_field_as_subfield _ k

theorem code_mem (k : Subfield ℂ) (a : Classes H) : Set.range (code a) ⊆ moduliField k a :=
  IntermediateField.subset_adjoin k _

theorem fixes_moduliField :
    Fixes (moduliField k a) ∅ σ ↔ Fixes k ∅ σ ∧ twistOrder σ H a = a := by
  rw [moduliField,fixes_adjoin_iff,code_fixed]
  exact ⟨fun h ↦ ⟨h.mono (Set.empty_subset _),h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem mem_moduliField :
    z ∈ moduliField k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → σ z = z := by
  rw [← fixed_iff_mem]
  simp_rw [fixes_moduliField,and_imp]

theorem moduliField_le_of_form (hk : k ≤ L) (hf : Descent.HasForm L a) :
    moduliField k a ≤ L := by
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  exact mem_moduliField.mp hz σ ⟨fun z hz ↦ hσ.1 _ (hk hz),hσ.2⟩ (hσ.class_of_form hf)

theorem moduliField_le_classField (k : Subfield ℂ) (a : Classes H) :
    moduliField k a ≤ classField k a :=
  le_sInf fun _ h ↦ moduliField_le_of_form h.1 h.2.2

variable {G : HF}

theorem moduliField_of_equivariant {f : Classes H → Classes G}
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (a : Classes H) : moduliField k (f a) ≤ moduliField k a := by
  intro z hz
  refine mem_moduliField.mpr fun σ hσ ha ↦ mem_moduliField.mp hz σ hσ ?_
  rw [← h σ hσ,ha]

theorem moduliField_of_injective {f : Classes H → Classes G} (hf : Function.Injective f)
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (a : Classes H) : moduliField k (f a) = moduliField k a := by
  refine le_antisymm (moduliField_of_equivariant h a) fun z hz ↦ ?_
  refine mem_moduliField.mpr fun σ hσ ha ↦ mem_moduliField.mp hz σ hσ (hf ?_)
  rw [h σ hσ,ha]

end TerminalGeometry.Parameters

end

end ModuliField

section BoundedDescent

/-!
# Uniformly bounded fields of definition over the field of moduli

The field of one selected table need not be generated by a
distinguished table. Every selected table gives the same bound.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}
variable {k L : Subfield ℂ} {x : Table H}

theorem selected_conjugates (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    conjugates (moduliField k a) x ⊆ selectedTables a := by
  rintro _ ⟨σ,hσ,rfl⟩
  have h := selected_twist σ hx
  rwa [(fixes_moduliField.mp hσ).2] at h

theorem selected_extension (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    let M := moduliField k a
    let E := IntermediateField.adjoin M (Set.range x)
    FiniteDimensional M E ∧ Descent.HasForm E a ∧
      Module.finrank M E = (conjugates M x).ncard ∧
      Module.finrank M E ≤ (selectedTables a).ncard := by
  have hs := selected_conjugates k hx
  have hf := (selectedTables_finite a).subset hs
  exact ⟨conjugates_finite_extension hf,
    form_of_table hx.1 (IntermediateField.subset_adjoin _ _),conjugates_degree hf,
    (conjugates_degree hf).trans_le (Set.ncard_le_ncard hs (selectedTables_finite a))⟩

theorem bounded_descent (k : Subfield ℂ) (a : Classes H) :
    ∃ E : IntermediateField (moduliField k a) ℂ, FiniteDimensional (moduliField k a) E ∧
      Descent.HasForm E a ∧ Module.finrank (moduliField k a) E ≤ (lawSection (radicalDim H)).bound := by
  obtain ⟨x,hx⟩ := selected_nonempty a
  obtain ⟨hf,he,_,hb⟩ := selected_extension k hx
  exact ⟨_,hf,he,hb.trans (selected_bound a)⟩


theorem selected_over_closure (k : Subfield ℂ) (hx : x ∈ selectedTables a) :
    Set.range x ⊆ fieldOf k (Set.range (code a)) := by
  rintro _ ⟨i,rfl⟩
  apply algebraic_of_finite ((selectedTables_finite a).image (fun y ↦ y i))
  intro σ hσ
  exact ⟨σ ∘ x,selected_conjugates k hx ⟨σ,fixes_adjoin_iff.mpr hσ,rfl⟩,rfl⟩

theorem moduli_closure_form (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm (fieldOf k (Set.range (code a))) a := by
  obtain ⟨x,hx⟩ := selected_nonempty a
  exact form_of_table hx.1 (selected_over_closure k hx)

theorem classField_code (k : Subfield ℂ) (a : Classes H) :
    classField k a = fieldOf k (Set.range (code a)) := by
  refine le_antisymm (sInf_le ⟨base_le _ _,inferInstance,moduli_closure_form _ _⟩) ?_
  refine le_sInf fun L h ↦ ?_
  letI := h.2.1
  exact fieldOf_le_closed h.1 ((code_mem k a).trans (moduliField_le_of_form h.1 h.2.2))

theorem code_rank (k : Subfield ℂ) (a : Classes H) :
    trSize k (Set.range (code a)) = count k a := by
  obtain ⟨B,hB,hb,hf⟩ := realizes k a
  obtain ⟨x,hx⟩ := selected_nonempty a
  have he := moduliField_le_of_form (base_le k B) hf
  refine le_antisymm ?_ ((count_le_table k hx.1).trans ?_)
  · exact (trSize_le_of_subset k hB ((code_mem k a).trans he)).trans ((trSize_le k hB).trans hb)
  exact trSize_le_of_subset k (Set.finite_range _) (selected_over_closure k hx)


theorem class_fixed_iff :
    (∀ σ, Fixes L ∅ σ → twistOrder σ H a = a) ↔ Set.range (code a) ⊆ L := by
  constructor
  · exact fun h z hz ↦ fixed_iff_mem.mp fun σ hσ ↦ (code_fixed σ a).mp (h σ hσ) z hz
  exact fun h σ hσ ↦ (code_fixed σ a).mpr fun z hz ↦ hσ.1 _ (h hz)

theorem form_iff_code [IsAlgClosed L] :
    Descent.HasForm L a ↔ Set.range (code a) ⊆ L := by
  refine ⟨fun h ↦ class_fixed_iff.mp fun _ hσ ↦ hσ.class_of_form h,fun h ↦ ?_⟩
  obtain ⟨x,hx⟩ := selected_nonempty a
  exact form_of_table hx.1 ((selected_over_closure L hx).trans (fieldOf_le_closed le_rfl h))

theorem form_iff_fixed [IsAlgClosed L] :
    Descent.HasForm L a ↔ ∀ σ, Fixes L ∅ σ → twistOrder σ H a = a :=
  form_iff_code.trans class_fixed_iff.symm


theorem fieldOf_adjoin (k : Subfield ℂ) (B : Set ℂ) :
    fieldOf (IntermediateField.adjoin k B).toSubfield ∅ = fieldOf k B := by
  ext z
  rw [mem_algebraic_iff,mem_field_iff]
  rfl

theorem classField_moduliField (k : Subfield ℂ) (a : Classes H) :
    classField k a = fieldOf (moduliField k a) ∅ :=
  (classField_code k a).trans (fieldOf_adjoin _ _).symm

end TerminalGeometry.Parameters

end

end BoundedDescent

section ClassConjugates

/-!
# Conjugates of an isomorphism class over an arbitrary subfield

A finite orbit has degree exactly the degree of the field of moduli.
Rank zero detects finiteness. Positive rank gives continuum many
conjugates with no size assumption on the base.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}
variable {k L : Subfield ℂ}

abbrev moduliExtension (k : Subfield ℂ) (a : Classes H) :=
  IntermediateField.adjoin k (Set.range (code a))

def classOrbit (k : Subfield ℂ) (a : Classes H) :=
  {b | ∃ σ, Fixes k ∅ σ ∧ twistOrder σ H a = b}

theorem code_classOrbit (k : Subfield ℂ) (a : Classes H) :
    code '' classOrbit k a = conjugates k (code a) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,(code_twist _ _).symm⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact ⟨_,⟨σ,hσ,rfl⟩,code_twist _ _⟩

theorem classOrbit_degree (h : (classOrbit k a).Finite) :
    FiniteDimensional k (moduliExtension k a) ∧
      Module.finrank k (moduliExtension k a) = (classOrbit k a).ncard := by
  have he := h.image code
  rw [code_classOrbit] at he
  refine ⟨conjugates_finite_extension he,?_⟩
  rw [conjugates_degree he,← code_classOrbit,Set.ncard_image_of_injective _ code_injective]

theorem classOrbit_finite_iff :
    (classOrbit k a).Finite ↔ count k a = 0 := by
  rw [count_zero,form_iff_code]
  constructor
  · intro h
    have hs := h.image code
    rw [code_classOrbit] at hs
    rintro _ ⟨i,rfl⟩
    apply algebraic_of_finite (hs.image (fun y ↦ y i))
    exact fun σ hσ ↦ ⟨σ ∘ code a,⟨σ,hσ,rfl⟩,rfl⟩
  intro h
  apply Set.Finite.of_finite_image _ code_injective.injOn
  rw [code_classOrbit,conjugates_finite_iff]
  exact IntermediateField.finiteDimensional_adjoin fun _ hz ↦
    ((mem_algebraic_iff k).mp (h hz)).isIntegral


theorem classOrbit_continuum (h : 0 < count k a) : Nonempty (classOrbit k a ≃ ℂ) := by
  have hn : ¬ Set.range (code a) ⊆ fieldOf k ∅ :=
    fun he ↦ h.ne' ((count_zero k a).mpr (form_iff_code.mpr he))
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp hn
  obtain ⟨e⟩ := complement_equiv hi
  choose g hg he using fun z : ℂ ↦ conjugate_transcendentals hi (e z).property
  let f : ℂ → classOrbit k a := fun z ↦ ⟨_,g z,hg z,rfl⟩
  have hv (z) : code (f z).val i = (e z).val :=
    (congrFun (code_twist _ _) i).trans (he z)
  have hf : Function.Injective f := by
    intro z w hzw
    apply e.injective
    apply Subtype.ext
    rw [← hv,← hv,hzw]
  exact continuum_of_finite_fibres (f := f) (fun y ↦ (Set.finite_singleton y).preimage hf.injOn)
    le_rfl ((Cardinal.mk_set_le _).trans (classes_le_complex H))

theorem moduliField_le_iff (hk : k ≤ L) :
    moduliField k a ≤ L ↔ Set.range (code a) ⊆ L := by
  refine ⟨fun h ↦ (code_mem _ _).trans h,fun h ↦ ?_⟩
  apply IntermediateField.adjoin_le_subfield _ _ _ h
  rintro _ ⟨x,rfl⟩
  exact hk x.property

theorem moduliField_base (h : k ≤ L) (a : Classes H) :
    moduliField L a = L ⊔ moduliField k a := by
  apply le_antisymm
  · exact (moduliField_le_iff le_sup_left).mpr ((code_mem k a).trans
      (show moduliField k a ≤ L ⊔ moduliField k a from le_sup_right))
  exact sup_le (base_le_moduliField L a)
    ((moduliField_le_iff (h.trans (base_le_moduliField L a))).mpr (code_mem _ _))


variable {G : HF} {c : Classes G}

theorem mem_relativeOrbit :
    b ∈ classOrbit (moduliField k c) a ↔
      ∃ σ, Fixes k ∅ σ ∧ twistOrder σ G c = c ∧ twistOrder σ H a = b := by
  simp only [classOrbit,Set.mem_setOf_eq,fixes_moduliField,and_assoc]

theorem relativeOrbit_finite_iff :
    (classOrbit (moduliField k c) a).Finite ↔ classField k a ≤ classField k c := by
  rw [classOrbit_finite_iff,count_zero,form_iff_code,← classField_moduliField]
  rw [classField_code k a,classField_code k c]
  exact ⟨fieldOf_le,fun h ↦ (subset_fieldOf _ _).trans h⟩

theorem relativeOrbit_continuum (h : ¬ classField k a ≤ classField k c) :
    Nonempty (classOrbit (moduliField k c) a ≃ ℂ) := by
  apply classOrbit_continuum
  exact Nat.pos_of_ne_zero fun he ↦ h (relativeOrbit_finite_iff.mp (classOrbit_finite_iff.mpr he))

end TerminalGeometry.Parameters

end

end ClassConjugates

section JointParameters

/-!
# The number of parameters of a pair of classes

The two Hilbert functions need not agree. Both entries may be
minimized independently, including after enlarging the base.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {k L : Subfield ℂ} {H G : HF} {a : Classes H} {b : Classes G}
  {x : Table H} {y : Table G}

theorem MinimumTable.extend (hx : MinimumTable k a x) (h : k ≤ L) :
    MinimumTable L a x := by
  refine ⟨hx.mem,fun z hz ↦ ?_⟩
  rw [fieldOf_over h]
  exact fun _ hu ↦ fieldOf_mono k Set.subset_union_right (hx.small z hz hu)

theorem classField_mono (h : k ≤ L) (a : Classes H) :
    classField k a ≤ classField L a :=
  (classField_le_iff (h.trans (base_le_classField L a))).mpr (classField_form L a)

theorem MinimumTable.joint (hx : MinimumTable k a x) (hy : MinimumTable k b y) :
    count k a + count (classField k a) b = trSize k (Set.range x ∪ Set.range y) := by
  have he := (hy.extend (base_le_classField k a)).rank
  rw [← he,← hx.rank,hx.classField_eq,trSize_tower k (Set.finite_range x) (Set.finite_range y)]

theorem joint_comm (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    count k a + count (classField k a) b = count k b + count (classField k b) a := by
  obtain ⟨x,hx⟩ := minimum_table k a
  obtain ⟨y,hy⟩ := minimum_table k b
  rw [hx.joint hy,hy.joint hx,Set.union_comm]

theorem joint_isLeast (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    IsLeast {m | ∃ x ∈ tablesOf a, ∃ y ∈ tablesOf b, trSize k (Set.range x ∪ Set.range y) = m}
      (count k a + count (classField k a) b) := by
  obtain ⟨x,hx⟩ := minimum_table k a
  obtain ⟨y,hy⟩ := minimum_table k b
  rw [hx.joint hy]
  refine ⟨⟨x,hx.mem,y,hy.mem,rfl⟩,?_⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  apply (hy.rank_le hv (Set.finite_range x)).trans
  rw [Set.union_comm,Set.union_comm (Set.range u)]
  exact hx.rank_le hu (Set.finite_range v)

theorem count_le_joint (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    count k b ≤ count k a + count (classField k a) b := by
  rw [joint_comm]
  exact Nat.le_add_right _ _

theorem relative_zero_iff (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    count (classField k a) b = 0 ↔ classField k b ≤ classField k a :=
  (classField_le_iff_zero (base_le_classField k a)).symm

end TerminalGeometry.Parameters

end

end JointParameters

section MovingClasses

/-!
# Moving a class while fixing given parameters

One transcendental coefficient of the class polynomial gives continuum many
distinct class conjugates. All keep the orbit dimension and parameter
count. No constructibility assumption on a set containing them is needed.
-/

noncomputable section
open HilbertModality Cardinal TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H K : HF} {a : Classes H} {b : Classes K} {S : Set (Classes K)}
  {k : Subfield ℂ} {B : Set ℂ} {σ : ℂ ≃+* ℂ}

theorem Fixes.count_eq (h : Fixes k B σ) (a : Classes H) :
    count k (twistOrder σ H a) = count k a := by
  rw [← code_rank,code_twist,h.point,code_rank]

theorem many_of_moving (hb : ¬ Descent.HasForm (fieldOf k B) b)
    (hs : ∀ σ, Fixes k B σ → twistOrder σ K b ∈ S) : Nonempty (S ≃ ℂ) := by
  let L := (IntermediateField.adjoin k B).toSubfield
  have hp : 0 < count L b := by
    refine Nat.pos_of_ne_zero fun he ↦ hb ?_
    rw [← fieldOf_adjoin]
    exact (count_zero L b).mp he
  obtain ⟨e⟩ := classOrbit_continuum hp
  have hi : classOrbit L b ⊆ S := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact hs σ (fixes_adjoin_iff.mp hσ)
  let f := Set.inclusion hi ∘ e.symm
  have hf : Function.Injective f := (Set.inclusion_injective hi).comp e.symm.injective
  exact continuum_of_finite_fibres (f := f) (fun y ↦ (Set.finite_singleton y).preimage hf.injOn)
    le_rfl ((mk_set_le _).trans (classes_le_complex K))

theorem moving_over_field (h : ¬ classField k b ≤ classField k a)
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → twistOrder σ K b ∈ S) :
    Nonempty (S ≃ ℂ) := by
  apply many_of_moving (k := k) (B := Set.range (code a)) (b := b)
  · rw [← classField_code,← classField_le_iff (base_le_classField k a)]
    exact h
  exact fun σ hσ ↦ hs σ (hσ.mono (Set.empty_subset _)) ((code_fixed σ a).mpr hσ.2)

theorem moving_over_class (h : count k a < count k b)
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → twistOrder σ K b ∈ S) :
    Nonempty (S ≃ ℂ) := by
  refine moving_over_field (fun he ↦ h.not_ge ?_) hs
  simpa only [(relative_zero_iff k a b).mpr he,add_zero] using count_le_joint k a b

/-- The moving vertex has continuum many conjugates over the fixed one,
even if we require both the dimension and the parameter count. -/
theorem copies (h : count k a < count k b) :
    Nonempty ({c : Classes K // orbitDimension c = orbitDimension b ∧
      count k c = count k b ∧ ∃ σ, Fixes k ∅ σ ∧ twistOrder σ H a = a ∧ twistOrder σ K b = c} ≃ ℂ) :=
  moving_over_class h fun σ hσ ha ↦ ⟨hσ.dimension b,hσ.count_eq b,σ,hσ,ha,rfl⟩

end TerminalGeometry.Parameters

end

end MovingClasses

section Neighbours

/-!
# Neighbours and extrema in arbitrary constructible families of classes
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Moduli

variable {H : HF} {S : Set (Classes H)}

abbrev Sources (b : Classes H) := {a // Arrow a b}

theorem Constructible.dichotomy (hs : Constructible S) : S.Finite ∨ Nonempty (S ≃ ℂ) :=
  or_iff_not_imp_left.mpr hs.continuum

theorem Constructible.finite_iff_countable (hs : Constructible S) :
    S.Finite ↔ S.Countable := by
  refine ⟨Set.Finite.countable,fun hc ↦ ?_⟩
  by_contra hi
  obtain ⟨e⟩ := hs.continuum hi
  letI := Set.countable_coe_iff.mpr hc
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact not_countable (Countable.of_equiv _ e)

theorem sources_continuum (b : Classes H) [Infinite (Sources b)] :
    Nonempty (Sources b ≃ ℂ) :=
  (constructible_sources b).continuum (Set.infinite_coe_iff.mp (inferInstanceAs (Infinite (Sources b))))

theorem neighbours (a : Classes H) :
    (Finite (Sources a) ∨ Nonempty (Sources a ≃ ℂ)) ∧
    (Finite (Targets a) ∨ Nonempty (Targets a ≃ ℂ)) :=
  ⟨(constructible_sources a).dichotomy.imp_left Set.Finite.to_subtype,
   (constructible_targets a).dichotomy.imp_left Set.Finite.to_subtype⟩

def minima (S : Set (Classes H)) := {a | Minimal (· ∈ S) a}

theorem Constructible.minima (hs : Constructible S) : Constructible (Moduli.minima S) := by
  convert hs.diff ((strict_specialization_graph H).preimage hs) using 1
  ext x
  simp only [Moduli.minima,Set.mem_setOf_eq,Set.mem_diff,minimal_iff_forall_lt,
    not_exists,not_and]
  exact and_congr_right fun _ ↦ ⟨fun h y hy hl ↦ h hl hy,fun h y hl hy ↦ h y hy hl⟩

theorem Constructible.maxima (hs : Constructible S) : Constructible (Moduli.maxima S) := by
  convert hs.diff ((strict_specialization_graph H).flip.preimage hs) using 1
  ext x
  simp only [Moduli.maxima,Set.mem_setOf_eq,Set.mem_diff,maximal_iff_forall_gt,
    not_exists,not_and]
  exact and_congr_right fun _ ↦ ⟨fun h y hy hl ↦ h hl hy,fun h y hl hy ↦ h y hy hl⟩

/-- The two directions of the order and of the Hasse diagram, after
restriction to any constructible vertex set. -/
theorem Constructible.neighbours (hs : Constructible S) (a : Classes H) :
    Constructible (S ∩ Set.Iic a) ∧ Constructible (S ∩ Set.Ici a) ∧
    Constructible {x ∈ S | Arrow a x} ∧ Constructible {x ∈ S | Arrow x a} :=
  ⟨hs.inter ((specialization_graph H).section_right a),
    hs.inter (constructible_generizations a),
    hs.inter (constructible_targets a), hs.inter (constructible_sources a)⟩

end TerminalGeometry.Moduli

end

end Neighbours

section FiniteFields

/-!
# Recovering finiteness from fields of definition

A finite invariant set in an unmarked quotient is defined over
the algebraic closure of the base. On constructible sets the converse
holds when the algebraic closure is a proper subfield. This includes
fibres of relations across different Hilbert functions.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {H G : HF} {a : Classes H}
  {b : Classes G} {S : Set (Classes G)}

theorem FixedFamily.zero_of_finite (h : FixedFamily k ∅ S) (hf : S.Finite) (hb : b ∈ S) :
    count k b = 0 := by
  apply classOrbit_finite_iff.mp
  refine hf.subset ?_
  rintro _ ⟨σ,hσ,rfl⟩
  exact h σ hσ b hb

theorem fieldOf_ne_top_iff {B : Set ℂ} (hB : B.Finite) :
    fieldOf k B ≠ ⊤ ↔ Available k (trSize k B + 1) := by
  rw [available_succ_iff hB]
  exact ⟨fun h ↦ by
    by_contra! he
    exact h (top_le_iff.mp fun z _ ↦ he z),
    fun ⟨z,hz⟩ he ↦ hz (he.symm ▸ Subfield.mem_top z)⟩

theorem classField_ne_top_iff (k : Subfield ℂ) (a : Classes H) :
    classField k a ≠ ⊤ ↔ Available k (count k a + 1) := by
  rw [classField_code,fieldOf_ne_top_iff (Set.finite_range _),code_rank]

theorem FixedFamily.finite_iff_of_available (h : FixedFamily k ∅ S) (hc : Constructible S)
    (hk : Available k 1) :
    S.Finite ↔ ∀ b ∈ S, count k b = 0 := by
  refine ⟨fun hf _ hb ↦ h.zero_of_finite hf hb,fun ha ↦ ?_⟩
  have hl : fieldOf k ∅ ≠ ⊤ := (fieldOf_ne_top_iff Set.finite_empty).mpr (by simpa using hk)
  by_contra hi
  obtain ⟨e⟩ := many_off_field hl hc hi (P := fun _ ↦ False) (by
    rintro b hb ⟨i,hn⟩
    exact hn (form_iff_code.mp ((count_zero k b).mp (ha b hb)) (Set.mem_range_self i)))
  exact (e.symm 0).property.2

theorem FixedFamily.finite_iff [Countable k] (h : FixedFamily k ∅ S) (hc : Constructible S) :
    S.Finite ↔ ∀ b ∈ S, count k b = 0 :=
  h.finite_iff_of_available hc (available_countable k 1)

theorem FixedFamily.over_class
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ b ∈ S, twistOrder σ G b ∈ S) :
    FixedFamily (classField k a) ∅ S :=
  fun σ hσ ↦ hs σ ⟨fun _ hz ↦ hσ.1 _ (base_le_classField k a hz),hσ.2⟩
    hσ.classField_fixed

theorem finite_fibre_iff_of_ne_top (ha : classField k a ≠ ⊤)
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ b ∈ S, twistOrder σ G b ∈ S)
    (hc : Constructible S) :
    S.Finite ↔ ∀ b ∈ S, classField k b ≤ classField k a := by
  have hav : Available (classField k a) 1 := by
    have he : fieldOf (classField k a) ∅ ≠ ⊤ := by
      rwa [(closed_iff _).mp inferInstance]
    simpa using (fieldOf_ne_top_iff Set.finite_empty).mp he
  rw [(FixedFamily.over_class hs).finite_iff_of_available hc hav]
  exact forall_congr' fun b ↦ forall_congr' fun _ ↦ relative_zero_iff k a b

theorem finite_fibre_iff [Countable k]
    (hs : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ b ∈ S, twistOrder σ G b ∈ S)
    (hc : Constructible S) :
    S.Finite ↔ ∀ b ∈ S, classField k b ≤ classField k a :=
  finite_fibre_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _)) hs hc

theorem field_of_equivariant {f : Classes H → Classes G}
    (h : ∀ σ, Fixes k ∅ σ → ∀ c, f (twistOrder σ H c) = twistOrder σ G (f c))
    (a : Classes H) : classField k (f a) ≤ classField k a := by
  rw [classField_moduliField _ (f a)]
  exact fieldOf_le_closed
    ((moduliField_of_equivariant h a).trans (moduliField_le_classField k a))
    (Set.empty_subset _)

theorem count_mono_of_field (h : classField k b ≤ classField k a) :
    count k b ≤ count k a := by
  simpa only [(relative_zero_iff k a b).mpr h,add_zero] using count_le_joint k a b

theorem count_eq_of_field (h : classField k a = classField k b) : count k a = count k b :=
  le_antisymm (count_mono_of_field h.le) (count_mono_of_field h.ge)

theorem field_eq_of_equivalence (f : Classes H ≃ Classes G)
    (h : ∀ σ, Fixes k ∅ σ → ∀ c, f (twistOrder σ H c) = twistOrder σ G (f c))
    (a : Classes H) : classField k (f a) = classField k a := by
  rw [classField_moduliField,classField_moduliField,moduliField_of_injective f.injective h a]

theorem field_of_finite_targets (k : Subfield ℂ) {b : Classes H} (hab : Arrow a b)
    [Finite (Targets a)] : classField k b ≤ classField k a := by
  apply relativeOrbit_finite_iff.mp
  refine (Set.finite_coe_iff.mp (inferInstance : Finite (Targets a))).subset ?_
  intro c hc
  obtain ⟨σ,_,ha,rfl⟩ := mem_relativeOrbit.mp hc
  have he := (twist_arrow σ a b).mpr hab
  rwa [ha] at he

theorem field_of_finite_sources (k : Subfield ℂ) {b : Classes H} (hab : Arrow a b)
    [Finite (Sources b)] : classField k a ≤ classField k b := by
  apply relativeOrbit_finite_iff.mp
  refine (Set.finite_coe_iff.mp (inferInstance : Finite (Sources b))).subset ?_
  intro c hc
  obtain ⟨σ,_,hb,rfl⟩ := mem_relativeOrbit.mp hc
  have he := (twist_arrow σ a b).mpr hab
  rwa [hb] at he

theorem finite_targets_iff_of_ne_top (ha : classField k a ≠ ⊤) :
    Finite (Targets a) ↔ ∀ b, Arrow a b → classField k b ≤ classField k a := by
  refine Set.finite_coe_iff.trans (finite_fibre_iff_of_ne_top ha ?_ (constructible_targets a))
  intro σ _ ha b hb
  have := (twist_arrow σ a b).mpr hb
  rwa [ha] at this

theorem finite_sources_iff_of_ne_top (ha : classField k a ≠ ⊤) :
    Finite (Sources a) ↔ ∀ b, Arrow b a → classField k b ≤ classField k a := by
  refine Set.finite_coe_iff.trans (finite_fibre_iff_of_ne_top ha ?_ (constructible_sources a))
  intro σ _ ha b hb
  have := (twist_arrow σ b a).mpr hb
  rwa [ha] at this

theorem finite_targets_iff (k : Subfield ℂ) [Countable k] (a : Classes H) :
    Finite (Targets a) ↔ ∀ b, Arrow a b → classField k b ≤ classField k a :=
  finite_targets_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _))

theorem finite_sources_iff (k : Subfield ℂ) [Countable k] (a : Classes H) :
    Finite (Sources a) ↔ ∀ b, Arrow b a → classField k b ≤ classField k a :=
  finite_sources_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _))

theorem field_eq_of_finite_sides (k : Subfield ℂ) {b : Classes H}
    (hab : Arrow a b) [Finite (Targets a)] [Finite (Sources b)] :
    classField k a = classField k b :=
  le_antisymm (field_of_finite_sources k hab) (field_of_finite_targets k hab)

end TerminalGeometry.Parameters

end

end FiniteFields

section CodeDimension

/-!
# Modality as the dimension of a constructible set of coefficient tuples
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}
variable {k : Subfield ℂ} {B : Set ℂ} {S : Set (Classes H)}

theorem FixedFamily.code_stable (h : FixedFamily k B S) : Stable k B (code '' S) := by
  rintro σ hσ _ ⟨a,ha,rfl⟩
  exact ⟨_,h σ hσ a ha,code_twist _ _⟩

theorem fixed_stratum (k : Subfield ℂ) (H : HF) (j : ℕ) :
    FixedFamily k ∅ (Moduli.stratum H j) :=
  fun _ hσ a ha ↦ (hσ.dimension a).trans ha

theorem FixedFamily.code_dimension_iff (h : FixedFamily k ∅ S)
    (hs : Constructible S) (r : ℕ) :
    natDim r ≤ affineDim (code '' S) ∧ Available k r ↔ ∃ a ∈ S, count k a = r := by
  rw [h.code_stable.dimension_iff (code_constructible_iff.mpr hs)]
  simp only [Set.exists_mem_image,code_rank]

theorem FixedFamily.code_dimension [Countable k] (h : FixedFamily k ∅ S)
    (hs : Constructible S) (r : ℕ) :
    natDim r ≤ affineDim (code '' S) ↔ ∃ a ∈ S, count k a = r := by
  rw [← h.code_dimension_iff hs, and_iff_left (available_countable k _)]

theorem code_stratum_iff (H : HF) (j r : ℕ) :
    natDim r ≤ affineDim (code '' Moduli.stratum H j) ↔
      natDim (j+r) ≤ lawDim (Xstratum H j) := by
  letI := prime_countable
  rw [(fixed_stratum ⊥ H j).code_dimension (constructible_stratum _ _),stratum_spectrum ⊥]

theorem code_modality (H : HF) (r : ℕ) :
    natDim r ≤ affineDim (Set.range (code (H := H))) ↔ ModalityAtLeast H r := by
  letI := prime_countable
  have hs : FixedFamily ⊥ ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial
  rw [← Set.image_univ,hs.code_dimension (constructible_classes H),modality_iff ⊥]
  simp

theorem code_modality_exact (H : HF) (r : ℕ) :
    affineDim (Set.range (code (H := H))) = natDim r ↔ ModalityExactly H r := by
  rw [ModalityExactly,← code_modality,← code_modality]
  constructor
  · intro he
    rw [he,natDim_le_natDim,natDim_le_natDim]
    omega
  rintro ⟨hl,hu⟩
  obtain ⟨d,hd⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim hl)
  rw [hd,natDim_le_natDim] at hl hu
  exact hd.trans (congrArg natDim (by omega))

/-- Strata attain every count permitted by their dimension and by the base. -/
theorem stratum_over (k : Subfield ℂ) (H : HF) (j r : ℕ) :
    natDim (j+r) ≤ lawDim (Xstratum H j) ∧ Available k r ↔
      ∃ a ∈ Moduli.stratum H j, count k a = r := by
  rw [← code_stratum_iff,(fixed_stratum k H j).code_dimension_iff (constructible_stratum _ _)]

theorem modality_over (k : Subfield ℂ) (H : HF) (r : ℕ) :
    ModalityAtLeast H r ∧ Available k r ↔ ∃ a : Classes H, count k a = r := by
  have hs : FixedFamily k ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial
  rw [← code_modality,← Set.image_univ,hs.code_dimension_iff (constructible_classes H)]
  simp

theorem atMost_of_available {r : ℕ} (hav : Available k (r+1)) (H : HF) :
    ModalityAtMost H r ↔ ∀ a : Classes H, Uses k a r := by
  simp only [← count_le_iff]
  constructor
  · intro h a
    by_contra! hn
    have hm : ModalityAtLeast H (count k a) :=
      ((modality_over k H _).mpr ⟨a,rfl⟩).1
    exact h (modalityAtLeast_mono hn hm)
  intro h hr
  obtain ⟨a,ha⟩ := (modality_over k H (r+1)).mp ⟨hr,hav⟩
  exact (Nat.not_succ_le_self r) (ha.ge.trans (h a))

theorem exactly_of_available {r : ℕ} (hav : Available k (r+1)) (H : HF) :
    ModalityExactly H r ↔ IsGreatest (Set.range (count (H := H) k)) r := by
  have he : ModalityAtLeast H r ↔ ∃ a : Classes H, count k a = r := by
    rw [← modality_over k, and_iff_left (hav.mono (Nat.le_succ _))]
  rw [ModalityExactly,he,← ModalityAtMost,atMost_of_available hav]
  simp only [← count_le_iff,IsGreatest,Set.mem_range,mem_upperBounds,forall_exists_index,
    forall_apply_eq_imp_iff]

end TerminalGeometry.Parameters

end

end CodeDimension

section CompareByFields

/-!
# Comparing modality by field automorphisms

An equivariant relation with finite fibres over the target transfers
lower bounds on modality within the ambient transcendence degree.
There are no hypotheses on orbit
dimension, continuity or constructibility of the correspondence.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {k : Subfield ℂ} {H G : HF}
  {R : Classes H → Classes G → Prop} {a : Classes H} {b : Classes G}

def InvariantRelation (k : Subfield ℂ) (R : Classes H → Classes G → Prop) : Prop :=
  ∀ σ, Fixes k ∅ σ → ∀ a b, R a b → R (twistOrder σ H a) (twistOrder σ G b)

theorem InvariantRelation.fixed_fibre (h : InvariantRelation k R) (b : Classes G) :
    FixedFamily (classField k b) ∅ {a | R a b} := by
  apply FixedFamily.over_class (k := k) (a := b)
  intro σ hσ hb c hc
  have he := h σ hσ c b hc
  rwa [hb] at he

theorem InvariantRelation.field_le (h : InvariantRelation k R)
    (hf : {a | R a b}.Finite) (hab : R a b) : classField k a ≤ classField k b :=
  (relative_zero_iff k b a).mp ((h.fixed_fibre b).zero_of_finite hf hab)

theorem InvariantRelation.modality_of_available (h : InvariantRelation k R)
    (hs : ∀ a, ∃ b, R a b) (hf : ∀ b, {a | R a b}.Finite) {r : ℕ}
    (hav : Available k r) (hr : ModalityAtLeast H r) : ModalityAtLeast G r := by
  obtain ⟨a,rfl⟩ := (modality_over k H r).mp ⟨hr,hav⟩
  obtain ⟨b,hb⟩ := hs a
  exact modalityAtLeast_mono (count_mono_of_field (h.field_le (hf b) hb)) (modality_count k b)

theorem InvariantRelation.modality [Countable k] (h : InvariantRelation k R) (hs : ∀ a, ∃ b, R a b)
    (hf : ∀ b, {a | R a b}.Finite) {r : ℕ} (hr : ModalityAtLeast H r) :
    ModalityAtLeast G r :=
  h.modality_of_available hs hf (available_countable k r) hr

theorem equivariant_modality [Countable k] (f : Classes H ≃ Classes G)
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (r : ℕ) : ModalityAtLeast H r ↔ ModalityAtLeast G r := by
  rw [modality_iff k H,modality_iff k G]
  have he (a : Classes H) : count k (f a) = count k a :=
    count_eq_of_field (field_eq_of_equivalence f h a)
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨f a,he a⟩
  rintro ⟨b,rfl⟩
  exact ⟨f.symm b,(he _).symm.trans (congrArg _ (f.apply_symm_apply b))⟩

end TerminalGeometry.Parameters

end

end CompareByFields

section CodeRelations

/-!
# The order and the Hasse graph on coefficient tuples
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {a b : Classes H}
variable {K : HF} {R : Classes H → Classes K → Prop}

def pairCodes (R : Classes H → Classes K → Prop) (x : Coordinates H) : Set (Coordinates K) :=
  {y | ∃ a b, x = code a ∧ y = code b ∧ R a b}

theorem pairCodes_iff (R : Classes H → Classes K → Prop) (a : Classes H) (b : Classes K) :
    code b ∈ pairCodes R (code a) ↔ R a b := by
  refine ⟨?_,fun h ↦ ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨c,d,hc,hd,h⟩
  rwa [code_injective hc,code_injective hd]

theorem pairCodes_graph (R : Classes H → Classes K → Prop) :
    Fibers.graph (pairCodes R) =
      parallel (tableCode _) (tableCode _) '' Fibers.graph (pairLaws R) := by
  ext y
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨Sum.elim (lawCoordinates (rep a).val) (lawCoordinates (rep b).val),
      ⟨a,b,encodes_rep a,encodes_rep b,h⟩,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun ((tableCode_eq (encodes_rep a)).trans ha.symm) i
    | inr i => exact congrFun ((tableCode_eq (encodes_rep b)).trans hb.symm) i
  rintro ⟨z,⟨a,b,ha,hb,h⟩,rfl⟩
  exact ⟨a,b,tableCode_eq ha,tableCode_eq hb,h⟩

theorem code_relation_iff :
    ConstructibleSet (Fibers.graph (pairCodes R)) ↔ ConstructibleRel R := by
  have hg := (tableCode_graph (radicalDim H)).prod (tableCode_graph (radicalDim K))
  constructor
  · intro h
    apply of_affine (P := fun x y ↦ tableCode _ y ∈ pairCodes R (tableCode _ x))
    · exact hg.preimage h
    intro u v
    rw [tableCode_eq (encodes_law u),tableCode_eq (encodes_law v),pairCodes_iff]
  intro h
  rw [pairCodes_graph]
  exact hg.image h

theorem code_order (H : HF) :
    ConstructibleSet (Fibers.graph (pairCodes fun a b : Classes H ↦ b ≤ a)) :=
  code_relation_iff.mpr (specialization_graph H)

theorem code_hasse (H : HF) :
    ConstructibleSet (Fibers.graph (pairCodes (Arrow (P := Classes H)))) :=
  code_relation_iff.mpr (hasse_graph H)

end TerminalGeometry.Parameters

end

end CodeRelations

section FiniteCoefficients

/-!
# Finitely many parameters for a constructible set

Automorphisms fixing the constants in a Boolean description preserve
the whole set. In particular there is always a countable such base.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} (k : Subfield ℂ)

theorem polynomial_parameters (p : MvPolynomial ι ℂ) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ σ, Fixes k B σ → ∀ x : ι → ℂ,
      MvPolynomial.eval (σ ∘ x) p = σ (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c},Set.finite_singleton c,fun σ hσ x ↦ ?_⟩
    simp only [MvPolynomial.eval_C,hσ.2 c (Set.mem_singleton c)]
  | add p q hp hq =>
    obtain ⟨B,hB,ep⟩ := hp
    obtain ⟨C,hC,eq⟩ := hq
    refine ⟨B ∪ C,hB.union hC,fun σ hσ x ↦ ?_⟩
    rw [map_add,ep σ (hσ.mono Set.subset_union_left),eq σ (hσ.mono Set.subset_union_right),
      map_add,map_add]
  | mul_X p i hp =>
    obtain ⟨B,hB,ep⟩ := hp
    refine ⟨B,hB,fun σ hσ x ↦ ?_⟩
    rw [map_mul,ep σ hσ,map_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]
    rfl

variable [Fintype ι] {S : Set (ι → ℂ)}

theorem finite_parameters (hs : ConstructibleSet S) :
    ∃ B : Set ℂ, B.Finite ∧ Stable k B S := by
  apply hs.induction_on (P := fun T ↦ ∃ B : Set ℂ, B.Finite ∧ Stable k B T)
  · intro p
    obtain ⟨B,hB,h⟩ := polynomial_parameters k p
    refine ⟨B,hB,fun σ hσ x hx ↦ ?_⟩
    change MvPolynomial.eval x p = 0 at hx
    change MvPolynomial.eval _ _ = 0
    rw [h σ hσ x,hx,map_zero]
  · exact ⟨∅,Set.finite_empty,fun _ _ _ _ ↦ trivial⟩
  · rintro U V ⟨B,hB,h⟩ ⟨C,hC,g⟩
    exact ⟨B ∪ C,hB.union hC,fun σ hσ x hx ↦ ⟨h σ (hσ.mono Set.subset_union_left) x hx.1,
      g σ (hσ.mono Set.subset_union_right) x hx.2⟩⟩
  · rintro U V ⟨B,hB,h⟩ ⟨C,hC,g⟩
    exact ⟨B ∪ C,hB.union hC,fun σ hσ x hx ↦ Or.imp
      (h σ (hσ.mono Set.subset_union_left) x) (g σ (hσ.mono Set.subset_union_right) x) hx⟩
  rintro U ⟨B,hB,h⟩
  exact ⟨B,hB,fun _ hσ _ hx hy ↦ hx ((h.iff hσ).mp hy)⟩

theorem countable_base (hs : ConstructibleSet S) :
    ∃ K : Subfield ℂ, Countable K ∧ Stable K ∅ S := by
  letI := prime_countable
  obtain ⟨B,hB,h⟩ := finite_parameters ⊥ hs
  refine ⟨fieldOf ⊥ B,(field_countable ⊥ hB.countable).to_subtype,fun σ hσ ↦ h σ ?_⟩
  exact ⟨fun z hz ↦ hσ.1 z (base_le ⊥ _ hz),fun z hz ↦ hσ.1 z (subset_fieldOf _ _ hz)⟩

end TerminalGeometry.Parameters

end

end FiniteCoefficients
