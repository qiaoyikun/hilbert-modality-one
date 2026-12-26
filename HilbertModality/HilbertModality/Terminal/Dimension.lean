import HilbertModality.Terminal.Projection

section TupleOrbitDimension

/-!
# Dimension of the conjugates of a finite tuple

Take a rational finite projection of the Zariski closure onto as many
coordinates as its dimension. Any relation on the projected tuple holds
on its whole orbit, and fullness makes that relation zero.
-/

noncomputable section
open MvPolynomial HilbertModality TerminalGeometry.Projection
namespace TerminalGeometry.Parameters

variable {ι : Type} (k : Subfield ℂ)

theorem values_rank_le [Fintype ι] {m : ℕ} (P : Fin m → ι → ℚ) (x : ι → ℂ) :
    trSize k (Set.range (values P x)) ≤ trSize k (Set.range x) := by
  apply trSize_le_of_subset k (Set.finite_range x)
  rintro _ ⟨i,rfl⟩
  exact (fieldOf k (Set.range x)).sum_mem fun j _ ↦
    mul_mem (SubfieldClass.ratCast_mem _ _) (subset_fieldOf k _ (Set.mem_range_self j))

theorem conjugates_stable (x : ι → ℂ) : Stable k ∅ (conjugates k x) := by
  rintro σ hσ _ ⟨τ,hτ,rfl⟩
  exact ⟨_,hτ.trans hσ,rfl⟩

theorem closure_dimension (S : Set (ι → ℂ)) :
    affineDim (zeroLocus (vanishingIdeal S)) = affineDim S := by
  have he : vanishingIdeal (zeroLocus (vanishingIdeal S)) = vanishingIdeal S := by
    ext p
    exact ⟨fun hp ↦ mem_vanishingIdeal_iff.mpr fun x hx ↦
      mem_vanishingIdeal_iff.mp hp x (zeroLocus_vanishingIdeal_le _ hx),
      fun hp ↦ mem_vanishingIdeal_iff.mpr fun _ hx ↦ mem_zeroLocus_iff.mp hx p hp⟩
  rw [affineDim,he,affineDim]

theorem conjugates_dimension [Fintype ι] (x : ι → ℂ) :
    affineDim (conjugates k x) = natDim (trSize k (Set.range x)) := by
  let T := zeroLocus (vanishingIdeal (conjugates k x))
  have ht := (conjugates_stable k x).defined_closure
  have hx : x ∈ T := zeroLocus_vanishingIdeal_le _ (mem_conjugates k x)
  rw [← closure_dimension]
  refine le_antisymm ?_ (ht.stable.point_bound ht.constructible hx)
  obtain ⟨m,hd⟩ := Fibers.affine_nat (show T.Nonempty from ⟨x,hx⟩)
  obtain ⟨P,hP⟩ := (finite_projection_iff ht.constructible m).mp hd.le
  have hi : AlgebraicIndependent k (values P x) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply values_equation P ((hP.dim (values_graph P) ht.constructible).trans hd)
    rintro _ ⟨σ,hσ,rfl⟩
    have he : values P (σ ∘ x) = σ ∘ values P x := by
      funext i
      simp only [values,Function.comp_apply,map_sum,map_mul,map_ratCast]
    rw [he,eval_over_twist hσ,hp,map_zero]
  exact hd.le.trans (natDim_le_natDim.mpr
    (((tuple_rank_iff k _).mpr hi).symm.le.trans (values_rank_le k P x)))

end TerminalGeometry.Parameters

end

end TupleOrbitDimension

section ArbitraryStratum

/-!
# Dimension formula on arbitrary unions of equidimensional orbits

Enlarge a set of classes either by closing its image in the space of
invariants or by closing it in the quotient topology. In both cases keep
the orbit dimension fixed. These two constructible families give the two
bounds without any constructibility assumption on the original set.
-/

noncomputable section
open HilbertModality MvPolynomial TerminalGeometry.Parameters TerminalGeometry.Presentation
namespace TerminalGeometry.Moduli

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

theorem remove_orbit (hj : S ⊆ stratum H j) (m : ℕ) :
    natDim m ≤ affineDim (code '' S) ↔ natDim (j + m) ≤ lawDim (laws S) := by
  have hc := constructible_stratum H j
  constructor
  · intro hm
    let T := stratum H j ∩ closure S
    have ht : Constructible T := hc.inter (constructible_closed isClosed_closure)
    have he : S ⊆ T := Set.subset_inter hj subset_closure
    have hd := (ht.remove_orbit Set.inter_subset_left m).mp
      (hm.trans (affineDim_mono (Set.image_mono he)))
    exact (hd.trans (lawDim_mono (laws_mono Set.inter_subset_right))).trans_eq
      (lawDim_closure_classes S)
  intro hm
  let Z := zeroLocus (vanishingIdeal (code '' S))
  let T := stratum H j ∩ code ⁻¹' Z
  have ht : Constructible T :=
    hc.inter (constructible_code_test (algebraic_zeroLocus _).constructible)
  have he : S ⊆ T := Set.subset_inter hj
    (Set.image_subset_iff.mp (zeroLocus_vanishingIdeal_le _))
  have hd := (ht.remove_orbit Set.inter_subset_left m).mpr
    (hm.trans (lawDim_mono (laws_mono he)))
  have hz : code '' T ⊆ Z := Set.image_subset_iff.mpr Set.inter_subset_right
  exact (hd.trans (affineDim_mono hz)).trans_eq (closure_dimension _)

theorem laws_dimension (hj : S ⊆ stratum H j) :
    lawDim (laws S) = natDim j + affineDim (code '' S) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [lawDim,laws,affineDim_empty]
  obtain ⟨m,hm⟩ := Fibers.affine_nat (hne.image code)
  obtain ⟨d,hd⟩ := lawDim_eq_nat (laws_nonempty hne)
  have hl := (remove_orbit hj m).mp hm.ge
  have hu : ¬ natDim (j + (m+1)) ≤ lawDim (laws S) := by
    rw [← remove_orbit hj,hm,natDim_le_natDim]
    omega
  rw [hd,natDim_le_natDim] at hl hu
  rw [hd,hm,← natDim_add,show d = j + m by omega]

theorem presentations_dimension (hj : S ⊆ levelSet H j) :
    familyDimension S = natDim j + affineDim (code '' S) := by
  have h : S ⊆ stratum H (j + offset H) := fun a ha ↦
    (orbit_shift a).trans (congrArg (· + offset H) (hj ha))
  have he := laws_dimension h
  rw [family_shift,natDim_add,add_right_comm (natDim j)] at he
  exact add_natDim_injective _ he

theorem remove_fiber (hj : S ⊆ levelSet H j) (m : ℕ) :
    natDim m ≤ affineDim (code '' S) ↔ natDim (j + m) ≤ familyDimension S := by
  rw [presentations_dimension hj,natDim_add,add_comm (natDim j),add_comm (natDim j)]
  have hm : Monotone (fun x : Dim ↦ x + natDim j) := fun _ _ h ↦ add_le_add h le_rfl
  exact (hm.strictMono_of_injective (add_natDim_injective _)).le_iff_le.symm

end TerminalGeometry.Moduli

end

end ArbitraryStratum

section InvariantCoordinates

/-!
# Fields generated by equivariant coordinates

A tuple of values invariant under the stabilizer of a class lies
in its field of moduli. A finite fibre makes the extension back to
the field of moduli finite. This argument needs no constructibility
and does not depend on the construction of the coordinates.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {H : HF} {ι : Type} {k : Subfield ℂ} {a : Classes H}
  {f : Classes H → ι → ℂ} {S : Set (Classes H)} {σ : ℂ ≃+* ℂ}

def RespectsTwists (k : Subfield ℂ) (f : Classes H → ι → ℂ) : Prop :=
  ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = σ ∘ f a

def valueField (k : Subfield ℂ) (f : Classes H → ι → ℂ) (a : Classes H) :=
  (IntermediateField.adjoin k (Set.range (f a))).toSubfield

theorem RespectsTwists.fixes (h : RespectsTwists k f) :
    Fixes (valueField k f a) ∅ σ ↔ Fixes k ∅ σ ∧ f (twistOrder σ H a) = f a := by
  rw [valueField,fixes_adjoin_iff]
  refine ⟨fun he ↦ ⟨he.mono (Set.empty_subset _),?_⟩,?_⟩
  · rw [h σ (he.mono (Set.empty_subset _))]
    exact funext fun i ↦ he.2 _ (Set.mem_range_self i)
  rintro ⟨hσ,he⟩
  rw [h σ hσ] at he
  refine ⟨hσ.1,?_⟩
  rintro _ ⟨i,rfl⟩
  exact congrFun he i

theorem RespectsTwists.valueField_le (h : RespectsTwists k f) (a : Classes H) :
    valueField k f a ≤ moduliField k a := by
  intro z hz
  refine mem_moduliField.mpr fun σ hσ ha ↦ ?_
  exact fixed_iff_mem.mpr hz σ (h.fixes.mpr ⟨hσ,congrArg f ha⟩)

theorem RespectsTwists.valueField_eq (h : RespectsTwists k f) (hi : Function.Injective f)
    (a : Classes H) : valueField k f a = moduliField k a := by
  refine le_antisymm (h.valueField_le a) fun z hz ↦ fixed_iff_mem.mp fun σ hσ ↦ ?_
  obtain ⟨hs,he⟩ := h.fixes.mp hσ
  exact mem_moduliField.mp hz σ hs (hi he)

theorem RespectsTwists.classOrbit_subset (h : RespectsTwists k f) (a : Classes H) :
    classOrbit (valueField k f a) a ⊆ {b | f b = f a} := by
  rintro _ ⟨σ,hσ,rfl⟩
  exact (h.fixes.mp hσ).2

theorem RespectsTwists.degree (h : RespectsTwists k f)
    (hf : {b | f b = f a}.Finite) :
    let L := valueField k f a
    let E := moduliExtension L a
    E.toSubfield = moduliField k a ∧ FiniteDimensional L E ∧
      Module.finrank L E ≤ {b | f b = f a}.ncard := by
  have he := h.classOrbit_subset a
  obtain ⟨hd,hc⟩ := classOrbit_degree (hf.subset he)
  have hb : k ≤ valueField k f a := IntermediateField.adjoin_contains_field_as_subfield _ k
  exact ⟨(moduliField_base hb a).trans (sup_eq_right.mpr (h.valueField_le a)),hd,
    hc.trans_le (Set.ncard_le_ncard he hf)⟩

theorem RespectsTwists.fieldOf_eq (h : RespectsTwists k f)
    (hf : {b | f b = f a}.Finite) :
    fieldOf k (Set.range (f a)) = classField k a := by
  refine le_antisymm ?_ ?_
  · exact fieldOf_le_closed (base_le_classField k a) ((IntermediateField.subset_adjoin _ _).trans
      ((h.valueField_le a).trans (moduliField_le_classField k a)))
  have hz := classOrbit_finite_iff.mp (hf.subset (h.classOrbit_subset a))
  have ht := (count_zero _ _).mp hz
  rw [valueField,fieldOf_adjoin] at ht
  exact (classField_le_iff (base_le k _)).mpr ht

theorem RespectsTwists.rank [Finite ι] (h : RespectsTwists k f)
    (hf : {b | f b = f a}.Finite) :
    trSize k (Set.range (f a)) = count k a := by
  have he := (h.fieldOf_eq hf).trans (classField_code k a)
  rw [← code_rank]
  apply le_antisymm
  · exact trSize_le_of_subset k (Set.finite_range _) (by rw [← he]; exact subset_fieldOf _ _)
  exact trSize_le_of_subset k (Set.finite_range _) (by rw [he]; exact subset_fieldOf _ _)


theorem selected_union_bound (hS : S.Finite) :
    (⋃ b ∈ S, selectedTables b).ncard ≤ S.ncard * (lawSection (radicalDim H)).bound := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem ha hs,add_mul,one_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (selected_bound a) ih)

/-- Descend directly over a finite extension of the field of values.
The degree pays once for the fibre of the coordinate map and once
for the choice of a table within a class. -/
theorem RespectsTwists.descent (h : RespectsTwists k f)
    (hf : {b | f b = f a}.Finite) :
    let L := valueField k f a
    ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Descent.HasForm E a ∧
      Module.finrank L E ≤ {b | f b = f a}.ncard * (lawSection (radicalDim H)).bound := by
  obtain ⟨x,hx⟩ := selected_nonempty a
  have hs : conjugates (valueField k f a) x ⊆ ⋃ b ∈ {b | f b = f a}, selectedTables b := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact Set.mem_biUnion (show twistOrder σ H a ∈ {b | f b = f a} from
      (h.fixes.mp hσ).2) (selected_twist σ hx)
  have hu := hf.biUnion (t := selectedTables) (fun b _ ↦ selectedTables_finite b)
  have hc := hu.subset hs
  exact ⟨_,conjugates_finite_extension hc,
    form_of_table hx.1 (IntermediateField.subset_adjoin _ _),
    (conjugates_degree hc).trans_le ((Set.ncard_le_ncard hs hu).trans (selected_union_bound hf))⟩

end TerminalGeometry.Parameters

end

end InvariantCoordinates

section OrbitProjection

/-!
# Counting point orbits through a coordinate projection

One representative of each projected orbit suffices. Above that
representative a finite fibre gives finitely many possibilities.
All transcendental entries in a fibre give the same orbit.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {S : Set (ι ⊕ Unit → ℂ)} {T : Set (ι → ℂ)}
  {r t : ℕ}

/-- Keep the points of S lying above T. -/
def above (S : Set (ι ⊕ Unit → ℂ)) (T : Set (ι → ℂ)) :=
  {w | w ∈ S ∧ w ∘ Sum.inl ∈ T}

def fiberOrbits (k : Subfield ℂ) (S : Set (ι ⊕ Unit → ℂ)) (r : ℕ) (x : ι → ℂ) :=
  (fun z ↦ conjugates k (Line.join x z)) ''
    {z ∈ lineFiber S x | trSize k (Set.range (Line.join x z)) = r}

theorem finite_above (ha : Stable k ∅ S) (ht : (pointOrbits k T t).Finite)
    (hp : ∀ w ∈ rankLevel k (above S T) r, trSize k (Set.range (w ∘ Sum.inl)) = t)
    (hf : ∀ x ∈ rankLevel k T t, (fiberOrbits k S r x).Finite) :
    (pointOrbits k (above S T) r).Finite := by
  let I := pointOrbits k T t
  letI : Finite I := ht.to_subtype
  choose f hmem he using (fun o : I ↦
    show ∃ x ∈ rankLevel k T t, conjugates k x = o.val from o.property)
  refine (Set.finite_iUnion (fun o : I ↦ hf _ (hmem o))).subset ?_
  rintro _ ⟨w,hw,rfl⟩
  let o : I := ⟨_,w ∘ Sum.inl,⟨hw.1.2,hp w hw⟩,rfl⟩
  obtain ⟨σ,hσ,hx⟩ := conjugates_eq_iff.mp
    (show conjugates k (w ∘ Sum.inl) = conjugates k (f o) from (he o).symm)
  have hj : Line.join (f o) (σ (w (.inr ()))) = σ ∘ w := by
    rw [← hx]
    funext i
    rcases i with i|⟨⟩ <;> rfl
  refine Set.mem_iUnion.mpr ⟨o,σ (w (.inr ())),?_,?_⟩
  · change Line.join _ _ ∈ S ∧ _
    rw [hj,hσ.point]
    exact ⟨ha σ hσ w hw.1.1,hw.2⟩
  change conjugates k (Line.join _ _) = _
  rw [hj,hσ.conjugates_eq]

theorem fiberOrbits_subsingleton [Finite ι] {x : ι → ℂ}
    (h : trSize k (Set.range x) ≠ r) : (fiberOrbits k S r x).Subsingleton := by
  have hn (z : ℂ) (hz : trSize k (Set.range (Line.join x z)) = r) :
      z ∉ fieldOf k (Set.range x) := by
    intro hm
    have he := rankAt_old (x := x) (k := k) (z := z) Set.finite_empty (by simpa using hm)
    simp only [rankAt_empty] at he
    exact h (he.symm.trans hz)
  rintro _ ⟨z,⟨_,hz⟩,rfl⟩ _ ⟨w,⟨_,hw⟩,rfl⟩
  obtain ⟨σ,hσ,he⟩ := conjugate_transcendentals (hn z hz) (hn w hw)
  refine conjugates_eq_iff.mpr ⟨σ,hσ.mono (Set.empty_subset _),?_⟩
  funext i
  rcases i with i|⟨⟩
  · exact hσ.2 _ (Set.mem_range_self i)
  exact he

end TerminalGeometry.Parameters

end

end OrbitProjection

section OrbitLines

/-!
# One-coordinate induction for rank-level orbit counts
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {S : Set (ι ⊕ Unit → ℂ)} {T U : Set (ι → ℂ)}

/-- At the dimension bound and above there are finitely many orbits. -/
def TopFinite (k : Subfield ℂ) (T : Set (ι → ℂ)) : Prop :=
  ∀ r : ℕ, ¬natDim (r+1) ≤ affineDim T → (pointOrbits k T r).Finite

/-- At each lower attainable rank some coordinate takes cofinitely
many values of the base field. -/
def LowerFull (k : Subfield ℂ) (T : Set (ι → ℂ)) : Prop :=
  ∀ r : ℕ, natDim (r+1) ≤ affineDim T → Available k r →
    ∃ i : ι, ((k : Set ℂ) \ (fun x ↦ x i) '' rankLevel k T r).Finite

theorem TopFinite.union (h : TopFinite k T) (g : TopFinite k U) :
    TopFinite k (T ∪ U) := by
  intro r hn
  rw [affineDim_union,le_max_iff,not_or] at hn
  rw [pointOrbits_union]
  exact (h r hn.1).union (g r hn.2)

theorem LowerFull.mono (h : LowerFull k T) (hs : T ⊆ U)
    (he : affineDim U ≤ affineDim T) : LowerFull k U := by
  intro r hd hr
  obtain ⟨i,hi⟩ := h r (hd.trans he) hr
  exact ⟨i,hi.subset (Set.diff_subset_diff_right (Set.image_mono
    (fun x hx ↦ ⟨hs hx.1,hx.2⟩)))⟩

theorem LowerFull.union (h : LowerFull k T) (g : LowerFull k U) :
    LowerFull k (T ∪ U) := by
  rcases le_total (affineDim U) (affineDim T) with he|he
  · exact h.mono Set.subset_union_left (by rw [affineDim_union,max_eq_left he])
  exact g.mono Set.subset_union_right (by rw [affineDim_union,max_eq_right he])

variable [Fintype ι]

private theorem finite_rank (ha : Stable k ∅ S) {x : ι → ℂ} (hx : x ∈ finiteBase S)
    {z : ℂ} (hz : z ∈ lineFiber S x) :
    trSize k (Set.range (Line.join x z)) = trSize k (Set.range x) := by
  simpa only [rankAt_empty] using
    rankAt_old Set.finite_empty (finite_fiber_algebraic ha hx.2 hz)

theorem TopFinite.lineFinite (h : TopFinite k (finiteBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : TopFinite k (above S (finiteBase S)) := by
  intro r hn
  rw [above,affineDim_lineFinite (T := finiteBase S) hs (fun _ hx ↦ hx)] at hn
  apply finite_above ha (h r hn)
  · rintro w ⟨⟨hw,hx⟩,hr⟩
    have hz : w (.inr ()) ∈ lineFiber S (w ∘ Sum.inl) := by
      change Line.join _ _ ∈ S
      rwa [Line.join_proj]
    rw [← finite_rank ha hx hz,Line.join_proj,hr]
  exact fun x hx ↦ (hx.1.2.sep _).image _

theorem TopFinite.lineInfinite (h : TopFinite k (largeBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : TopFinite k (above S (largeBase S)) := by
  intro r hn
  rw [above,affineDim_lineInfinite (T := largeBase S) hs (fun _ hx ↦ hx)] at hn
  have hlt (x : ι → ℂ) (hx : x ∈ largeBase S) : trSize k (Set.range x) < r := by
    by_contra! he
    apply hn
    rw [natDim_add]
    exact add_le_add ((natDim_le_natDim.mpr he).trans
      (ha.largeBase.point_bound hs.lineInfinite hx)) le_rfl
  have hb : ¬natDim (r-1+1) ≤ affineDim (largeBase S) := by
    intro he
    apply hn
    rw [natDim_add]
    exact add_le_add ((natDim_le_natDim.mpr (show r ≤ r - 1 + 1 by omega)).trans he) le_rfl
  apply finite_above ha (h _ hb)
  · intro w hw
    have h1 := hlt _ hw.1.2
    have h2 := rankAt_join Set.finite_empty k (w ∘ Sum.inl) (w (.inr ()))
    rw [Line.join_proj,rankAt_empty,rankAt_empty,hw.2] at h2
    omega
  exact fun x hx ↦ (fiberOrbits_subsingleton (hlt x hx.1).ne).finite


omit [Fintype ι] in
private theorem lift_lower {t r : ℕ} (h : LowerFull k T)
    (hd : natDim (t+1) ≤ affineDim T) (hav : Available k t)
    (hl : ∀ x ∈ rankLevel k T t, ∃ z, Line.join x z ∈ rankLevel k (above S T) r) :
    ∃ j, ((k : Set ℂ) \ (fun w ↦ w j) '' rankLevel k (above S T) r).Finite := by
  obtain ⟨i,hi⟩ := h t hd hav
  refine ⟨.inl i,hi.subset (Set.diff_subset_diff_right ?_)⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := hl x hx
  exact ⟨_,hz,rfl⟩

theorem LowerFull.lineFinite (h : LowerFull k (finiteBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : LowerFull k (above S (finiteBase S)) := by
  intro r hd hav
  rw [above,affineDim_lineFinite (T := finiteBase S) hs (fun _ hx ↦ hx)] at hd
  apply lift_lower h hd hav
  rintro x ⟨hx,he⟩
  obtain ⟨z,hz⟩ := hx.1
  exact ⟨z,⟨hz,hx⟩,(finite_rank ha hx hz).trans he⟩

theorem LowerFull.lineInfinite (h : LowerFull k (largeBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : LowerFull k (above S (largeBase S)) := by
  intro r hd hav
  have hd' : natDim r ≤ affineDim (largeBase S) := by
    obtain ⟨w,_,hw⟩ := Fibers.nonempty_of_dim hd
    obtain ⟨d,he⟩ := Fibers.affine_nat (S := largeBase S) ⟨_,hw⟩
    rw [above,affineDim_lineInfinite (T := largeBase S) hs (fun _ hx ↦ hx),
      he,← natDim_add,natDim_le_natDim] at hd
    rw [he,natDim_le_natDim]
    omega
  cases r with
  | zero =>
    obtain ⟨x,hx,he⟩ := (ha.largeBase.dimension_iff hs.lineInfinite 0).mp ⟨hd',hav⟩
    have hf := (fiber_dichotomy hs x).resolve_left hx
    refine ⟨.inr (),hf.subset ?_⟩
    rintro z ⟨hz,hn⟩ hy
    have hb := rankAt_old (x := x) (z := z) Set.finite_empty (base_le k _ hz)
    simp only [rankAt_empty] at hb
    exact hn ⟨Line.join x z,⟨⟨hy,hx⟩,hb.trans he⟩,rfl⟩
  | succ r =>
    apply lift_lower h hd' (hav.mono (by omega))
    rintro x ⟨hx,he⟩
    obtain ⟨z,hz,ht⟩ := large_fiber_new (k := k) Set.finite_empty hs hx (by simpa [he] using hav)
    have hb := rankAt_new Set.finite_empty ht
    simp only [rankAt_empty,he] at hb
    exact ⟨z,⟨hz,hx⟩,hb⟩

end TerminalGeometry.Parameters

end

end OrbitLines

section PointOrbitBound

/-!
# A small field meeting every orbit of a finite tuple

At each new coordinate at most one transcendental number has to be
added to the field already chosen. This works even when the ambient
transcendence degree is finite.
-/

noncomputable section
open Cardinal
namespace TerminalGeometry.Parameters

variable (k : Subfield ℂ)

theorem fieldOf_card {B : Set ℂ} (hB : B.Countable) : #(fieldOf k B) = #k := by
  refine le_antisymm ?_ (mk_le_mk_of_subset (base_le k B))
  let L := (IntermediateField.adjoin k B).toSubfield
  rw [← fieldOf_adjoin]
  have he : (fieldOf L ∅ : Set ℂ) = {z | IsAlgebraic L z} :=
    Set.ext fun _ ↦ mem_algebraic_iff L
  change #↥(fieldOf L ∅ : Set ℂ) ≤ #k
  rw [he,Set.coe_setOf,Algebraic.cardinalMk_of_infinite]
  exact (IntermediateField.cardinalMk_adjoin_le k B).trans
    (max_le (max_le le_rfl (hB.le_aleph0.trans (aleph0_le_mk _))) (aleph0_le_mk _))

/-- A single finite set of parameters suffices up to conjugation. -/
theorem finite_parameters_for_orbits (ι : Type) [Fintype ι] :
    ∃ B : Set ℂ, B.Finite ∧ ∀ x : ι → ℂ, ∃ σ, Fixes k ∅ σ ∧
      Set.range (σ ∘ x) ⊆ fieldOf k B := by
  refine Fintype.induction_empty_option (P := fun α _ ↦
      ∃ B : Set ℂ, B.Finite ∧ ∀ x : α → ℂ, ∃ σ, Fixes k ∅ σ ∧
        Set.range (σ ∘ x) ⊆ fieldOf k B) ?_ ?_ ?_ ι
  · intro α β _ e ih
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B,hB,fun x ↦ ?_⟩
    obtain ⟨σ,hσ,hx⟩ := h (x ∘ e)
    rw [← Function.comp_assoc,e.surjective.range_comp] at hx
    exact ⟨σ,hσ,hx⟩
  · exact ⟨∅,Set.finite_empty,fun x ↦ ⟨_,Fixes.refl k ∅,by rintro _ ⟨i,_⟩; cases i⟩⟩
  · intro α _ ih
    obtain ⟨B,hB,h⟩ := ih
    by_cases hn : ∃ z, z ∉ fieldOf k B
    · obtain ⟨z,hz⟩ := hn
      refine ⟨insert z B,hB.insert z,fun x ↦ ?_⟩
      obtain ⟨σ,hσ,hx⟩ := h (x ∘ some)
      have hle := fieldOf_mono k (Set.subset_insert z B)
      by_cases ht : σ (x none) ∈ fieldOf k B
      · refine ⟨σ,hσ,?_⟩
        rintro _ ⟨i,rfl⟩
        cases i with
        | none => exact hle ht
        | some i => exact hle (hx (Set.mem_range_self i))
      have hsub := fieldOf_le hx
      obtain ⟨τ,hτ,he⟩ := conjugate_transcendentals (fun ha ↦ ht (hsub ha))
        (fun ha ↦ hz (hsub ha))
      refine ⟨_,hσ.trans (hτ.mono (Set.empty_subset _)),?_⟩
      rintro _ ⟨i,rfl⟩
      cases i with
      | none => exact he.symm ▸ subset_fieldOf k _ (Set.mem_insert _ _)
      | some i =>
        change τ (σ (x (some i))) ∈ fieldOf k (insert z B)
        rw [hτ.2 (σ (x (some i))) (Set.mem_range_self i)]
        exact hle (hx (Set.mem_range_self i))
    push_neg at hn
    exact ⟨B,hB,fun _ ↦ ⟨_,Fixes.refl k ∅,fun _ _ ↦ hn _⟩⟩


/-- Uniform cardinal bound for the number of orbits at each level.
No constructibility or stability is required for this direction. -/
theorem pointOrbits_le {ι : Type} [Fintype ι] (S : Set (ι → ℂ)) (r : ℕ) :
    #↥(pointOrbits k S r) ≤ #k := by
  obtain ⟨B,hB,h⟩ := finite_parameters_for_orbits k ι
  let f := fun y : ι → fieldOf k B ↦ conjugates k (fun i ↦ (y i).val)
  have hs : pointOrbits k S r ⊆ Set.range f := by
    rintro _ ⟨x,_,rfl⟩
    obtain ⟨σ,hσ,hx'⟩ := h x
    exact ⟨fun i ↦ ⟨_,hx' (Set.mem_range_self i)⟩,hσ.conjugates_eq x⟩
  refine (mk_le_mk_of_subset hs).trans ((mk_range_le ..).trans ?_)
  rw [mk_arrow,lift_id,lift_id,mk_fintype ι,fieldOf_card k hB.countable]
  exact power_nat_le (aleph0_le_mk _)

end TerminalGeometry.Parameters

end

end PointOrbitBound

section OrbitLevels

/-!
# Number of conjugacy orbits at each parameter count

In the top rank only finitely many orbits occur. Every attainable
rank strictly below the dimension gives exactly as many orbits as
there are elements of the base field.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry.Parameters

variable {ι κ : Type} {k : Subfield ℂ}

private def OrbitCounts (k : Subfield ℂ) (ι : Type) : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → Stable k ∅ S → TopFinite k S ∧ LowerFull k S

private theorem orbit_relabel [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : OrbitCounts k ι) : OrbitCounts k κ := by
  intro S hs ha
  let T := (fun x : ι → ℂ ↦ x ∘ e.symm) ⁻¹' S
  have ht : ConstructibleSet T := hs.preimage
    (f := fun x : ι → ℂ ↦ x ∘ e.symm) (fun i ↦ PolyOn.coord id (e.symm i))
  have hb : Stable k ∅ T := fun σ hσ x hx ↦ ha σ hσ (x ∘ e.symm) hx
  have he : (fun x : ι → ℂ ↦ x ∘ e.symm) '' T = S := by
    apply Set.image_preimage_eq
    exact fun x ↦ ⟨x ∘ e,by funext i; simp⟩
  have hd := affineDim_relabel e.symm T
  rw [he] at hd
  obtain ⟨hu,hl⟩ := ih T ht hb
  constructor
  · intro r hn
    rw [hd] at hn
    refine ((hu r hn).image (fun o ↦ (fun z ↦ z ∘ e.symm) '' o)).subset ?_
    rintro _ ⟨x,⟨hx,hr⟩,rfl⟩
    have hx' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    refine ⟨_,⟨x ∘ e,⟨show (x ∘ e) ∘ e.symm ∈ S by rwa [hx'],
      by rw [e.surjective.range_comp,hr]⟩,rfl⟩,?_⟩
    change (fun z ↦ z ∘ e.symm) '' conjugates k _ = _
    rw [← conjugates_comp,hx']
  intro r hr hav
  rw [hd] at hr
  obtain ⟨i,hi⟩ := hl _ hr hav
  refine ⟨e i,hi.subset (Set.diff_subset_diff_right ?_)⟩
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  exact ⟨x ∘ e.symm,⟨hx,by rw [e.symm.surjective.range_comp,hx']⟩,by simp⟩

private theorem orbit_step [Fintype ι] (ih : OrbitCounts k ι) : OrbitCounts k (ι ⊕ Unit) := by
  intro S hs ha
  obtain ⟨h₁,h₂⟩ := ih _ hs.lineFinite ha.finiteBase
  obtain ⟨h₃,h₄⟩ := ih _ hs.lineInfinite ha.largeBase
  have hu : above S (finiteBase S) ∪ above S (largeBase S) = S := by
    apply Set.Subset.antisymm
    · exact fun _ h ↦ h.elim And.left And.left
    intro w hw
    rcases (lineFiber S (w ∘ Sum.inl)).finite_or_infinite with h|h
    · left
      refine ⟨hw,⟨w (.inr ()),?_⟩,h⟩
      change Line.join _ _ ∈ S
      rwa [Line.join_proj]
    exact Or.inr ⟨hw,h⟩
  exact ⟨hu ▸ (h₁.lineFinite hs ha).union (h₃.lineInfinite hs ha),
    hu ▸ (h₂.lineFinite hs ha).union (h₄.lineInfinite hs ha)⟩

private theorem orbit_counts (k : Subfield ℂ) (ι : Type) [Fintype ι] : OrbitCounts k ι := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ OrbitCounts k α) ?_ ?_ ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact orbit_relabel e ih
  · intro S _ _
    refine ⟨fun _ _ ↦ (Set.toFinite _).image _,?_⟩
    intro r hd
    have h := natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite (Set.toFinite _)))
    omega
  intro α _ ih
  let e : α ⊕ Unit ≃ Option α :=
    ⟨Sum.elim some (fun _ ↦ none),fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl,by rintro (_|_) <;> rfl⟩
  exact orbit_relabel e (orbit_step ih)

variable [Fintype ι] {S : Set (ι → ℂ)} {r : ℕ}

theorem Stable.topFinite (ha : Stable k ∅ S) (hs : ConstructibleSet S) :
    TopFinite k S := (orbit_counts k ι S hs ha).1

theorem Stable.lowerFull (ha : Stable k ∅ S) (hs : ConstructibleSet S) :
    LowerFull k S := (orbit_counts k ι S hs ha).2


theorem Stable.orbits_nonempty (ha : Stable k ∅ S) (hs : ConstructibleSet S) (r : ℕ) :
    (pointOrbits k S r).Nonempty ↔ natDim r ≤ affineDim S ∧ Available k r :=
  pointOrbits_nonempty.trans (ha.dimension_iff hs r).symm

/-- Below the dimension the exact cardinality is that of k, whenever
there is enough transcendence degree in the ambient extension. -/
theorem Stable.orbits_card (ha : Stable k ∅ S) (hs : ConstructibleSet S)
    (hd : natDim (r+1) ≤ affineDim S) (hav : Available k r) :
    #↥(pointOrbits k S r) = #k := by
  obtain ⟨i,ht⟩ := ha.lowerFull hs _ hd hav
  let T := (k : Set ℂ) \ (fun x ↦ x i) '' rankLevel k S r
  let U := (k : Set ℂ) \ T
  have hi : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  letI : Infinite U := Set.infinite_coe_iff.mpr (hi.diff ht)
  have he (u : U) : ∃ x ∈ rankLevel k S r, x i = u.val :=
    of_not_not fun hn ↦ u.property.2 ⟨u.property.1,hn⟩
  choose f hf fe using he
  let g : U → pointOrbits k S r := fun u ↦ ⟨_,f u,hf u,rfl⟩
  have hg : Function.Injective g := by
    intro u v h
    have he' : conjugates k (f u) = conjugates k (f v) := congrArg Subtype.val h
    obtain ⟨σ,hσ,heq⟩ := conjugates_eq_iff.mp he'
    have he'' := congrFun heq i
    rw [Function.comp_apply,fe,fe,hσ.1 _ u.property.1] at he''
    exact Subtype.ext he''
  have hu := aleph0_le_mk U
  refine le_antisymm (pointOrbits_le _ _ _) (le_trans ?_ (mk_le_of_injective hg))
  exact (le_mk_diff_add_mk (k : Set ℂ) T).trans_eq
    (add_eq_left hu (ht.countable.le_aleph0.trans hu))

theorem Stable.orbits_finite_iff (ha : Stable k ∅ S) (hs : ConstructibleSet S)
    (hav : Available k r) :
    (pointOrbits k S r).Finite ↔ ¬natDim (r+1) ≤ affineDim S := by
  refine ⟨fun hf hd ↦ ?_,ha.topFinite hs _⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (ha.orbits_card hs hd hav)
  letI := hf.to_subtype
  exact (Set.infinite_univ : (Set.univ : Set k).Infinite)
    (by letI := Finite.of_equiv _ e; exact Set.toFinite _)

theorem Stable.orbits_finite_nonempty_iff (ha : Stable k ∅ S) (hs : ConstructibleSet S) :
    (pointOrbits k S r).Finite ∧ (pointOrbits k S r).Nonempty ↔
      affineDim S = natDim r ∧ Available k r := by
  rw [ha.orbits_nonempty hs]
  constructor
  · rintro ⟨hf,hd,hav⟩
    have hn := (ha.orbits_finite_iff hs hav).mp hf
    obtain ⟨d,he⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim hd)
    rw [he,natDim_le_natDim] at hn hd
    exact ⟨he.trans (congrArg natDim (by omega)),hav⟩
  rintro ⟨he,hav⟩
  exact ⟨ha.topFinite hs r (by rw [he,natDim_le_natDim]; omega),he.ge,hav⟩

end TerminalGeometry.Parameters

end

end OrbitLevels

section CodedOrbits

/-!
# Transport of orbit counts to unmarked objects

The objects may live in a higher universe. Only their coefficient
vectors need finite-dimensional coordinates.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {A : Type*} {ι : Type} {k : Subfield ℂ} {c : A → ι → ℂ} {p : A → ℕ}
  {o : A → Set A} {V : Set (Set A)} {T : Set (ι → ℂ)} {r : ℕ}

def codedOrbitsEquiv (hi : Function.Injective c)
    (hp : ∀ x, trSize k (Set.range (c x)) = p x)
    (ho : ∀ x, c '' o x = conjugates k (c x)) (S : Set A) (r : ℕ) :
    ↥(o '' {x ∈ S | p x = r}) ≃ pointOrbits k (c '' S) r := by
  refine (Equiv.Set.imageOfInjOn _ _ (Set.image_injective.mpr hi).injOn).trans
    (Equiv.setCongr ?_)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,⟨hx,hr⟩,rfl⟩,rfl⟩
    exact ⟨c x,⟨⟨x,hx,rfl⟩,(hp x).trans hr⟩,(ho x).symm⟩
  rintro _ ⟨_,⟨⟨x,hx,rfl⟩,hr⟩,rfl⟩
  exact ⟨_,⟨x,⟨hx,(hp x).symm.trans hr⟩,rfl⟩,ho x⟩

theorem finite_by_code (e : V ≃ pointOrbits k T r) :
    V.Finite ↔ (pointOrbits k T r).Finite := by
  rw [← Set.finite_coe_iff,← Set.finite_coe_iff]
  exact e.finite_iff

theorem nonempty_by_code (e : V ≃ pointOrbits k T r) :
    V.Nonempty ↔ (pointOrbits k T r).Nonempty := by
  rw [← Set.nonempty_coe_sort,← Set.nonempty_coe_sort]
  exact e.nonempty_congr

theorem cardinal_by_code [Fintype ι] (e : V ≃ pointOrbits k T r)
    (ha : Stable k ∅ T) (hs : ConstructibleSet T) (hd : natDim (r+1) ≤ affineDim T)
    (hav : Available k r) : Nonempty (V ≃ k) := by
  obtain ⟨g⟩ := Cardinal.eq.mp (ha.orbits_card hs hd hav)
  exact ⟨e.trans g⟩

end TerminalGeometry.Parameters

end

end CodedOrbits

section FamilyOrbits

/-!
# Field automorphism orbits in families of algebras

Count orbits on isomorphism classes with a prescribed number of
parameters. The coefficient invariant identifies them with point
orbits of equal rank in a constructible set.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)} {r : ℕ}

def familyOrbits (k : Subfield ℂ) (S : Set (Classes H)) (r : ℕ) :=
  classOrbit k '' {a ∈ S | count k a = r}

def familyOrbitsEquiv (k : Subfield ℂ) (S : Set (Classes H)) (r : ℕ) :
    familyOrbits k S r ≃ pointOrbits k (code '' S) r :=
  codedOrbitsEquiv code_injective (code_rank k) (code_classOrbit k) S r

theorem FixedFamily.orbits_nonempty (ha : FixedFamily k ∅ S) (hs : Constructible S)
    (r : ℕ) : (familyOrbits k S r).Nonempty ↔
      natDim r ≤ affineDim (code '' S) ∧ Available k r :=
  (nonempty_by_code (familyOrbitsEquiv k S r)).trans
    (ha.code_stable.orbits_nonempty (code_constructible_iff.mpr hs) r)

theorem FixedFamily.orbits_finite_iff (ha : FixedFamily k ∅ S) (hs : Constructible S)
    (hav : Available k r) :
    (familyOrbits k S r).Finite ↔ ¬natDim (r+1) ≤ affineDim (code '' S) :=
  (finite_by_code (familyOrbitsEquiv k S r)).trans
    (ha.code_stable.orbits_finite_iff (code_constructible_iff.mpr hs) hav)

theorem FixedFamily.orbits_top (ha : FixedFamily k ∅ S) (hs : Constructible S) :
    (familyOrbits k S r).Finite ∧ (familyOrbits k S r).Nonempty ↔
      affineDim (code '' S) = natDim r ∧ Available k r := by
  rw [finite_by_code (familyOrbitsEquiv k S r),nonempty_by_code (familyOrbitsEquiv k S r)]
  exact ha.code_stable.orbits_finite_nonempty_iff (code_constructible_iff.mpr hs)

theorem FixedFamily.orbits_equiv (ha : FixedFamily k ∅ S) (hs : Constructible S)
    (hd : natDim (r+1) ≤ affineDim (code '' S)) (hav : Available k r) :
    Nonempty (familyOrbits k S r ≃ k) :=
  cardinal_by_code (familyOrbitsEquiv k S r) ha.code_stable
    (code_constructible_iff.mpr hs) hd hav

/-- All conjugacy orbits on classes with exactly r parameters. -/
def orbitsAt (k : Subfield ℂ) (H : HF) (r : ℕ) :=
  classOrbit k '' {a : Classes H | count k a = r}

theorem orbitsAt_eq (k : Subfield ℂ) (H : HF) (r : ℕ) :
    orbitsAt k H r = familyOrbits k (Set.univ : Set (Classes H)) r := by
  simp [orbitsAt,familyOrbits]

private theorem fixed_all (k : Subfield ℂ) (H : HF) :
    FixedFamily k ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial

theorem orbitsAt_nonempty (k : Subfield ℂ) (H : HF) (r : ℕ) :
    (orbitsAt k H r).Nonempty ↔ ModalityAtLeast H r ∧ Available k r :=
  Set.image_nonempty.trans (modality_over k H r).symm

theorem modality_atMost_by_orbits (H : HF) (hav : Available k r) :
    ModalityAtMost H r ↔ (orbitsAt k H r).Finite := by
  rw [orbitsAt_eq,(fixed_all k H).orbits_finite_iff (constructible_classes H) hav,
    Set.image_univ,code_modality]
  rfl

theorem orbitsAt_top (k : Subfield ℂ) (H : HF) (r : ℕ) :
    (orbitsAt k H r).Finite ∧ (orbitsAt k H r).Nonempty ↔
      ModalityExactly H r ∧ Available k r := by
  rw [orbitsAt_eq,(fixed_all k H).orbits_top (constructible_classes H),
    Set.image_univ,code_modality_exact]

theorem modality_by_orbits (H : HF) (hav : Available k r) :
    ModalityExactly H r ↔ (orbitsAt k H r).Finite ∧ (orbitsAt k H r).Nonempty := by
  rw [orbitsAt_top,and_iff_left hav]

theorem orbitsAt_equiv (h : ModalityAtLeast H (r+1)) (hav : Available k r) :
    Nonempty (orbitsAt k H r ≃ k) := by
  rw [orbitsAt_eq]
  exact (fixed_all k H).orbits_equiv (constructible_classes H)
    (by rw [Set.image_univ,code_modality]; exact h) hav

end TerminalGeometry.Parameters

end

end FamilyOrbits

section SeparatingProjection

/-!
# Separating coordinates in dimension at most m

Project all scalar multiples of differences with finite fibres.
A nonzero difference in the kernel would put an entire line in
one fibre. Hence 2m+1 rational rows suffice to separate points.
-/

noncomputable section
open HilbertModality HilbertModality.Fibers
namespace TerminalGeometry.Projection

variable {ι κ : Type} [Fintype ι] {S : Set (ι → ℂ)} {m : ℕ}

def square (S : Set (ι → ℂ)) := overSet (fun _ : ι → ℂ ↦ S) S

theorem square_graph (hs : ConstructibleSet S) :
    ConstructibleSet (graph (fun _ : ι → ℂ ↦ S)) :=
  hs.preimage (f := fun z : ι ⊕ ι → ℂ ↦ z ∘ Sum.inr) (fun _ ↦ PolyOn.coord id _)

theorem square_def (hs : ConstructibleSet S) : ConstructibleSet (square S) :=
  over_def (square_graph hs) hs

theorem square_dim (hs : ConstructibleSet S) (hd : affineDim S ≤ natDim m) :
    affineDim (square S) ≤ natDim (2*m) := by
  rw [two_mul,natDim_add]
  exact ((decomposition _ (square_graph hs)).upper
    (S := S) (fun _ _ ↦ hd)).trans (add_le_add hd le_rfl)

def difference (z : (ι ⊕ ι) ⊕ Unit → ℂ) (i : ι) :=
  z (.inr ()) * (z (.inl (.inl i)) - z (.inl (.inr i)))

omit [Fintype ι] in
theorem difference_poly (i : ι) : PolyOn id (fun z ↦ difference z i) :=
  (PolyOn.coord id (Sum.inr () : (ι ⊕ ι) ⊕ Unit)).mul
    ((PolyOn.coord id (Sum.inl (.inl i) : (ι ⊕ ι) ⊕ Unit)).sub
      (PolyOn.coord id (Sum.inl (.inr i) : (ι ⊕ ι) ⊕ Unit)))

def secants (S : Set (ι → ℂ)) :=
  difference '' {z : (ι ⊕ ι) ⊕ Unit → ℂ | z ∘ Sum.inl ∈ square S}

theorem secants_def (hs : ConstructibleSet S) : ConstructibleSet (secants S) :=
  ((square_def hs).preimage (f := fun z : (ι ⊕ ι) ⊕ Unit → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)).image difference_poly

theorem secants_dim (hs : ConstructibleSet S) (hd : affineDim S ≤ natDim m) :
    affineDim (secants S) ≤ natDim (2*m+1) := by
  unfold secants
  refine (affineDim_polynomial_image _ difference_poly).trans ?_
  rw [affineDim_product,Fintype.card_unit,natDim_add]
  exact add_le_add (square_dim hs hd) le_rfl

omit [Fintype ι] in
theorem smul_sub_mem {x y : ι → ℂ} (hx : x ∈ S) (hy : y ∈ S) (t : ℂ) :
    t • (x-y) ∈ secants S :=
  ⟨Sum.elim (Sum.elim x y) (fun _ ↦ t),⟨hx,hy⟩,rfl⟩

theorem separates_of_finite {P : κ → ι → ℚ} (hf : FiniteFibres (values P) (secants S)) :
    Set.InjOn (values P) S := by
  intro x hx y hy he
  by_contra h
  have hi := Set.infinite_range_of_injective (smul_left_injective ℂ (sub_ne_zero.mpr h))
  apply hi
  refine (hf 0).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨smul_sub_mem hx hy t,by rw [values_smul,values_sub,he,sub_self,smul_zero]⟩

theorem separating_projection (hs : ConstructibleSet S) (hd : affineDim S ≤ natDim m) :
    ∃ P : Fin (2*m+1) → ι → ℚ, Set.InjOn (values P) S := by
  obtain ⟨P,hP⟩ := (finite_projection_iff (secants_def hs) _).mp (secants_dim hs hd)
  exact ⟨P,separates_of_finite hP⟩

end TerminalGeometry.Projection

end

end SeparatingProjection

section LinearCode

/-!
# Modality from a finite list of scalar invariants

Modality at most m is equivalent to the existence of m rational
linear combinations of the coefficients with finite fibres on the
isomorphism classes. With 2m+1 combinations they can be separated.
-/

noncomputable section
open HilbertModality TerminalGeometry.Projection
namespace TerminalGeometry.Parameters

variable {H : HF} {m : ℕ}

abbrev Rows (H : HF) (m : ℕ) := Fin m → Box (radicalDim H) → ℚ

def linearCode (H : HF) (P : Rows H m) (a : Classes H) := values P (code a)

theorem linearCode_twist (H : HF) (P : Rows H m) (σ : ℂ ≃+* ℂ) (a : Classes H) :
    linearCode H P (twistOrder σ H a) = σ ∘ linearCode H P a := by
  funext i
  simp only [linearCode,code_twist,values,Function.comp_apply,map_sum,map_mul,map_ratCast]

theorem linearCode_respects (k : Subfield ℂ) (H : HF) (P : Rows H m) :
    RespectsTwists k (linearCode H P) :=
  fun σ _ ↦ linearCode_twist H P σ

theorem linearCode_fibre (H : HF) (P : Rows H m) (y : Fin m → ℂ) :
    {x ∈ Set.range (code (H := H)) | values P x = y} =
      code '' {a | linearCode H P a = y} := by
  ext x
  exact ⟨fun ⟨⟨a,he⟩,hx⟩ ↦ ⟨a,(congrArg (values P) he).trans hx,he⟩,
    by rintro ⟨a,ha,rfl⟩; exact ⟨Set.mem_range_self a,ha⟩⟩

theorem dim_code_le (H : HF) (m : ℕ) :
    affineDim (Set.range (code (H := H))) ≤ natDim m ↔ ModalityAtMost H m := by
  rw [ModalityAtMost,← code_modality]
  rcases (Set.range (code (H := H))).eq_empty_or_nonempty with he|hn
  · rw [he,affineDim_empty]
    exact iff_of_true bot_le (by simp [natDim])
  obtain ⟨d,hd⟩ := Fibers.affine_nat hn
  rw [hd,natDim_le_natDim,natDim_le_natDim]
  omega

theorem modality_linear_iff (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ P : Rows H m, ∀ y, {a | linearCode H P a = y}.Finite := by
  rw [← dim_code_le,finite_projection_iff (code_range H)]
  simp only [FiniteFibres,linearCode_fibre,Set.finite_image_iff code_injective.injOn]

theorem modality_bounded_iff (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ (P : Rows H m) (N : ℕ), ∀ y,
      {a | linearCode H P a = y}.Finite ∧ {a | linearCode H P a = y}.ncard ≤ N := by
  rw [← dim_code_le,bounded_projection_iff (code_range H)]
  simp only [linearCode_fibre,Set.finite_image_iff code_injective.injOn,
    Set.ncard_image_of_injective _ code_injective]

theorem separating_code (h : ModalityAtMost H m) :
    ∃ P : Rows H (2*m+1), Function.Injective (linearCode H P) ∧
      ∀ (k : Subfield ℂ) a, valueField k (linearCode H P) a = moduliField k a := by
  obtain ⟨P,hP⟩ := separating_projection (code_range H) ((dim_code_le H m).mpr h)
  have hi : Function.Injective (linearCode H P) :=
    fun _ _ he ↦ code_injective (hP (Set.mem_range_self _) (Set.mem_range_self _) he)
  exact ⟨P,hi,fun k ↦ (linearCode_respects k H P).valueField_eq hi⟩


theorem linearCode_dim {P : Rows H m} (hf : ∀ y, {a | linearCode H P a = y}.Finite) :
    affineDim (Set.range (linearCode H P)) = affineDim (Set.range (code (H := H))) := by
  have h : FiniteFibres (values P) (Set.range (code (H := H))) := by
    intro y
    rw [linearCode_fibre]
    exact (hf y).image _
  rw [show linearCode H P = values P ∘ code from rfl,Set.range_comp]
  exact h.dim (values_graph P) (code_range H)

theorem linearCode_rank {P : Rows H m} (hf : ∀ y, {a | linearCode H P a = y}.Finite)
    (k : Subfield ℂ) (a : Classes H) :
    trSize k (Set.range (linearCode H P a)) = count k a :=
  (linearCode_respects k H P).rank (hf _)

/-- The very same rows compute all relative parameter counts. -/
theorem modality_by_linear_rank (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ P : Rows H m, ∀ (k : Subfield ℂ) (a : Classes H),
      trSize k (Set.range (linearCode H P a)) = count k a := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := (modality_linear_iff H m).mp h
    exact ⟨P,linearCode_rank hP⟩
  rintro ⟨P,hP⟩
  letI := prime_countable
  apply (atMost_of_available (available_countable ⊥ _) H).mpr
  intro a
  rw [← count_le_iff,← hP]
  refine (trSize_le _ (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans ((Set.ncard_univ _).trans (Nat.card_fin m)).le

/-- The degree of a field of definition over the field of values is
bounded uniformly in both the class and the base field. -/
theorem linearCode_descent (h : ModalityAtMost H m) :
    ∃ (P : Rows H m) (D : ℕ), ∀ (k : Subfield ℂ) (a : Classes H),
      let L := valueField k (linearCode H P) a
      ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧
        Descent.HasForm E a ∧ Module.finrank L E ≤ D := by
  obtain ⟨P,N,hP⟩ := (modality_bounded_iff H m).mp h
  refine ⟨P,N * (lawSection (radicalDim H)).bound,fun k a ↦ ?_⟩
  obtain ⟨hf,hb⟩ := hP (linearCode H P a)
  obtain ⟨E,hd,he,hn⟩ := (linearCode_respects k H P).descent hf
  exact ⟨E,hd,he,hn.trans (Nat.mul_le_mul_right _ hb)⟩

end TerminalGeometry.Parameters

end

end LinearCode

section GenericFibre

/-!
# All top orbits meet one finite fibre

A conjugation-equivariant map to m-space with finite fibres sends
a class of parameter count m to an independent tuple. Conversely
the fibre over any independent tuple meets all these orbits. Its
intersection with an orbit has cardinality given by the relative
degree of the field of moduli.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {H : HF} {m : ℕ} {k : Subfield ℂ} {a b : Classes H}
  {f : Classes H → Fin m → ℂ} {u : Fin m → ℂ}

theorem classOrbit_eq_iff :
    classOrbit k a = classOrbit k b ↔ b ∈ classOrbit k a := by
  rw [← (Set.image_injective.mpr code_injective).eq_iff,code_classOrbit,code_classOrbit,
    conjugates_eq_iff,← code_classOrbit]
  simp [Set.mem_image,code_injective.eq_iff]

theorem Fixes.classOrbit_eq {σ : ℂ ≃+* ℂ} (h : Fixes k ∅ σ) (a : Classes H) :
    classOrbit k (twistOrder σ H a) = classOrbit k a :=
  (classOrbit_eq_iff.mpr ⟨σ,h,rfl⟩).symm

theorem RespectsTwists.orbit_fibre (h : RespectsTwists k f) (a : Classes H) :
    classOrbit k a ∩ {b | f b = f a} = classOrbit (valueField k f a) a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨σ,hσ,rfl⟩,he⟩
    exact ⟨σ,h.fixes.mpr ⟨hσ,he⟩,rfl⟩
  rintro _ ⟨σ,hσ,rfl⟩
  obtain ⟨hs,he⟩ := h.fixes.mp hσ
  exact ⟨⟨σ,hs,rfl⟩,he⟩

theorem RespectsTwists.fibre_degree (h : RespectsTwists k f)
    (hf : {b | f b = f a}.Finite) :
    Module.finrank (valueField k f a) (moduliExtension (valueField k f a) a) =
      (classOrbit k a ∩ {b | f b = f a}).ncard := by
  rw [h.orbit_fibre]
  exact (classOrbit_degree (hf.subset (h.classOrbit_subset a))).2

theorem RespectsTwists.independent_iff (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (a : Classes H) :
    AlgebraicIndependent k (f a) ↔ count k a = m := by
  rw [← tuple_rank_iff,h.rank (hf _)]

theorem RespectsTwists.top_orbits (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    orbitsAt k H m = classOrbit k '' {a | f a = u} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨σ,hσ,he⟩ := conjugate_independent ((h.independent_iff hf a).mpr ha) hu
    exact ⟨_,(h σ hσ a).trans he,hσ.classOrbit_eq a⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,(h.independent_iff hf a).mp (by rwa [show f a = u from ha]),rfl⟩

theorem RespectsTwists.generic_finite (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    (orbitsAt k H m).Finite ∧ (orbitsAt k H m).ncard ≤ {a | f a = u}.ncard := by
  rw [h.top_orbits hf hu]
  exact ⟨(hf _).image _,Set.ncard_image_le (hf _)⟩

theorem RespectsTwists.generic_nonempty (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    (∃ a, f a = u) ↔ ModalityExactly H m := by
  have hav := (available_tuple k m).mpr ⟨u,hu⟩
  rw [modality_by_orbits H hav,and_iff_right (h.generic_finite hf hu).1,
    h.top_orbits hf hu,Set.image_nonempty]
  rfl

theorem modality_by_finite_map (H : HF) (hav : Available k m) :
    ModalityAtMost H m ↔ ∃ f : Classes H → Fin m → ℂ,
      RespectsTwists k f ∧ ∀ y, {a | f a = y}.Finite := by
  constructor
  · intro hm
    obtain ⟨P,hP⟩ := (modality_linear_iff H _).mp hm
    exact ⟨_,linearCode_respects k H P,hP⟩
  rintro ⟨f,h,hf⟩
  obtain ⟨u,hu⟩ := (available_tuple k m).mp hav
  exact (modality_atMost_by_orbits H hav).mpr (h.generic_finite hf hu).1

end TerminalGeometry.Parameters

end

end GenericFibre

section ClassOrbitDimension

/-!
# Geometric meaning of the number of parameters of an individual algebra

Taking all conjugates adds the same number to the law and presentation
dimensions. Their dimensions are those of the actual unions of orbits,
equivalently those of the corresponding closures.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} (k : Subfield ℂ) (a : Classes H)

theorem code_classOrbit_dim :
    affineDim (code '' classOrbit k a) = natDim (count k a) := by
  rw [code_classOrbit,conjugates_dimension,code_rank]

theorem classOrbit_law :
    lawDim (laws (classOrbit k a)) = natDim (tableMax k a) := by
  have hs : classOrbit k a ⊆ stratum H (orbitDimension a) := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact hσ.dimension a
  rw [laws_dimension hs,code_classOrbit_dim,tableMax,Nat.add_comm,natDim_add]

theorem classOrbit_presentation :
    familyDimension (classOrbit k a) = natDim (count k a + fiberDimension a) := by
  have he := classOrbit_law k a
  rw [family_shift,tableMax,orbit_shift,← Nat.add_assoc,natDim_add (_ + _)] at he
  exact add_natDim_injective _ he

end TerminalGeometry.Parameters

end

end ClassOrbitDimension
