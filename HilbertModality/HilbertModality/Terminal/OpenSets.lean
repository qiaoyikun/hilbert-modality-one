import HilbertModality.Terminal.Coordinates
import Mathlib.Algebra.MvPolynomial.Eval

section ModalityByIdeals

/-!
# Bounding modality by counting coefficients of an ideal

A bound throughout any nonempty open part of an orbit allows one to
deduct its full dimension. The open part can depend on the class.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

variable {H : HF} {a : Classes H} {U : Set (Space H)}
variable (k : Subfield ℂ) [Countable k]

theorem count_le_on_open (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) (m : ℕ) :
    count k a ≤ m ↔ ∀ p ∈ fiber a ∩ U, idealRank k p ≤ m + fiberDimension a := by
  constructor
  · intro hm p hp
    exact (rank_bounds k hp.1).1.2.trans (Nat.add_le_add_right hm _)
  intro h
  obtain ⟨p,hp,he⟩ := (local_ranks k ho hn (count k a + fiberDimension a)).mpr
    ⟨⟨Nat.le_add_right _ _,le_rfl⟩,available_countable k _⟩
  exact Nat.le_of_add_le_add_right (he.symm.trans_le (h p hp))

theorem modality_by_ideals (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔
      ∀ p : Space H, idealRank k p ≤ m + fiberDimension (classOf p) := by
  rw [atMost_iff k]
  constructor
  · intro h p
    exact (rank_bounds k (a := classOf p) (p := p) rfl).1.2.trans
      (Nat.add_le_add_right ((count_le_iff k _).mpr (h _)) _)
  intro h a
  obtain ⟨p,hp,he⟩ := maximal_rank k a
  have hu := h p
  rw [he,show classOf p = a from hp] at hu
  exact (count_le_iff k _).mp (Nat.le_of_add_le_add_right hu)

theorem modality_by_open_ideals (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∀ a : Classes H, ∃ U : Set (Space H), IsOpen U ∧
      (fiber a ∩ U).Nonempty ∧ ∀ p ∈ fiber a ∩ U, idealRank k p ≤ m + fiberDimension a := by
  rw [atMost_iff k]
  constructor
  · intro h a
    have he : (fiber a ∩ Set.univ).Nonempty := by rw [Set.inter_univ]; exact fiber_nonempty a
    exact ⟨_,isOpen_univ,he,(count_le_on_open k isOpen_univ he m).mp
      ((count_le_iff k a).mpr (h a))⟩
  intro h a
  obtain ⟨_,ho,hn,hu⟩ := h a
  exact (count_le_iff k a).mp ((count_le_on_open k ho hn m).mpr hu)

end TerminalGeometry.Presentation

end

end ModalityByIdeals

section GeneratorChange

/-!
# Input parameters with a prescribed radical law
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Presentation

variable {H : HF} {t : Param H} {p : Space H} {b : Locus H}

theorem Maps.change (h : Maps t p) (he : ofLaw t.b = ofLaw b) :
    ∃ s : Param H, Maps s p ∧ s.b = b := by
  obtain ⟨g,hg⟩ := (ofLaw_eq_iff _ _).mp he
  let L := g.toLinearMap.comp t.L
  have hc : Compatible H b.val L := by
    intro x hx y hy
    change g (t.L (x*y)) = b.val (g (t.L x)) (g (t.L y))
    rw [t.compat x hx y hy,hg]
  have hs : Function.Surjective (wide H L) := by
    rw [wide_surjective_iff]
    intro w
    obtain ⟨x,hx,hv⟩ := (wide_surjective_iff _ _).mp h.surj (g.symm w)
    exact ⟨x,hx,show g (t.L x) = w by rw [hv,g.apply_symm_apply]⟩
  have hk (x) : wide H L x = 0 ↔ x ∈ p.J := by
    rw [← h.kernel,wide_eq_zero_iff,wide_eq_zero_iff]
    exact and_congr_right' (map_eq_zero_iff g g.injective)
  obtain ⟨J,hp,hJ⟩ := compatible_presents b.property hc hs
  have : J = p.J := Ideal.ext fun x ↦ (hJ x).symm.trans (hk x)
  subst J
  exact ⟨⟨b,L,hc⟩,⟨hp,hs,hk⟩,rfl⟩

theorem param_of_law (he : classOf p = ofLaw b) :
    ∃ s : Param H, Maps s p ∧ s.b = b := by
  obtain ⟨t,ht⟩ := has_param p
  exact ht.change (ht.class_eq.symm.trans he)

end TerminalGeometry.Presentation

end

end GeneratorChange

section GeneratorDescent

/-!
# A generator tuple over the ground field gives an invariant ideal
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters
namespace TerminalGeometry.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} {t : Param H} {p : Space H} {k : Subfield ℂ}

theorem truncAut_plus (σ : ℂ ≃+* ℂ) (x : Trunc H) :
    truncAut σ H x ∈ plusIdeal H ↔ x ∈ plusIdeal H := by
  have he := truncAut_power σ H 1
  rw [pow_one] at he
  exact (congrArg (truncAut σ H x ∈ ·) he).symm.to_iff.trans (mem_map_equiv _)

theorem Param.commutes (t : Param H) (σ : ℂ ≃+* ℂ)
    (hl : conjugate σ t.b.val = t.b.val)
    (hg : ∀ i, σ (generatorData t.L i) = generatorData t.L i) (x : Trunc H) :
    t.L (truncAut σ H x) = twist σ _ (t.L x) := by
  let M : BottomMap H := (twist σ (Fin (radicalDim H))).symm.toLinearMap.comp
    (t.L.comp (truncTwist σ H).toLinearMap)
  have he (z) : twist σ _ (M z) = t.L (truncAut σ H z) :=
    (twist σ _).apply_symm_apply _
  have hc : Compatible H t.b.val M := by
    intro a ha b hb
    apply (twist σ _).injective
    rw [he,← conjugate_mul,hl,he,he,map_mul,
      t.compat _ ((truncAut_plus σ _).mpr ha) _ ((truncAut_plus σ _).mpr hb)]
  have hf (i : Option (Fin (embDim H))) : M (i.elim 1 (varT H)) = t.L (i.elim 1 (varT H)) := by
    have hi : truncAut σ H (i.elim 1 (varT H)) = i.elim 1 (varT H) := by
      cases i with
      | none => exact map_one _
      | some j => exact truncAut_var σ j
    apply (twist σ _).injective
    rw [he,hi]
    exact funext fun j ↦ (hg (i,j)).symm
  have hm := hc.ext t.compat (fun i ↦ hf (some i)) (hf none)
  rw [← he,hm]

theorem Maps.stable (h : Maps t p) (hb : Set.range (lawCoordinates t.b.val) ⊆ k)
    (hg : Set.range (generatorData t.L) ⊆ k) : StableOver k p := by
  intro σ hσ
  have hl : conjugate σ t.b.val = t.b.val := by
    apply lawCoordinates_injective
    rw [coord_conjugate]
    exact funext fun i ↦ hσ.1 _ (hb (Set.mem_range_self i))
  refine (point_fixed_iff _ _).mpr fun x ↦ ?_
  rw [← h.kernel,← h.kernel,wide_eq_zero_iff,wide_eq_zero_iff,truncAut_plus,
    t.commutes σ hl (fun i ↦ hσ.1 _ (hg (Set.mem_range_self i))),
    map_eq_zero_iff _ (twist σ _).injective]

end TerminalGeometry.Presentation

end

end GeneratorDescent

section RadicalCoordinates

/-!
# A radical table over the original coefficient field

For any defining unital table, take radical parts and select a basis.
No compatibility of the given unit coordinates with that basis is assumed.
-/

noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Descent
namespace TerminalGeometry.Parameters

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} {a : Classes H} {d : ℕ} {k : Subfield ℂ}

theorem transported_coord (B : Basis (Fin d) ℂ (Vec d)) (β : Law d) (i j l : Fin d) :
    lawCoordinates (TerminalGeometry.transport B.equivFun β) (i,j,l) = B.repr (β (B i) (B j)) l := by
  have he (r : Fin d) : B.equivFun.symm (basisVector r) = B r := by
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext s
    by_cases h : r = s
    · subst s
      simp [Basis.equivFun_self,basisVector]
    simp [Basis.equivFun_self,basisVector,h,Pi.single_eq_of_ne (Ne.symm h)]
  change B.equivFun (β (B.equivFun.symm (basisVector i)) (B.equivFun.symm (basisVector j))) l = _
  rw [he,he,Basis.equivFun_apply]

theorem fixed_coordinate {A : LocalModel} {β : Law d} (F : RadicalFrame A β)
    (B : Basis (Fin d) ℂ (Vec d)) (σ : ℂ ≃+* ℂ)
    (e : A.carrier ≃ₛₗ[(σ : ℂ →+* ℂ)] A.carrier)
    (hb : ∀ i, e (F.f (B i)) = F.f (B i)) {v : Vec d} (hv : e (F.f v) = F.f v)
    (l : Fin d) : σ (B.repr v l) = B.repr v l := by
  let c := fun i ↦ σ (B.repr v i)
  have he : (∑ i, c i • B i) = v := by
    apply F.inj
    calc
      _ = e (F.f (∑ i, B.repr v i • B i)) := by
        simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,hb]
        rfl
      _ = _ := by rw [B.sum_repr,hv]
  exact (congrFun (B.repr_sum_self c) l).symm.trans (congrArg (fun x ↦ B.repr x l) he)

theorem radical_basis_of_form {R : Type} [CommRing R] [Algebra R ℂ] (ha : HasForm R a)
    (hk : ∀ r, algebraMap R ℂ r ∈ k) :
    ∃ B : Basis (Fin (radicalDim H)) ℂ (Vec (radicalDim H)),
      ∀ i j l, B.repr ((rep a).val (B i) (B j)) l ∈ k := by
  obtain ⟨t,C,hC⟩ := ha.record
  obtain ⟨F⟩ := RadicalFrame.nonempty (rep_models a)
  have hs : Submodule.span ℂ (Set.range (F.coord ∘ C)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,C.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr fun v ↦ ⟨_,F.coord_f v⟩
  have hd : finrank ℂ (Vec (radicalDim H)) = radicalDim H := by simp [Vec]
  obtain ⟨j,B,hB⟩ := Presentation.select_basis _ hs hd
  refine ⟨B,fun r s l ↦ fixed_iff_mem.mp fun σ hσ ↦ ?_⟩
  have hm := twistOn_mul σ C (fun i j l ↦ algebraMap R ℂ (t.2 i j l)) hC
    (fun i j l ↦ hσ.1 _ (hk _))
  have hb (i) : twistOn σ C (F.f (B i)) = F.f (B i) := by
    rw [hB]
    exact radPart_fixed σ F _ hm (twistOn_basis σ C (j i))
  exact fixed_coordinate F B σ _ hb (by rw [F.mul,hm,hb,hb]) l

theorem form_iff_radical_table :
    HasForm k a ↔ ∃ x ∈ tablesOf a, Set.range x ⊆ k := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := radical_basis_of_form (k := k) h (fun r ↦ r.property)
    rw [tablesOf_eq]
    refine ⟨_,⟨_,transport_mem B.equivFun _,rfl⟩,?_⟩
    rintro _ ⟨⟨i,j,l⟩,rfl⟩
    rw [transported_coord]
    exact hB i j l
  exact fun ⟨_,hx,hk⟩ ↦ form_of_table hx hk

end TerminalGeometry.Parameters

end

end RadicalCoordinates

section GridAvoidance

/-!
# Avoiding fewer than |k| polynomial equations

Given a nonzero value for each polynomial, successively make the
coordinates of the witnesses agree. At each step each equation excludes
only finitely many choices, even for singular infinite cardinals.
-/

noncomputable section
open Cardinal MvPolynomial
namespace TerminalGeometry.Coordinates

variable {ι κ : Type}

theorem outside {K : Type} [Infinite K] (hκ : #κ < #K)
    (s : κ → Set K) (hs : ∀ j, (s j).Finite) : ∃ t, ∀ j, t ∉ s j := by
  have h : #(⋃ j, s j) < #K := by
    cases finite_or_infinite κ with
    | inl h =>
      exact (lt_aleph0_iff_set_finite.mpr (Set.finite_iUnion hs)).trans_le (aleph0_le_mk K)
    | inr h =>
      apply lt_of_le_of_lt (mk_iUnion_le s)
      have hl : (⨆ j, #(s j)) ≤ ℵ₀ :=
        ciSup_le' fun j ↦ (lt_aleph0_iff_set_finite.mpr (hs j)).le
      exact lt_of_le_of_lt (mul_le_mul_left' hl _) (by rwa [mk_mul_aleph0_eq])
  by_contra! he
  rw [Set.eq_univ_of_forall (fun t ↦ Set.mem_iUnion.mpr (he t)),mk_univ] at h
  exact (lt_irrefl _) h

theorem one_variable [DecidableEq ι] (i : ι) (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, Polynomial.eval t q = eval (Function.update x i t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,fun t ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun t ↦ by simp [ha,hb]⟩
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    by_cases h : j = i
    · exact ⟨a * Polynomial.X,fun t ↦ by simp [ha,h]⟩
    exact ⟨a * Polynomial.C (x j),fun t ↦ by simp [ha,h]⟩

variable {K : Type} (c : K ↪ ℂ) (p : κ → MvPolynomial ι ℂ)

theorem forbidden [DecidableEq ι] (i : ι) {x : ι → ℂ} {q : MvPolynomial ι ℂ}
    (hx : eval x q ≠ 0) :
    {t : K | eval (Function.update x i (c t)) q = 0}.Finite := by
  obtain ⟨f,hf⟩ := one_variable i x q
  have hn : f ≠ 0 := by
    intro he
    specialize hf (x i)
    exact hx (by simpa [he] using hf.symm)
  apply ((Polynomial.finite_setOf_isRoot hn).preimage
    c.injective.injOn).subset
  intro t ht
  exact (hf (c t)).trans ht

variable [Infinite K]

theorem simultaneous (hκ : #κ < #K) (hp : ∀ j, ∃ x, eval x (p j) ≠ 0)
    (s : Finset ι) : ∃ y : ι → K,
      ∀ j, ∃ x, eval x (p j) ≠ 0 ∧ ∀ i ∈ s, x i = c (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t⟩ := (inferInstance : Nonempty K)
    refine ⟨fun _ ↦ t,fun j ↦ ?_⟩
    obtain ⟨x,hx⟩ := hp j
    exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    choose x hx he using hy
    obtain ⟨t,ht⟩ := outside hκ _ (fun j ↦ forbidden c i (hx j))
    refine ⟨Function.update y i t,fun j ↦
      ⟨Function.update (x j) i (c t),ht j,?_⟩⟩
    intro l hl
    by_cases h : l = i
    · subst l
      simp only [Function.update_self]
    simpa [h] using he j l ((Finset.mem_insert.mp hl).resolve_left h)

theorem grid [Fintype ι] (hκ : #κ < #K) (hp : ∀ j, ∃ x, eval x (p j) ≠ 0) :
    ∃ y : ι → K, ∀ j, eval (fun i ↦ c (y i)) (p j) ≠ 0 := by
  obtain ⟨y,hy⟩ := simultaneous c p hκ hp Finset.univ
  refine ⟨y,fun j ↦ ?_⟩
  obtain ⟨x,hx,he⟩ := hy j
  rwa [← show x = (fun i ↦ c (y i)) from funext fun i ↦ he i (Finset.mem_univ i)]

end TerminalGeometry.Coordinates

end

end GridAvoidance

section GeneratorGrid

/-!
# Simultaneous rational presentations of a single algebra

One law over the field suffices for the whole presentation orbit.
The opens may involve arbitrary complex coefficients.
-/

noncomputable section
open HilbertModality TerminalGeometry.Parameters MvPolynomial Cardinal
namespace TerminalGeometry.Presentation

variable {H : HF} {a : Classes H} {k : Subfield ℂ}

theorem generator_condition (b : Locus H) (hb : ofLaw b = a)
    {U : Set (Space H)} (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) :
    ∃ P : MvPolynomial (GeneratorIndex H) ℂ, (∃ x, eval x P ≠ 0) ∧
      ∀ s : Param H, s.b = b → eval (generatorData s.L) P ≠ 0 →
        ∃ J, Maps s J ∧ J ∈ U := by
  obtain ⟨J,hJ,hU⟩ := hn
  obtain ⟨t,ht,he⟩ := param_of_law ((show classOf J = a from hJ).trans hb.symm)
  obtain ⟨R,hR,h⟩ := open_pullback ho ht hU
  obtain ⟨P,hp⟩ := fix_law b.val R
  have heval (s : Param H) (hs : s.b = b) :
      eval (input s) R = eval (generatorData s.L) P := by
    unfold input
    rw [hs]
    exact hp _
  exact ⟨P,⟨_,(heval t he).symm.trans_ne hR⟩,fun s hs hv ↦ h s ((heval s hs).trans_ne hv)⟩

theorem stable_grid (ha : Descent.HasForm k a) {κ : Type} (hκ : #κ < #k)
    (U : κ → Set (Space H)) (ho : ∀ j, IsOpen (U j))
    (hn : ∀ j, (fiber a ∩ U j).Nonempty) :
    ∃ p ∈ fiber a, StableOver k p ∧ ∀ j, p ∈ U j := by
  rcases isEmpty_or_nonempty κ with he|hh
  · obtain ⟨p,hp,hs⟩ := stable_of_form ha
    exact ⟨p,hp,hs,fun j ↦ isEmptyElim j⟩
  obtain ⟨j⟩ := hh
  obtain ⟨x,hx,hk⟩ := form_iff_radical_table.mp ha
  rw [tablesOf_eq] at hx
  obtain ⟨β,hβ,rfl⟩ := hx
  let b : Locus H := ⟨β,orbit_subset a hβ⟩
  have hb : ofLaw b = a := ((eq_ofLaw_iff _ _).mpr hβ).symm
  choose P hp h using fun i ↦ generator_condition b hb (ho i) (hn i)
  obtain ⟨v,hv⟩ := Coordinates.grid (K := k) ⟨Subtype.val,Subtype.val_injective⟩ P hκ hp
  obtain ⟨s,hs,hg⟩ := vary b (fun i ↦ (v i : ℂ))
  choose q hq hm using fun i ↦ h i s hs (by rw [hg]; exact hv i)
  refine ⟨q j,(hq j).class_eq.trans ((congrArg ofLaw hs).trans hb),?_,?_⟩
  · apply (hq j).stable
    · rw [hs]; exact hk
    rw [hg]
    rintro _ ⟨i,rfl⟩
    exact (v i).property
  intro i
  rw [(hq j).unique (hq i)]
  exact hm i

end TerminalGeometry.Presentation

end

end GeneratorGrid

section GraphGrid

/-!
# Simultaneous rational points on an invariant affine graph

The open conditions may have arbitrary complex coefficients.
-/

noncomputable section
open Cardinal MvPolynomial HilbertModality
namespace TerminalGeometry.Coordinates

variable {ι κ : Type} {S : Set (ι → ℂ)} {d : ℕ} (g : Graph S d)

include g in
theorem Graph.simultaneous (k : Subfield ℂ) (hκ : #κ < #k)
    (hs : ∀ σ : ℂ ≃+* ℂ, ∀ z ∈ S, σ ∘ z ∈ S)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ i, ∃ z ∈ S, eval z (p i) ≠ 0) :
    ∃ z ∈ S, Set.range z ⊆ k ∧ ∀ i, eval z (p i) ≠ 0 := by
  choose q hq using fun i ↦ PolyOn.eval g.poly (p i)
  have hn (i) : ∃ y, eval y (q i) ≠ 0 := by
    obtain ⟨z,hz,hz'⟩ := hp i
    refine ⟨z ∘ g.j,(hq i _).symm.trans_ne ?_⟩
    exact (congrArg (fun v ↦ eval v (p i)) (g.recover hz)).trans_ne hz'
  obtain ⟨y,hy⟩ := grid (⟨Subtype.val,Subtype.val_injective⟩ : k ↪ ℂ) q hκ hn
  exact ⟨_,g.mem _,g.over k hs y,fun i ↦ (hq i _).trans_ne (hy i)⟩

end TerminalGeometry.Coordinates

end

end GraphGrid

section RationalChart

/-!
# A fixed word chart sees every nonempty open

The affine projection graph of a terminal chart is equivariant in
word coordinates. We can use a single graph for many open conditions.
-/

noncomputable section
open HilbertModality Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
variable {u : Marks H} (a : Entry u)

include h a in
theorem coordinate_graph :
    Nonempty (Coordinates.Graph (Set.range (chartCoords (u := u))) (r * lastSize H)) := by
  have := finiteDimensional_trunc H
  letI : AddCommGroup (h.Complement a) := (LinearMap.ker (h.restrict a)).addCommGroup
  rw [← h.parameter_dim a]
  exact Coordinates.affine_graph _ _ (h.chartLinear_injective a) (h.chart_affine a)

theorem conjugate_graph (w : QuotIndex H → Word H) (σ : ℂ ≃+* ℂ) :
    ∀ z ∈ Set.range (chartCoords (u := wordValue H ∘ w)),
      σ ∘ z ∈ Set.range (chartCoords (u := wordValue H ∘ w)) := by
  rintro _ ⟨b,rfl⟩
  have he := b.norm.twisted σ
  rw [show truncAut σ H ∘ (wordValue H ∘ w) = wordValue H ∘ w from
    funext fun i ↦ truncAut_word σ (w i)] at he
  exact ⟨⟨_,_,he⟩,funext (twistChart_coords σ b.q)⟩

include h a in
theorem chart_open_condition {U : Set (Space H)} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ p : ChartPoly H, (∃ z ∈ Set.range (chartCoords (u := u)), eval z p ≠ 0) ∧
      ∀ b : Entry u, eval (chartCoords b) p ≠ 0 → b.point ∈ U := by
  have hb : (basic u 1).Nonempty := ⟨a.point,a.q,a.norm,by simp⟩
  obtain ⟨x,_,⟨q,hq,_⟩,hx⟩ := h.irreducible.2 _ _ (basic_open u 1) hu
    (by rwa [Set.univ_inter]) (by rwa [Set.univ_inter])
  let b : Entry u := ⟨x,q,hq⟩
  obtain ⟨p,hp,hp'⟩ := (open_iff_chart _).mp hu u b hx
  exact ⟨p,⟨_,Set.mem_range_self b,hp⟩,hp'⟩

open Cardinal

include h in
theorem stable_intersection (k : Subfield ℂ) {κ : Type} (hκ : #κ < #k)
    (U : κ → Set (Space H)) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    ∃ x : Space H, StableOver k x ∧ ∀ i, x ∈ U i := by
  obtain ⟨x⟩ := h.exists_space
  obtain ⟨π,w,B,_,hb⟩ := word_chart (p := x) rfl
  let a : Entry (wordValue H ∘ w) := ⟨x,_,hb⟩
  obtain ⟨g⟩ := h.coordinate_graph a
  choose p hp hu using fun i ↦ h.chart_open_condition a (ho i) (hn i)
  obtain ⟨_,⟨b,rfl⟩,hk,hv⟩ := g.simultaneous k hκ (conjugate_graph w) p hp
  exact ⟨b.point,b.norm.stable_iff.mpr hk,fun i ↦ hu i b (hv i)⟩

end TerminalGeometry.Terminal.Shape

end

end RationalChart

section SharedCoefficients

/-!
# Comparing polynomial tests over the coordinates already identified

After aligning part of two tuples one may use the field generated by
the matching coordinates as coefficient field. Clear each denominator
on both tuples at once.
-/

noncomputable section
open MvPolynomial
namespace TerminalGeometry.Parameters

variable {ι : Type} (k : Subfield ℂ) {x y : ι → ℂ}

def matchingField (x : ι → ℂ) (s : Finset ι) : Subfield ℂ :=
  (IntermediateField.adjoin k (Set.range (fun i : s ↦ x i.val))).toSubfield

theorem matching_mem (x : ι → ℂ) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    x i ∈ matchingField k x s :=
  IntermediateField.subset_adjoin k _ ⟨⟨i,hi⟩,rfl⟩

theorem matching_base (x : ι → ℂ) (s : Finset ι) : k ≤ matchingField k x s :=
  fun z hz ↦ (IntermediateField.adjoin k _).algebraMap_mem ⟨z,hz⟩

def Coupled (x y : ι → ℂ) (u v : ℂ) : Prop :=
  ∃ p q : MvPolynomial ι k,
    aeval x q ≠ 0 ∧ aeval y q ≠ 0 ∧ aeval x p = u * aeval x q ∧ aeval y p = v * aeval y q

variable {k} {u v u' v' : ℂ}

theorem Coupled.add (h : Coupled k x y u v) (g : Coupled k x y u' v') :
    Coupled k x y (u+u') (v+v') := by
  obtain ⟨p,q,hx,hy,ex,ey⟩ := h
  obtain ⟨a,b,fx,fy,gx,gy⟩ := g
  refine ⟨p*b+a*q,q*b,by rw [map_mul]; exact mul_ne_zero hx fx,
    by rw [map_mul]; exact mul_ne_zero hy fy,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ex,gx]
    ring
  rw [map_add,map_mul,map_mul,map_mul,ey,gy]
  ring

theorem Coupled.mul_X (h : Coupled k x y u v) (i : ι) :
    Coupled k x y (u * x i) (v * y i) := by
  obtain ⟨p,q,hx,hy,ex,ey⟩ := h
  refine ⟨p * X i,q,hx,hy,?_,?_⟩
  · rw [map_mul,aeval_X,ex,mul_right_comm]
  rw [map_mul,aeval_X,ey,mul_right_comm]

variable {s : Finset ι}

theorem coupled_constant (h : ∀ i ∈ s, x i = y i) (z : matchingField k x s) :
    Coupled k x y z z := by
  let f (i : s) := i.val
  have he : y ∘ f = x ∘ f := funext fun i ↦ (h i.val i.property).symm
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_range_iff k (x ∘ f) (z : ℂ)).mp z.property
  by_cases hq : aeval (x ∘ f) q = 0
  · have hz : (z : ℂ) = 0 := by rw [eq,hq,div_zero]
    exact ⟨0,1,by simp [hz]⟩
  refine ⟨rename f p,rename f q,?_⟩
  simp only [aeval_rename,he]
  exact ⟨hq,hq,((eq_div_iff hq).mp eq).symm,((eq_div_iff hq).mp eq).symm⟩

theorem coupled_eval (h : ∀ i ∈ s, x i = y i) (i : ι) (p : Polynomial (matchingField k x s)) :
    Coupled k x y (Polynomial.aeval (x i) p) (Polynomial.aeval (y i) p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C,Polynomial.aeval_C]
    exact coupled_constant h c
  | add p q hp hq =>
    rw [map_add,map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul (Polynomial.aeval (x i)),map_mul (Polynomial.aeval (y i)),
      Polynomial.aeval_X,Polynomial.aeval_X]
    exact ih.mul_X i

end TerminalGeometry.Parameters

end

end SharedCoefficients

section AlgebraicConjugates

/-!
# Minimal polynomials and conjugacy in the complex numbers

For an algebraic element, equality of minimal polynomials suffices:
the isomorphism of simple extensions extends to an automorphism of ℂ.
-/

noncomputable section
open Polynomial
namespace TerminalGeometry.Parameters

variable {L : Subfield ℂ} {x y : ℂ}

theorem minpoly_eq_iff_conjugate (hx : IsAlgebraic L x) :
    minpoly L x = minpoly L y ↔ ∃ σ, Fixes L ∅ σ ∧ σ x = y := by
  constructor
  · intro he
    let E := IntermediateField.adjoin L {x}
    let F := IntermediateField.adjoin L {y}
    letI : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    letI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
    let φ : E →ₐ[L] ℂ := F.val.comp (minpoly.algEquiv hx he).toAlgHom
    obtain ⟨σ,hσ,hφ⟩ := extend_embedding φ
    refine ⟨σ,hσ,(hφ (IntermediateField.AdjoinSimple.gen L x)).trans ?_⟩
    exact congrArg F.val (minpoly.algEquiv_apply hx he)
  rintro ⟨σ,hσ,rfl⟩
  let f : ℂ →ₐ[L] ℂ := ⟨σ.toRingHom,fun r ↦ hσ.1 _ r.property⟩
  exact (minpoly.algHom_eq f f.injective x).symm

/-- Distinct monic irreducible factors, with units and multiplicity removed. -/
def factors (P : Polynomial L) : Set (Polynomial L) :=
  {Q | Q.Monic ∧ Irreducible Q ∧ Q ∣ P}

theorem factors_eq (P : Polynomial L) (hp : P ≠ 0) :
    factors P = minpoly L '' {z : ℂ | aeval z P = 0} := by
  ext Q
  constructor
  · rintro ⟨hm,hi,hd⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q (degree_pos_of_irreducible hi).ne'
    exact ⟨x,aeval_eq_zero_of_dvd_aeval_eq_zero hd hx,
      (minpoly.eq_of_irreducible_of_monic hi hx hm).symm⟩
  rintro ⟨x,hx,rfl⟩
  have hi : IsIntegral L x := IsAlgebraic.isIntegral ⟨P,hp,hx⟩
  exact ⟨minpoly.monic hi,minpoly.irreducible hi,minpoly.dvd _ _ hx⟩


theorem irreducible_iff_one_factor {P : Polynomial L} (hp : P.Monic) (hs : P.Separable) :
    Irreducible P ↔ (factors P).ncard = 1 := by
  rw [Set.ncard_eq_one]
  constructor
  · intro hi
    refine ⟨P,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hp,hi,dvd_refl _⟩)⟩
    rintro Q ⟨hm,hq,hd⟩
    exact eq_of_monic_of_associated hm hp ((hq.dvd_irreducible_iff_associated hi).mp hd)
  rintro ⟨Q,he⟩
  have hQ : Q ∈ factors P := he.symm ▸ Set.mem_singleton Q
  obtain ⟨_,hq,R,rfl⟩ := hQ
  by_cases hu : IsUnit R
  · exact (associated_mul_unit_right _ _ hu).irreducible hq
  obtain ⟨T,hm,ht,hd⟩ := exists_monic_irreducible_factor R hu
  have ht' : T ∈ factors (Q * R) := ⟨hm,ht,hd.trans (dvd_mul_left R Q)⟩
  rw [he,Set.mem_singleton_iff] at ht'
  subst T
  exact (hq.not_isUnit (hs.squarefree Q (mul_dvd_mul_left _ hd))).elim

end TerminalGeometry.Parameters

end

end AlgebraicConjugates

section TupleConjugacy

/-!
# Conjugacy of tuples is equality of their polynomial relations

Match coordinates successively. The algebraic case uses the minimal
polynomial, the transcendental case uses homogeneity over a subfield.
-/

noncomputable section
open MvPolynomial
namespace TerminalGeometry.Parameters

variable {ι : Type} {k : Subfield ℂ} {x y : ι → ℂ}

def SameRelations (k : Subfield ℂ) (x y : ι → ℂ) : Prop :=
  ∀ p : MvPolynomial ι k, aeval x p = 0 ↔ aeval y p = 0

theorem same_single {K : Subfield ℂ} {u v : ℂ}
    (h : ∀ p : Polynomial K, Polynomial.aeval u p = 0 ↔ Polynomial.aeval v p = 0) :
    ∃ σ, Fixes K ∅ σ ∧ σ u = v := by
  by_cases hu : IsAlgebraic K u
  · apply (minpoly_eq_iff_conjugate hu).mp
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hu.isIntegral)
      ((h _).mp (minpoly.aeval _ _)) (minpoly.monic hu.isIntegral)
  have hv : ¬ IsAlgebraic K v := by
    rintro ⟨p,hp,he⟩
    exact hu ⟨p,hp,(h p).mpr he⟩
  exact conjugate_transcendentals (mt (mem_algebraic_iff K).mp hu)
    (mt (mem_algebraic_iff K).mp hv)

theorem SameRelations.next (he : SameRelations k x y) {s : Finset ι}
    (h : ∀ j ∈ s, x j = y j) (i : ι) :
    ∃ σ, Fixes k ∅ σ ∧ (∀ j ∈ s, σ (x j) = x j) ∧ σ (x i) = y i := by
  have hp (p : Polynomial (matchingField k x s)) :
      Polynomial.aeval (x i) p = 0 ↔ Polynomial.aeval (y i) p = 0 := by
    obtain ⟨f,g,hx,hy,h₁,h₂⟩ := coupled_eval h i p
    simpa only [h₁,h₂,mul_eq_zero,hx,hy,or_false] using he f
  obtain ⟨σ,hσ,hz⟩ := same_single hp
  exact ⟨σ,⟨fun z hz ↦ hσ.1 z (matching_base k x s hz),hσ.2⟩,
    fun j hj ↦ hσ.1 (x j) (matching_mem k x hj),hz⟩

theorem SameRelations.match_on (h : SameRelations k x y) (s : Finset ι) :
    ∃ σ, Fixes k ∅ σ ∧ ∀ i ∈ s, σ (x i) = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Fixes.refl _ _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hσ,hs⟩ := ih
    have he : SameRelations k (σ ∘ x) y := fun p ↦ by
      rw [eval_over_twist hσ,map_eq_zero_iff σ σ.injective,h p]
    obtain ⟨τ,hτ,ht,hi⟩ := he.next (s := s) hs i
    refine ⟨_,hσ.trans hτ,fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact (ht j hj).trans (hs j hj)

theorem conjugate_iff_sameRelations [Fintype ι] :
    y ∈ conjugates k x ↔ SameRelations k x y := by
  constructor
  · rintro ⟨σ,hσ,rfl⟩ p
    rw [eval_over_twist hσ,map_eq_zero_iff σ σ.injective]
  intro h
  obtain ⟨σ,hσ,he⟩ := h.match_on Finset.univ
  exact ⟨σ,hσ,funext fun i ↦ he i (Finset.mem_univ i)⟩

end TerminalGeometry.Parameters

end

end TupleConjugacy

section GenericConjugacy

/-!
# Uniqueness of a dense field-automorphism orbit

Each polynomial in the invariant codes distinguishes a constructible
family of classes. Two dense conjugacy orbits have identical vanishing
tests over the base field and hence coincide.
-/

noncomputable section
open HilbertModality MvPolynomial TerminalGeometry.Moduli TerminalGeometry.Presentation
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)} {a b : Classes H}

theorem dense_test (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (ha : a ∈ S) (hb : b ∈ S) (hda : S ⊆ closure (classOrbit k a))
    (hdb : S ⊆ closure (classOrbit k b))
    {T : Set (Coordinates H)} (ht : DefinedOver k T) (h : code a ∈ T) :
    code b ∈ T := by
  let V := S ∩ code ⁻¹' T
  have hV : Constructible V := hc.inter (constructible_code_test ht.constructible)
  have hm : classOrbit k a ⊆ V := by
    intro c hv
    exact ⟨hs.conjugates_subset ha hv,by
      obtain ⟨σ,hσ,rfl⟩ := hv
      rw [Set.mem_preimage,code_twist]
      exact ht.stable σ hσ _ h⟩
  obtain ⟨_,⟨_,hz⟩,σ,hσ,rfl⟩ := hV.meets_dense hi Set.inter_subset_left
    (hda.trans (closure_mono hm)) (hs.conjugates_subset hb) hdb
  rw [Set.mem_preimage,code_twist] at hz
  have he := ht.stable σ.symm hσ.symm _ hz
  rwa [show σ.symm ∘ σ ∘ code b = code b from funext fun i ↦ σ.symm_apply_apply _] at he

theorem dense_unique (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (ha : a ∈ S) (hb : b ∈ S) (hda : S ⊆ closure (classOrbit k a))
    (hdb : S ⊆ closure (classOrbit k b)) :
    classOrbit k a = classOrbit k b := by
  rw [← (Set.image_injective.mpr code_injective).eq_iff,code_classOrbit,code_classOrbit,
    conjugates_eq_iff,conjugate_iff_sameRelations]
  exact fun p ↦ ⟨dense_test hs hc hi ha hb hda hdb (.eqn p),
    dense_test hs hc hi hb ha hdb hda (.eqn p)⟩

theorem generic_unique (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (ha : a ∈ S) (hb : b ∈ S)
    (hda : natDim (tableMax k a) = lawDim (laws S))
    (hdb : natDim (tableMax k b) = lawDim (laws S)) :
    classOrbit k a = classOrbit k b :=
  dense_unique hs hc hi ha hb ((hs.dense_iff hi ha).mpr hda) ((hs.dense_iff hi hb).mpr hdb)

end TerminalGeometry.Parameters

end

end GenericConjugacy

section ConjugateOpens

/-!
# Conjugates of an open set of classes

Saturating an open set under field automorphisms fixing k gives
a k-invariant open. Finitely many translates suffice.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli TopologicalSpace
namespace TerminalGeometry.Parameters

variable {H : HF} (k : Subfield ℂ) (U : Set (Classes H))

abbrev OverBase (k : Subfield ℂ) := {σ : ℂ ≃+* ℂ // Fixes k ∅ σ}

def conjugatesOpen : Set (Classes H) :=
  ⋃ σ : OverBase k, twistOrder σ.val H ⁻¹' U

theorem subset_conjugatesOpen : U ⊆ conjugatesOpen k U := by
  intro a ha
  refine Set.mem_iUnion.mpr ⟨⟨RingEquiv.refl ℂ,Fixes.refl k ∅⟩,?_⟩
  have he : twistOrder (RingEquiv.refl ℂ) H a = a := code_injective (code_twist _ _)
  exact Set.mem_preimage.mpr (he.symm ▸ ha)

theorem fixed_conjugatesOpen : FixedFamily k ∅ (conjugatesOpen k U) := by
  intro σ hσ a ha
  obtain ⟨τ,ht⟩ := Set.mem_iUnion.mp ha
  let ρ : OverBase k := ⟨_,hσ.symm.trans τ.property⟩
  refine Set.mem_iUnion.mpr ⟨ρ,?_⟩
  have he : twistOrder ρ.val H (twistOrder σ H a) = twistOrder τ.val H a := by
    apply code_injective
    rw [code_twist,code_twist,code_twist]
    exact funext fun i ↦ congrArg τ.val (σ.symm_apply_apply (code a i))
  rwa [Set.mem_preimage,he]

variable {U}

theorem isOpen_conjugatesOpen (hu : IsOpen U) : IsOpen (conjugatesOpen k U) :=
  isOpen_iUnion fun σ ↦ hu.preimage (continuous_twistOrder σ.val H)

theorem finite_conjugatesOpen (hu : IsOpen U) :
    ∃ t : Finset (OverBase k), ∀ a ∈ conjugatesOpen k U,
      ∃ σ : t, twistOrder σ.val.val H a ∈ U := by
  obtain ⟨t,ht⟩ := (NoetherianSpace.isCompact (conjugatesOpen k U)).elim_finite_subcover
    (fun σ : OverBase k ↦ twistOrder σ.val H ⁻¹' U)
    (fun σ ↦ hu.preimage (continuous_twistOrder _ _)) Set.Subset.rfl
  refine ⟨t,fun a ha ↦ ?_⟩
  obtain ⟨σ,hσ,he⟩ := Set.mem_iUnion₂.mp (ht ha)
  exact ⟨⟨σ,hσ⟩,he⟩

open Cardinal

private theorem finite_factor {X Y : Type 1} {I : Type} [Finite I] [Infinite X]
    (f : X → I × Y) (hf : Function.Injective f) : #X ≤ #Y := by
  haveI : Infinite Y := by
    by_contra h
    letI := not_infinite_iff_finite.mp h
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite X) (Finite.of_injective f hf)
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_prod,lift_uzero]
  exact (mul_le_mul_right'
    ((lift_lt_aleph0.mpr (lt_aleph0_of_finite I)).le.trans (aleph0_le_mk Y)) _).trans_eq
    (mul_eq_self (aleph0_le_mk Y))

theorem conjugates_card {S : Set (Classes H)} (hs : FixedFamily k ∅ S) (hu : IsOpen U)
    {Y : Type*} [Infinite Y] (h : Nonempty (↥(conjugatesOpen k U ∩ S) ≃ Y)) :
    Nonempty (↥(U ∩ S) ≃ Y) := by
  obtain ⟨e⟩ := h
  let X := ↥(conjugatesOpen k U ∩ S)
  letI : Infinite X := Infinite.of_injective e.symm e.symm.injective
  obtain ⟨t,ht⟩ := finite_conjugatesOpen k hu
  choose σ hσ using fun x : X ↦ ht x.val x.property.1
  let f : X → t × ↥(U ∩ S) := fun x ↦
    ⟨σ x,_,hσ x,hs _ (σ x).val.property _ x.property.2⟩
  have hf : Function.Injective f := by
    intro x y he
    have hl : σ x = σ y := congrArg Prod.fst he
    have hr : twistOrder (σ x).val.val H x.val = twistOrder (σ y).val.val H y.val :=
      congrArg (fun p ↦ p.2.val) he
    rw [hl] at hr
    exact Subtype.ext ((twistOrder _ _).injective hr)
  have he : #↥(U ∩ S) = #X := le_antisymm
    (mk_le_mk_of_subset (Set.inter_subset_inter (subset_conjugatesOpen k U) Set.Subset.rfl))
    (finite_factor f hf)
  exact (Cardinal.eq.mp he).map (·.trans e)

end TerminalGeometry.Parameters

end

end ConjugateOpens

section AlgebraicPoints

/-!
# Algebraic points on any infinite constructible set stable over k

The upper bound counts tuples of algebraic numbers over k. For
the lower bound one coordinate takes all but finitely many values
of k. Each corresponding fibre contains an algebraic point.
-/

noncomputable section
open HilbertModality Cardinal
namespace TerminalGeometry.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {S : Set (ι → ℂ)} {B : Set ℂ}

theorem zero_card_le (k : Subfield ℂ) (S : Set (ι → ℂ)) :
    #↥{x ∈ S | trSize k (Set.range x) = 0} ≤ #k := by
  let U := {x ∈ S | trSize k (Set.range x) = 0}
  let f : U → ι → {z : ℂ // IsAlgebraic k z} := fun x i ↦
    ⟨x.val i,(mem_algebraic_iff k).mp
      ((trSize_zero_iff k (Set.finite_range _)).mp x.property.2 (Set.mem_range_self i))⟩
  have hf : Function.Injective f := fun _ _ e ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun e i))
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_fintype ι,Algebraic.cardinalMk_of_infinite]
  exact power_nat_le (aleph0_le_mk _)

theorem Stable.algebraic_fibre (h : Stable k B S) (hb : B ⊆ fieldOf k ∅)
    (hc : ConstructibleSet S) (i : ι) {t : ℂ} (ht : t ∈ k)
    (he : t ∈ (fun x ↦ x i) '' S) :
    ∃ x ∈ S, trSize k (Set.range x) = 0 ∧ x i = t := by
  let T := S ∩ {x | x i = t}
  have hs : Stable k B T := by
    rintro σ hσ x ⟨hx,hxt⟩
    exact ⟨h σ hσ _ hx,(congrArg σ hxt).trans (hσ.1 t ht)⟩
  have hd : ConstructibleSet T := hc.inter (constructible_eq (PolyOn.coord id i) (PolyOn.const id t))
  obtain ⟨y,hy,ey⟩ := he
  obtain ⟨x,⟨hx,ex⟩,ha⟩ := hs.algebraic_point hd ⟨y,hy,ey⟩
  have hl : fieldOf k B ≤ fieldOf k ∅ := fieldOf_le hb
  exact ⟨x,hx,(trSize_zero_iff k (Set.finite_range x)).mpr (ha.trans hl),ex⟩

theorem Stable.zero_equiv (h : Stable k B S) (hb : B ⊆ fieldOf k ∅)
    (hc : ConstructibleSet S) (hi : S.Infinite) :
    Nonempty (↥{x ∈ S | trSize k (Set.range x) = 0} ≃ k) := by
  obtain ⟨i,ht⟩ := cofinite_coordinate hc hi
  let T := ((fun x ↦ x i) '' S)ᶜ
  let U := (k : Set ℂ) \ T
  have hi' : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  letI : Infinite U := Set.infinite_coe_iff.mpr (hi'.diff ht)
  have he (u : U) := h.algebraic_fibre hb hc i u.property.1 (not_not.mp u.property.2)
  choose f hf hz fe using he
  let g : U → {x ∈ S | trSize k (Set.range x) = 0} := fun u ↦ ⟨f u,hf u,hz u⟩
  have hg : Function.Injective g := by
    intro u v huv
    have e : f u = f v := congrArg Subtype.val huv
    exact Subtype.ext ((fe u).symm.trans ((congrFun e i).trans (fe v)))
  apply Cardinal.eq.mp
  have hu := aleph0_le_mk U
  refine le_antisymm (zero_card_le _ _) (le_trans ?_ (mk_le_of_injective hg))
  exact (le_mk_diff_add_mk (k : Set ℂ) T).trans_eq (add_eq_left hu (ht.countable.le_aleph0.trans hu))


theorem Stable.positive_equiv (h : Stable k ∅ S) {r : ℕ} (hr : 0 < r)
    (hn : ∃ x ∈ S, trSize k (Set.range x) = r) :
    Nonempty (↥{x ∈ S | trSize k (Set.range x) = r} ≃ ℂ) := by
  obtain ⟨x,hx,rfl⟩ := hn
  apply Cardinal.eq.mp
  refine le_antisymm ((mk_set_le _).trans ?_) (h.many hx hr)
  rw [mk_arrow,lift_id,lift_id,mk_fintype ι]
  exact power_nat_le (aleph0_le_mk _)

/-- An injective family of coordinates identifies parameter levels with
the corresponding point ranks in its image. -/
def rankEquiv {A : Type*} {c : A → ι → ℂ} {p : A → ℕ}
    (hi : Function.Injective c) (hp : ∀ x, trSize k (Set.range (c x)) = p x)
    (U : Set A) (r : ℕ) :
    ↥{x ∈ U | p x = r} ≃ ↥{y ∈ c '' U | trSize k (Set.range y) = r} := by
  apply Set.BijOn.equiv c
  refine ⟨fun x hx ↦ ⟨⟨x,hx.1,rfl⟩,(hp x).trans hx.2⟩,hi.injOn,?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,(hp x).symm.trans h⟩,rfl⟩


theorem positive_dimension_iff (hc : ConstructibleSet S) :
    natDim 1 ≤ affineDim S ↔ S.Infinite := by
  refine ⟨fun h hf ↦ ?_,fun hi ↦ ?_⟩
  · exact Nat.not_succ_le_zero 0 (natDim_le_natDim.mp (h.trans (affineDim_le_zero_of_finite hf)))
  obtain ⟨K,hK,hs⟩ := countable_base hc
  obtain ⟨i,ht⟩ := cofinite_coordinate hc hi
  obtain ⟨z,hz,h⟩ := (available_countable K (trSize K ∅ + 1)).avoid Set.finite_empty ht
  obtain ⟨x,hx,ex⟩ := not_not.mp hz
  have hp : 0 < trSize K (Set.range x) := by
    refine Nat.pos_of_ne_zero fun he ↦ h ?_
    exact (trSize_zero_iff K (Set.finite_range _)).mp he ⟨i,ex⟩
  exact (natDim_le_natDim.mpr hp).trans (hs.point_bound hc hx)

end TerminalGeometry.Parameters

end

end AlgebraicPoints

section ParameterMultiplicity

/-!
# Counting classes by transcendence degree of definition

Every attained positive level has size continuum. On an infinite
constructible family stable over k, the zero level has size |k|.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {B : Set ℂ} {S : Set (Classes H)} {r j : ℕ}

/-- The classes with exactly r parameters on the j-th stratum. -/
def level (k : Subfield ℂ) (H : HF) (j r : ℕ) : Set (Classes H) :=
  {a ∈ Moduli.stratum H j | count k a = r}

theorem FixedFamily.zero_equiv (h : FixedFamily k B S) (hb : B ⊆ fieldOf k ∅)
    (hc : Moduli.Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | count k a = 0} ≃ k) := by
  obtain ⟨e⟩ := h.code_stable.zero_equiv hb (code_constructible_iff.mpr hc)
    (hi.image code_injective.injOn)
  exact ⟨(rankEquiv code_injective (code_rank k) S 0).trans e⟩

theorem FixedFamily.positive_equiv (h : FixedFamily k ∅ S) (hr : 0 < r)
    (hn : ∃ a ∈ S, count k a = r) :
    Nonempty (↥{a ∈ S | count k a = r} ≃ ℂ) := by
  obtain ⟨e⟩ := h.code_stable.positive_equiv hr (by simpa only
    [Set.exists_mem_image,code_rank] using hn)
  exact ⟨(rankEquiv code_injective (code_rank k) S r).trans e⟩

theorem stratum_continuum_over (k : Subfield ℂ) (hr : 0 < r)
    (hd : natDim (j+r) ≤ lawDim (Xstratum H j)) (ha : Available k r) :
    Nonempty (level k H j r ≃ ℂ) :=
  (fixed_stratum k H j).positive_equiv hr ((stratum_over k H j r).mp ⟨hd,ha⟩)

theorem stratum_continuum (k : Subfield ℂ) [Countable k] (hr : 0 < r)
    (hd : natDim (j+r) ≤ lawDim (Xstratum H j)) :
    Nonempty (level k H j r ≃ ℂ) :=
  stratum_continuum_over k hr hd (available_countable k r)

theorem finite_stratum (k : Subfield ℂ) (hf : (Moduli.stratum H j).Finite) (a : Classes H)
    (ha : a ∈ Moduli.stratum H j) : count k a = 0 := by
  by_contra hz
  obtain ⟨e⟩ := (fixed_stratum k H j).positive_equiv (Nat.pos_of_ne_zero hz) ⟨a,ha,rfl⟩
  have hs : {b ∈ Moduli.stratum H j | count k b = count k a}.Finite := hf.subset fun _ h ↦ h.1
  letI := hs.to_subtype
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ) (Finite.of_equiv _ e)

theorem stratum_algebraic_over (k : Subfield ℂ)
    (hd : natDim (j+1) ≤ lawDim (Xstratum H j)) :
    Nonempty (level k H j 0 ≃ k) := by
  apply (fixed_stratum k H j).zero_equiv (Set.empty_subset _) (Moduli.constructible_stratum H j)
  intro hf
  have h := ((code_stratum_iff H j 1).mpr hd).trans (affineDim_le_zero_of_finite (hf.image code))
  exact Nat.not_succ_le_zero 0 (natDim_le_natDim.mp h)

theorem stratum_algebraic (k : Subfield ℂ) [Countable k]
    (hd : natDim (j+1) ≤ lawDim (Xstratum H j)) :
    Nonempty (level k H j 0 ≃ ℕ) := by
  obtain ⟨e⟩ := stratum_algebraic_over k hd
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

end TerminalGeometry.Parameters

end

end ParameterMultiplicity

section OpenSpectrum

/-!
# Every open part of a fixed irreducible orbit stratum

An arbitrary relatively open condition can involve coefficients outside k.
Replace it by its conjugates. This preserves dimension, and a witness can
be transported back to the original open while keeping its parameter count.
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {j m : ℕ} {S U : Set (Classes H)}

theorem FixedFamily.open_inter (hs : FixedFamily k ∅ S) (U : Set (Classes H)) :
    FixedFamily k ∅ (S ∩ conjugatesOpen k U) :=
  fun σ hσ a ha ↦ ⟨hs σ hσ a ha.1,fixed_conjugatesOpen k U σ hσ a ha.2⟩

theorem FixedFamily.open_equiv (hs : FixedFamily k ∅ S) (hu : IsOpen U)
    {Y : Type*} [Infinite Y]
    (h : Nonempty (↥{a ∈ S ∩ conjugatesOpen k U | count k a = m} ≃ Y)) :
    Nonempty (↥{a ∈ S ∩ U | count k a = m} ≃ Y) := by
  have hT : FixedFamily k ∅ {a ∈ S | count k a = m} := fun σ hσ a ha ↦
    ⟨hs σ hσ a ha.1,(hσ.count_eq a).trans ha.2⟩
  have he (V : Set (Classes H)) : {a ∈ S ∩ V | count k a = m} =
      V ∩ {a ∈ S | count k a = m} := by
    ext
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff]
    tauto
  rw [he] at h ⊢
  exact conjugates_card k hT hu h

variable (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (hj : S ⊆ levelSet H j) (hu : IsOpen U) (hn : (S ∩ U).Nonempty)

include hi hj hu hn in
theorem open_code_dimension (m : ℕ) :
    natDim m ≤ affineDim (code '' (S ∩ U)) ↔ natDim (j+m) ≤ familyDimension S := by
  have hd := (dense_in_iff Set.inter_subset_left hi).mp
    (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 hu hn)
  rw [remove_fiber (Set.inter_subset_left.trans hj),hd]

include hs hc hi hj hu hn

theorem FixedFamily.open_spectrum (m : ℕ) :
    (∃ a ∈ S ∩ U, count k a = m) ↔ natDim (j+m) ≤ familyDimension S ∧ Available k m := by
  have hv := isOpen_conjugatesOpen k hu
  have hl : S ∩ U ⊆ S ∩ conjugatesOpen k U :=
    Set.inter_subset_inter Set.Subset.rfl (subset_conjugatesOpen k U)
  rw [← open_code_dimension hi hj hv (hn.mono hl),
    (hs.open_inter U).code_dimension_iff (hc.inter
      (constructible_locallyClosed hv.isLocallyClosed))]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,hl ha,he⟩
  rintro ⟨a,⟨ha,hv⟩,he⟩
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hv
  exact ⟨_,⟨hs _ σ.property a ha,hσ⟩,(σ.property.count_eq a).trans he⟩

theorem FixedFamily.open_positive (hm : 0 < m) :
    Nonempty (↥{a ∈ S ∩ U | count k a = m} ≃ ℂ) ↔
      natDim (j+m) ≤ familyDimension S ∧ Available k m := by
  rw [← hs.open_spectrum hc hi hj hu hn]
  constructor
  · rintro ⟨e⟩
    exact ⟨_,(e.symm 0).property⟩
  rintro ⟨a,ha,he⟩
  apply hs.open_equiv hu
  exact (hs.open_inter U).positive_equiv hm
    ⟨a,⟨ha.1,subset_conjugatesOpen k U ha.2⟩,he⟩

theorem FixedFamily.open_zero (hd : natDim (j+1) ≤ familyDimension S) :
    Nonempty (↥{a ∈ S ∩ U | count k a = 0} ≃ k) := by
  apply hs.open_equiv hu
  apply (hs.open_inter U).zero_equiv (Set.empty_subset _)
    (hc.inter (constructible_locallyClosed (isOpen_conjugatesOpen k hu).isLocallyClosed))
  have hl := (open_code_dimension hi hj hu hn 1).mpr hd
  apply Set.Infinite.mono (Set.inter_subset_inter Set.Subset.rfl (subset_conjugatesOpen k U))
  intro hf
  exact Nat.not_succ_le_zero 0 (natDim_le_natDim.mp
    (hl.trans (affineDim_le_zero_of_finite (hf.image code))))

end TerminalGeometry.Parameters

end

end OpenSpectrum

section OpenConjugacy

/-!
# Conjugacy orbits meeting an arbitrary open

Record a whole field-automorphism orbit once as soon as it meets
the given open subset, even if the open itself is not invariant.
-/

noncomputable section
open HilbertModality TerminalGeometry.Moduli TerminalGeometry.Presentation
namespace TerminalGeometry.Parameters

variable {H : HF} {k : Subfield ℂ} {j m d : ℕ} {S U : Set (Classes H)}
    (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (hj : S ⊆ levelSet H j) (hu : IsOpen U) (hn : (S ∩ U).Nonempty)

include hs in
theorem FixedFamily.saturate_orbits (U : Set (Classes H)) (m : ℕ) :
    familyOrbits k (S ∩ conjugatesOpen k U) m = familyOrbits k (S ∩ U) m := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,⟨⟨ha,hv⟩,he⟩,rfl⟩
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hv
    exact ⟨_,⟨⟨hs _ σ.property a ha,hσ⟩,(σ.property.count_eq _).trans he⟩,
      σ.property.classOrbit_eq a⟩
  rintro _ ⟨a,⟨⟨ha,hv⟩,he⟩,rfl⟩
  exact ⟨a,⟨⟨ha,subset_conjugatesOpen k U hv⟩,he⟩,rfl⟩

include hs hc hi hj hu hn

theorem FixedFamily.open_below (hd : natDim (j + (m+1)) ≤ familyDimension S)
    (hav : Available k m) :
    Nonempty (familyOrbits k (S ∩ U) m ≃ k) := by
  have hv := isOpen_conjugatesOpen k hu
  have hne := hn.mono (Set.inter_subset_inter Set.Subset.rfl (subset_conjugatesOpen k U))
  rw [← hs.saturate_orbits]
  exact (hs.open_inter U).orbits_equiv
    (hc.inter (constructible_locallyClosed hv.isLocallyClosed))
    ((open_code_dimension hi hj hv hne _).mpr hd) hav

theorem FixedFamily.open_last (hd : familyDimension S = natDim (j+m))
    (hav : Available k m) :
    ∃ a ∈ S ∩ U, count k a = m ∧ familyOrbits k (S ∩ U) m = {classOrbit k a} := by
  obtain ⟨a,ha,hm⟩ := (hs.open_spectrum hc hi hj hu hn m).mpr ⟨hd.ge,hav⟩
  have hfull (b) (hb : b ∈ S) (he : count k b = m) :
      natDim (tableMax k b) = lawDim (laws S) := by
    rw [tableMax,he,orbit_shift,show fiberDimension b = j from hj hb,
      ← Nat.add_assoc,Nat.add_comm m,family_shift,hd,natDim_add (_ + _)]
  refine ⟨a,ha,hm,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨a,⟨ha,hm⟩,rfl⟩)⟩
  rintro _ ⟨b,⟨hb,he⟩,rfl⟩
  exact generic_unique hs hc hi hb.1 ha.1 (hfull b hb.1 he) (hfull a ha.1 hm)

end TerminalGeometry.Parameters

end

end OpenConjugacy

section LocalTopCounts

/-!
# Class counts and conjugacy counts locally on the largest orbits
-/

noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Moduli
namespace TerminalGeometry.Parameters

variable {H : HF} {d m : ℕ} {U : Set (Classes H)}
    (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (k : Subfield ℂ) (hu : IsOpen U) (hn : U.Nonempty)

theorem top_constructible (H : HF) : Constructible (topLevel H) :=
  constructible_locallyClosed (topLevel_open _).isLocallyClosed

include hi hu hn in
theorem meets_top : (topLevel H ∩ U).Nonempty := by
  rw [Set.inter_comm]
  exact (topLevel_dense hi).inter_open_nonempty U hu hn

include hi hd hu hn

theorem local_parameters (m : ℕ) :
    (∃ a ∈ topLevel H ∩ U, count k a = m) ↔
      m ≤ d - maxFiber H ∧ Available k m := by
  rw [(fixed_top k).open_spectrum (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn),topLevel_full hi,hd,natDim_le_natDim]
  have := maxFiber_bound ⟨hi.1.choose⟩ hd
  exact and_congr_left' (by omega)

theorem local_positive (hm : 0 < m) :
    Nonempty (↥{a ∈ topLevel H ∩ U | count k a = m} ≃ ℂ) ↔
      m ≤ d - maxFiber H ∧ Available k m := by
  rw [(fixed_top k).open_positive (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) hm,topLevel_full hi,hd,natDim_le_natDim]
  have := maxFiber_bound ⟨hi.1.choose⟩ hd
  exact and_congr_left' (by omega)

theorem local_zero (hp : maxFiber H < d) :
    Nonempty (↥{a ∈ topLevel H ∩ U | count k a = 0} ≃ k) := by
  refine (fixed_top k).open_zero (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) ?_
  rw [topLevel_full hi,hd,natDim_le_natDim]
  exact hp

theorem local_below (hm : m < d - maxFiber H) (ha : Available k m) :
    Nonempty (familyOrbits k (topLevel H ∩ U) m ≃ k) := by
  refine (fixed_top k).open_below (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) ?_ ha
  rw [topLevel_full hi,hd,natDim_le_natDim]
  omega

theorem local_last (ha : Available k (d - maxFiber H)) :
    ∃ a ∈ topLevel H ∩ U, Dense (classOrbit k a) ∧
      familyOrbits k (topLevel H ∩ U) (d - maxFiber H) = {classOrbit k a} := by
  have he : familyDimension (topLevel H) = natDim (maxFiber H + (d - maxFiber H)) := by
    rw [topLevel_full hi,hd,Nat.add_sub_of_le (maxFiber_bound ⟨hi.1.choose⟩ hd)]
  obtain ⟨a,hx,hm,ho⟩ := (fixed_top k).open_last (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) he ha
  exact ⟨a,hx,(dense_top hi hd k a).mpr ⟨hx.1,hm⟩,ho⟩

end TerminalGeometry.Parameters

end

end LocalTopCounts
