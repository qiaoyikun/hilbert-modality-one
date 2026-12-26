import HilbertModality.Terminal.PencilScores
import Mathlib.Data.List.FinRange

section SegreBinary

/-! Projective equivalence of unordered simple roots, in any finite affine chart. -/
noncomputable section
open HilbertModality
namespace TerminalGeometry.Segre.Four
open scoped Classical

variable {m : ℕ} {u v : Vec m}

def SameRoots (u v : Vec m) :=
  ∃ (σ : Equiv.Perm (Fin m)) (a b c d : ℂ), a*d - b*c ≠ 0 ∧
    (∀ i, a+b*u i ≠ 0) ∧ ∀ i, v (σ i) = move a b c d (u i)

theorem roots_of_match (hu : Function.Injective u) (h : Match (singles u) (singles v)) :
    SameRoots u v := by
  obtain ⟨a,b,c,d,hd,hn,he⟩ := h
  have ha (i) : a+b*u i ≠ 0 := hn (u i,1) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hx (i) : ∃ j, v j = move a b c d (u i) := by
    have hh : (move a b c d (u i),1) ∈ singles v :=
      he.mem_iff.mp (List.mem_map.mpr ⟨(u i,1),List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hh
    exact ⟨j,congrArg Prod.fst hj⟩
  choose f hf using hx
  have hi : Function.Injective f := by
    intro i j hij
    apply hu
    apply (move_inj hd (ha i) (ha j)).mp
    rw [← hf,← hf,hij]
  let σ := Equiv.ofBijective f hi.bijective_of_finite
  exact ⟨σ,a,b,c,d,hd,ha,hf⟩

theorem match_of_roots (h : SameRoots u v) : Match (singles u) (singles v) := by
  obtain ⟨σ,a,b,c,d,hd,hn,he⟩ := h
  refine ⟨a,b,c,d,hd,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hn i
  have hp : moved (singles u) a b c d = singles (v ∘ σ) := by
    rw [moved,singles,List.map_ofFn,singles]
    apply congrArg List.ofFn
    funext i
    refine Prod.ext ?_ rfl
    change move a b c d (u i) = (v ∘ σ) i
    exact (he i).symm
  rw [hp]
  exact σ.ofFn_comp_perm (fun i ↦ (v i,1))

end TerminalGeometry.Segre.Four

end

end SegreBinary

section SegreSimple

/-! Simple spectra, their admissibility and separation from the twelve discrete classes. -/
noncomputable section
open HilbertModality
namespace TerminalGeometry.Segre.Four

open scoped Classical

variable {u v : Vec 4}

theorem distinct_score (hu : Function.Injective u) : score (singles u) = (4,4) := by
  change score [(u 0,1),(u 1,1),(u 2,1),(u 3,1)] = _
  norm_num [hu.eq_iff,Fin.ext_iff]

theorem singles_size (u : Vec 4) : size (singles u) = 4 := rfl

theorem singles_admissible (hu : Function.Injective u) : Admissible (singles u) := by
  change Admissible [(u 0,1),(u 1,1),(u 2,1),(u 3,1)]
  refine ⟨by simp,fun t ↦ ?_⟩
  by_cases he : u 0 = t
  · subst t
    norm_num [hu.eq_iff,Fin.ext_iff]
  simp [he]
  split_ifs <;> omega

def simpleList (hu : Function.Injective u) : Lists 4 :=
  ⟨singles u,singles_admissible hu,singles_size u⟩

def simple (hu : Function.Injective u) : Classes [1,4,2] := (simpleList hu).point

theorem simple_represents (hu : Function.Injective u) : Represents (singles u) (simple hu) :=
  (simpleList hu).represents

theorem simple_ne (hu : Function.Injective u) (i : Fin 12) : simple hu ≠ discrete i := by
  intro he
  have h := (((simple_represents hu).eq_iff (table_represents i)).mp he).score_eq
  rw [distinct_score hu,table_score] at h
  exact repeated_score i (congrArg Prod.snd h.symm)

theorem simple_eq (hu : Function.Injective u) (hv : Function.Injective v) :
    simple hu = simple hv ↔ SameRoots u v :=
  ((simple_represents hu).eq_iff (simple_represents hv)).trans
    ⟨roots_of_match hu,match_of_roots⟩

theorem regular_cases (a : Classes [1,4,2]) :
    a ∉ SingularPencil.locus 4 ↔ (∃ i, a = discrete i) ∨
      ∃ (u : Vec 4) (hu : Function.Injective u), a = simple hu := by
  rw [regular_iff]
  constructor
  · rintro ⟨L,hL⟩
    rcases exhaustive hL.properties.1 hL.properties.2 with ⟨i,h⟩|⟨u,hu,rfl⟩
    · exact .inl ⟨i,(hL.eq_iff (table_represents i)).mpr h⟩
    exact .inr ⟨u,hu,hL.unique (simple_represents hu)⟩
  rintro (⟨i,rfl⟩|⟨u,hu,rfl⟩)
  · exact ⟨_,table_represents i⟩
  exact ⟨_,simple_represents hu⟩

end TerminalGeometry.Segre.Four

end

end SegreSimple

section SegreParameter

/-! Use the root configuration itself. The equality test already divides out
permutations and all projective changes that keep the four roots finite. -/
noncomputable section
open HilbertModality
namespace TerminalGeometry.Segre.Four

abbrev Configuration := {u : Vec 4 // Function.Injective u}
def generic (u : Configuration) : Classes [1,4,2] := simple u.property

theorem generic_eq (u v : Configuration) :
    generic u = generic v ↔ SameRoots u.val v.val := simple_eq u.property v.property

theorem generic_ne (t : Configuration) (i : Fin 12) : generic t ≠ discrete i := simple_ne _ i

theorem regular_classes (a : Classes [1,4,2]) :
    a ∉ SingularPencil.locus 4 ↔ (∃ i, a = discrete i) ∨ ∃ t, a = generic t := by
  rw [regular_cases]
  exact or_congr Iff.rfl ⟨fun ⟨u,hu,h⟩ ↦ ⟨⟨u,hu⟩,h⟩,fun ⟨t,h⟩ ↦ ⟨_,t.property,h⟩⟩

end TerminalGeometry.Segre.Four

end

end SegreParameter

section SegreLabels

/-! The complement of four distinct roots on the two quaternary pencil profiles. -/
noncomputable section
open HilbertModality TerminalGeometry.SymSq
namespace TerminalGeometry.Segre.Four

open SingularPencil SingularPencil.FourVariables

abbrev Core := Fin 12 ⊕ Fin 9

def singularPoint (i : Fin 9) : Classes [1,4,2] := (diagram (nine.enum i)).val

theorem point_in_locus (i : Fin 9) : singularPoint i ∈ locus 4 :=
  (FourVariables.diagram (nine.enum i)).property

theorem singular_iff (x : Classes [1,4,2]) :
    x ∈ locus 4 ↔ ∃ i, x = singularPoint i := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := diagram.surjective ⟨x,h⟩
    exact ⟨v.idx,congrArg Subtype.val hv.symm⟩
  rintro ⟨i,rfl⟩
  exact point_in_locus _

theorem singular_injective : Function.Injective singularPoint :=
  fun _ _ h ↦ nine.enum.injective (diagram.injective (Subtype.ext h))

def fixedPoint : Core → Classes [1,4,2] := Sum.elim discrete singularPoint

theorem discrete_regular (i : Fin 12) : discrete i ∉ locus 4 := (table_represents i).regular
theorem generic_regular (t : Configuration) : generic t ∉ locus 4 := (simple_represents _).regular

theorem fixed_injective : Function.Injective fixedPoint := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (discrete_injective h)
  · exact (discrete_regular i ((show discrete i = singularPoint j from h).symm ▸
      point_in_locus j)).elim
  · exact (discrete_regular j ((show singularPoint i = discrete j from h) ▸
      point_in_locus i)).elim
  exact congrArg Sum.inr (singular_injective h)

theorem generic_ne_fixed (t : Configuration) (i : Core) : generic t ≠ fixedPoint i := by
  rcases i with i|i
  · exact generic_ne t i
  exact fun he ↦ generic_regular t (he.symm ▸ point_in_locus i)

theorem full (x : Classes [1,4,2]) :
    (∃ i, x = fixedPoint i) ∨ ∃ t, x = generic t := by
  by_cases h : x ∈ locus 4
  · obtain ⟨i,hi⟩ := (singular_iff x).mp h
    exact .inl ⟨.inr i,hi⟩
  rcases (regular_classes x).mp h with ⟨i,hi⟩|h'
  · exact .inl ⟨.inl i,hi⟩
  exact .inr h'

theorem complement :
    (Set.range generic)ᶜ = Set.range fixedPoint := by
  ext x
  constructor
  · intro h
    rcases full x with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · exact Set.mem_range_self _
    exact False.elim (h (Set.mem_range_self t))
  rintro ⟨i,rfl⟩ ⟨t,he⟩
  exact generic_ne_fixed t i he

theorem repeated_iff (a : Classes [1,4,2]) :
    a ∈ (Set.range generic)ᶜ ∧ a ∉ locus 4 ↔ a ∈ Set.range discrete := by
  constructor
  · rintro ⟨hn,hr⟩
    rcases (regular_classes a).mp hr with ⟨i,rfl⟩|⟨t,rfl⟩
    · exact Set.mem_range_self _
    exact False.elim (hn (Set.mem_range_self t))
  rintro ⟨i,rfl⟩
  exact ⟨fun ⟨t,he⟩ ↦ generic_ne t i he,discrete_regular i⟩

theorem repeated_count :
    Nat.card {a : Classes [1,4,2] // a ∈ (Set.range generic)ᶜ ∧ a ∉ locus 4} = 12 := by
  convert Nat.card_congr (Equiv.ofInjective discrete discrete_injective).symm |>.trans
    (Nat.card_fin 12) using 2
  exact congrArg Subtype (funext fun x ↦ propext (repeated_iff x))

theorem counts :
    Nat.card ↥((Set.range generic)ᶜ) = 21 ∧
    Nat.card ↥((Set.range (polar ∘ generic))ᶜ) = 21 := by
  have hc : Nat.card ↥((Set.range generic)ᶜ) = 21 := by
    rw [complement,← Nat.card_congr (Equiv.ofInjective fixedPoint fixed_injective)]
    simp [Core,Nat.card_sum]
  have e : ↥((Set.range generic)ᶜ) ≃ ↥((Set.range (polar ∘ generic))ᶜ) :=
    polar.toEquiv.subtypeEquiv fun x ↦ by
      change (x ∉ Set.range generic) ↔ polar x ∉ Set.range (polar ∘ generic)
      simp [Set.mem_range,polar.injective.eq_iff]
  exact ⟨hc,(Nat.card_congr e.symm).trans hc⟩


theorem ternary_count : Nat.card (Classes [1,3,2]) = 8 :=
  (Nat.card_congr Pencils.outputDiagram.toEquiv.symm).trans Fixed.pencils.vertices

theorem score_complete {a b : Classes [1,4,2]} {L M : Blocks ℂ}
    (h : Represents L a) (k : Represents M b)
    (ha : a ∉ Set.range generic) (hb : b ∉ Set.range generic) :
    a = b ↔ score L = score M := by
  refine ⟨fun he ↦ ((h.eq_iff k).mp he).score_eq,fun he ↦ ?_⟩
  obtain ⟨i,rfl⟩ := (repeated_iff a).mp ⟨ha,h.regular⟩
  obtain ⟨j,rfl⟩ := (repeated_iff b).mp ⟨hb,k.regular⟩
  have hi := (((table_represents i).eq_iff h).mp rfl).score_eq
  have hj := ((k.eq_iff (table_represents j)).mp rfl).score_eq
  rw [table_score] at hi hj
  exact congrArg discrete (score_injective (hi.trans (he.trans hj)))

end TerminalGeometry.Segre.Four

end

end SegreLabels
