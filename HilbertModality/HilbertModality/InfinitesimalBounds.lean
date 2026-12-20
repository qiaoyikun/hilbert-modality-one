import HilbertModality.FiniteLabels

/-! A rank-one lifting criterion for the upper bound and a direct test for polynomial laws. -/
noncomputable section
namespace HilbertModality.Infinitesimal
open Module Fibers Rows
variable {H : HF} {ι : Type} {r d : ℕ}

section
open FamilyComparison

theorem coordinate {T : Set (LawIndex d → ℂ)} (ht : ConstructibleSet T)
    (hf : ∀ x, (T ∩ orbit d x).Finite) (i : LawIndex d) :
    ∃ C : Set ℂ, C.Finite ∧ ∀ β : Law d, lawCoordinates β ∈ T →
      ∀ D : ℂ →+ ℂ, Leibniz D → Kills D C → Velocity β D →
        D (lawCoordinates β i) = 0 := by
  let K := LawIndex d
  let pr := fun z : K ⊕ K → ℂ ↦ Sum.elim (z ∘ Sum.inl) (fun _ : Unit ↦ z (.inr i))
  let U := graph (orbit d) ∩ (fun z : K ⊕ K → ℂ ↦ z ∘ Sum.inr) ⁻¹' T
  have hu : ConstructibleSet U :=
    (orbit_def _).inter (ht.preimage (fun j ↦ PolyOn.coord id _))
  have hv : ConstructibleSet (pr '' U) := hu.image (f := pr) (by
    rintro (j|_)
    · exact PolyOn.coord id _
    exact PolyOn.coord id _)
  obtain ⟨C,hC,h⟩ := fixed hv
  refine ⟨C,hC,?_⟩
  intro β hb D hD hd v
  let O := lawCoordinates '' lawOrbit β
  have ho : O.Nonempty := ⟨_,β,lawOrbit_refl β,rfl⟩
  apply h O ho _ _ D hD hd
  · rintro _ ⟨γ,hγ,rfl⟩
    obtain ⟨g,hg⟩ := lawOrbit_symm hγ
    obtain ⟨f,hf',ha⟩ := (v.pull g hg).arc hD
    exact ⟨lawCoordinates ∘ f,hf'.mono fun t ht ↦ ⟨_,lawOrbit_trans hγ ht,rfl⟩,ha⟩
  rintro _ ⟨γ,hγ,rfl⟩
  refine ⟨((hf (lawCoordinates γ)).image (fun x ↦ x i)).subset ?_,?_⟩
  · rintro y ⟨w,⟨hw,hw'⟩,he⟩
    have hu : w ∘ Sum.inl = lawCoordinates γ := funext fun j ↦ congrFun he (.inl j)
    exact ⟨_,⟨hw',hu ▸ (show w ∘ Sum.inr ∈ orbit d (w ∘ Sum.inl) from hw)⟩,
      congrFun he (.inr ())⟩
  refine ⟨Sum.elim (lawCoordinates γ) (lawCoordinates β),⟨?_,hb⟩,rfl⟩
  change lawCoordinates β ∈ orbit d (lawCoordinates γ)
  rw [orbit_coord]
  exact ⟨_,lawOrbit_symm hγ,rfl⟩

end

def Linked (x : ι → ℂ) (C : Set ℂ) : Prop :=
  ∀ D E : ℂ →+ ℂ, Leibniz D → Leibniz E → Kills D C → Kills E C →
  ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a * D (x i) + b * E (x i) = 0

section
variable [Fintype ι] {P : Set (ι → ℂ)} {C : Set ℂ}

theorem thin (hp : ConstructibleSet P) (h : ∀ x ∈ P, Linked x C)
    (hc : C.Finite) (i : ι) (a : Vec 1) (he : ∃ E : ℂ →+ ℂ, Leibniz E ∧
      Kills E C ∧ E (a 0) = 1) : (slice P (fun _ : Fin 1 ↦ i) a).Finite := by
  let f := Sum.elim a (Subtype.val : C → ℂ)
  letI : Countable C := hc.countable.to_subtype
  have hs : ConstructibleSet (slice P (fun _ : Fin 1 ↦ i) a) := by
    apply (slice_def hp (fun _ : Fin 1 ↦ i)).preimage (f := fun z ↦ Sum.elim a z)
    rintro (j|j)
    · exact PolyOn.const _ (a j)
    exact PolyOn.coord id j
  apply finite_of_static hs f
  rintro x ⟨hx,hi⟩ D hD hd
  obtain ⟨E,hE,he,he'⟩ := he
  obtain ⟨u,v,hu,hl⟩ := h x hx D E hD hE (fun b hb ↦ hd (.inr ⟨b,hb⟩)) he
  have hc' : x i = a 0 := congrFun hi 0
  have ha : D (a 0) = 0 := hd (.inl 0)
  have hv := hl i
  rw [hc',ha,he',mul_zero,mul_one,zero_add] at hv
  intro j
  have hh := hl j
  rw [hv,zero_mul,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (hu.resolve_right (not_not.mpr hv))

end

theorem dim_linked [Fintype ι] {P : Set (ι → ℂ)} {C : Set ℂ}
    (hp : ConstructibleSet P) (hc : C.Finite) (h : ∀ x ∈ P, Linked x C) :
    affineDim P ≤ natDim 1 := by
  letI : Countable C := hc.countable.to_subtype
  obtain ⟨N,hN,hn⟩ := separate (Subtype.val : C → ℂ)
  let T := fun i ↦ slice P (fun _ : Fin 1 ↦ i)
  let F := fun (i : ι) (x : ι → ℂ) ↦ x ∘ (fun _ : Fin 1 ↦ i)
  let U := fun i ↦ {a | affineDim (T i a) = natDim 0}
  have ht (i) : ConstructibleSet (graph (T i)) := slice_def hp _
  have hu (i) : ConstructibleSet (U i) := (decomposition _ (ht i)).stratum _
  let W := P \ ⋃ i, F i ⁻¹' U i
  have hw : ConstructibleSet W :=
    hp.diff (constructible_iUnion fun i ↦ (hu i).preimage (fun _ ↦ PolyOn.coord id i))
  have ha : W.Finite := by
    apply finite hw hN
    rintro x ⟨hx,hx'⟩ i
    by_contra he
    obtain ⟨E,hE,hc',he'⟩ := hn _ he
    apply hx'
    apply Set.mem_iUnion.mpr
    refine ⟨i,le_antisymm (affineDim_le_zero_of_finite (thin hp h hc i (F i x)
      ⟨E,hE,fun y hy ↦ hc' ⟨y,hy⟩,he'⟩)) ?_⟩
    exact (affineDim_singleton x).ge.trans (affineDim_mono
      (Set.singleton_subset_iff.mpr ⟨hx,rfl⟩))
  let V := fun i ↦ {x | ∃ a ∈ U i, x ∈ T i a}
  have hv (i) : affineDim (V i) ≤ natDim 1 :=
    Motion.projection (k := 0) (T i) (ht i) (U i)
      ((ringKrullDim_quotient_le _).trans (krull_polynomial 1).le)
      (fun a h ↦ le_of_eq h)
  rcases P.eq_empty_or_nonempty with e|hp'
  · rw [e];simp
  obtain ⟨i,hi⟩ := max_cover hp' (Option.elim · W V) (by
    intro x hx
    by_cases he : x ∈ W
    · exact ⟨none,he⟩
    have hh : x ∈ ⋃ i, F i ⁻¹' U i := Classical.byContradiction fun hh ↦ he ⟨hx,hh⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    exact ⟨some i,F i x,hi,hx,rfl⟩)
  apply hi.trans
  cases i with
  | none => exact (affineDim_le_zero_of_finite ha).trans (natDim_le_natDim.mpr (by decide))
  | some i => exact hv i

section
variable {D E : ℂ →+ ℂ} {β γ : Law d}

theorem Leibniz.linear (hD : Leibniz D) (hE : Leibniz E) (a b : ℂ) :
    Leibniz (a • D + b • E) := by
  intro x y
  simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul,hD x y,hE x y]
  ring

/-- Among any two directions, a nontrivial combination lifts to the algebra. -/
def Bound (β : Law d) :=
  ∀ D E : ℂ →+ ℂ, Leibniz D → Leibniz E →
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ Nonempty (Velocity β (a • D + b • E))

theorem Bound.pull (h : Bound γ) (hg : γ ∈ lawOrbit β) : Bound β := by
  obtain ⟨g,he⟩ := hg
  intro D E hD hE
  obtain ⟨a,b,h,⟨v⟩⟩ := h D E hD hE
  exact ⟨a,b,h,⟨v.pull g he⟩⟩

open FamilyComparison in
theorem upper (h : ∀ β ∈ X H, Bound β) : ModalityAtMost H 1 := by
  rintro ⟨j,_,hj⟩
  obtain ⟨T,hs,ht,hd,hf⟩ := transversal (orbit_def _) (stratum_def H j) orbit_eq orbit_symm
    (stratum_invariant H j) (stratum_dim H j) hj
  choose C hC hc using coordinate ht hf
  suffices hl : affineDim T ≤ natDim 1 from
    absurd (natDim_le_natDim.mp (hd.trans hl)) (by decide)
  apply dim_linked ht (Set.finite_iUnion hC)
  intro x hx D E hD hE hd he
  obtain ⟨β,hβ,rfl⟩ := hs hx
  obtain ⟨a,b,hab,⟨v⟩⟩ := h β hβ.1 D E hD hE
  refine ⟨a,b,hab,fun i ↦ hc i β hx _ (hD.linear hE a b) ?_ v⟩
  intro t ht
  have hm := Set.mem_iUnion_of_mem (s := C) i ht
  change a * D t + b * E t = 0
  rw [hd t hm,he t hm,mul_zero,mul_zero,add_zero]

end

theorem fromLaw [Fintype ι] {P : Set (ι → ℂ)} {f : (ι → ℂ) → Law (radicalDim H)}
    (hp : ConstructibleSet P) (hf : ∀ x ∈ P, f x ∈ X H)
    (he : ∀ i, PolyOn id (fun x ↦ lawCoordinates (f x) i))
    (hr : natDim r ≤ affineDim P)
    (hs : ∀ x ∈ P, ∀ D : ℂ →+ ℂ, Leibniz D → Velocity (f x) D → ∀ i, D (x i) = 0) :
    ModalityAtLeast H r := by
  apply FamilyComparison.modality_of_parameters (k := 0) hp hf _ _ hr
  · intro i
    obtain ⟨p,hp⟩ := he i
    exact ⟨p,fun x _ ↦ hp x⟩
  intro β _
  have h : ConstructibleSet {x | x ∈ P ∧ f x ∈ lawOrbit β} := by
    let g := fun x ↦ Sum.elim (lawCoordinates β) (lawCoordinates (f x))
    have hu := (FamilyComparison.orbit_def _).preimage (f := g) (by
      rintro (i|i)
      · exact PolyOn.const _ _
      exact he i)
    convert hp.inter hu using 1
    ext x
    change _ ∧ _ ↔ x ∈ P ∧ lawCoordinates (f x) ∈ FamilyComparison.orbit _ (lawCoordinates β)
    rw [FamilyComparison.orbit_coord]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_,h,rfl⟩,?_⟩
    rintro ⟨δ,hδ,h⟩
    exact lawCoordinates_injective h ▸ hδ
  apply affineDim_le_zero_of_finite
  apply finite_of_static h (lawCoordinates β)
  rintro x ⟨hx,hor⟩ D hD he
  obtain ⟨g,hg⟩ := lawOrbit_symm hor
  exact hs x hx D hD ((basic hD he).pull g hg)
end HilbertModality.Infinitesimal
