import HilbertModality.HigherModalityBounds

/-! Dimension bounds from polynomial families of inverse systems. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r k d : ℕ}

/-- Counting parameters of a constructibly varying law. On any stratum the
graph of the chosen law has the same dimension as its projection. -/
theorem count_graph [Fintype ι] {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}
    (hp : ConstructibleSet P) (T : Relation ι (LawIndex (radicalDim H)))
    (ht : ConstructibleSet (graph T))
    (hm : ∀ x ∈ P, ∃ B : Model H (R x), T x = {lawCoordinates B.law})
    (hd : natDim (r+k) ≤ affineDim P)
    (hs : ∀ y ∈ P, ∀ C : Model H (R y), ∃ U, affineDim U ≤ natDim k ∧
      ∀ x ∈ P, ∀ B : Model H (R x), Arrow B C → x ∈ U) : ModalityAtLeast H r := by
  let f := fun z : ι ⊕ LawIndex (radicalDim H) → ℂ ↦ lawOfCoordinates (z ∘ Sum.inr)
  have hv (z) (hz : z ∈ overSet T P) : ∃ B : Model H (R (z ∘ Sum.inl)), f z = B.law := by
    obtain ⟨B,hB⟩ := hm _ hz.1
    have hy := hz.2
    rw [hB,Set.mem_singleton_iff] at hy
    exact ⟨B,by rw [show f z = lawOfCoordinates (z ∘ Sum.inr) from rfl,hy,
      lawOfCoordinates_lawCoordinates]⟩
  have ht' (x) (hx : x ∈ P) : affineDim (T x) = natDim 0 := by
    obtain ⟨B,hB⟩ := hm x hx
    rw [hB,affineDim_singleton]
  refine FamilyComparison.modality_of_parameters (f := f) (k := k)
    (over_def ht hp) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨B,hB⟩ := hv z hz
    exact hB.symm ▸ B.mem
  · intro i
    exact ⟨MvPolynomial.X (.inr i),fun z _ ↦ by
      simp [f,lawCoordinates_lawOfCoordinates]⟩
  · intro β _
    by_cases h : ∃ y ∈ P, ∃ C : Model H (R y), C.law ∈ lawOrbit β
    · obtain ⟨y,hy,C,hC⟩ := h
      obtain ⟨U,hU,hx⟩ := hs y hy C
      have hsub : {z | z ∈ overSet T P ∧ f z ∈ lawOrbit β} ⊆ overSet T (P ∩ U) := by
        rintro z ⟨hz,h⟩
        obtain ⟨B,hB⟩ := hv z hz
        rw [hB] at h
        obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm h) hC
        exact ⟨⟨hz.1,hx _ hz.1 B ⟨g,hg⟩⟩,hz.2⟩
      refine (affineDim_mono hsub).trans (((decomposition _ ht).upper
        (fun x hx ↦ (ht' x hx.1).le)).trans ?_)
      simpa only [show natDim 0 = 0 from rfl,add_zero] using
        (affineDim_mono Set.inter_subset_right : affineDim (P ∩ U) ≤ _).trans hU
    · have hz : {z | z ∈ overSet T P ∧ f z ∈ lawOrbit β} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro z ⟨hz,hz'⟩
        obtain ⟨B,hB⟩ := hv z hz
        exact h ⟨_,hz.1,B,hB ▸ hz'⟩
      rw [hz];simp
  · rw [(decomposition _ ht).dimension (nonempty_of_dim hd) ht']
    simpa only [show natDim 0 = 0 from rfl,add_zero] using hd

theorem Table.unique {v : W → Vec d} {b c : Law d}
    (hb : Table v b) (hc : Table v c) (ht : words v 0 = ⊤) : b = c := by
  apply LinearMap.ext
  intro x
  apply on_words ht
  intro j hj
  have hh : LinearMap.flip b (v j) = LinearMap.flip c (v j) := by
    apply on_words ht
    exact fun i hi ↦ (hb _ _ hi hj).trans (hc _ _ hi hj).symm
  exact DFunLike.congr_fun hh x

def wordGraph (v : (ι → ℂ) → W → Vec d) : Relation ι (LawIndex d) :=
  fun x ↦ {y | Table (v x) (lawOfCoordinates y)}

theorem table_graph {v : (ι → ℂ) → W → Vec d}
    (hv : ∀ a j, PolyOn id (fun x ↦ v x a j)) : AlgebraicSet (graph (wordGraph v)) := by
  let u := fun z : ι ⊕ LawIndex d → ℂ ↦ v (z ∘ Sum.inl)
  let m := fun z : ι ⊕ LawIndex d → ℂ ↦ lawOfCoordinates (z ∘ Sum.inr)
  have hu (a j) : PolyOn id (fun z ↦ u z a j) := by
    obtain ⟨p,hp⟩ := hv a j
    exact (PolyOn.eval (y := fun z : ι ⊕ LawIndex d → ℂ ↦ z ∘ Sum.inl)
      (fun i ↦ PolyOn.coord id _) p).congr fun z ↦ (hp (z ∘ Sum.inl)).symm
  have hm (j) : PolyOn id (fun z ↦ lawCoordinates (m z) j) := by
    simp only [m,lawCoordinates_lawOfCoordinates]
    exact PolyOn.coord id (Sum.inr j)
  let A := {a : W // 0 < a.card}
  convert (algebraic_forall (P := fun z (i : A × A) ↦
    m z (u z i.1.val) (u z i.2.val) = u z (i.1.val+i.2.val)) (fun i ↦
      algebraic_vec_eq (PolyOn.law_apply (β := m) (u := fun z ↦ u z i.1.val)
        (v := fun z ↦ u z i.2.val) hm (hu _) (hu _)) (hu _))) using 1
  ext z
  constructor
  · exact fun h i ↦ h _ _ i.1.property i.2.property
  exact fun h i j hi hj ↦ h (⟨i,hi⟩,⟨j,hj⟩)

/-- The layer is listed by a fixed number of polynomially varying rows. -/
def Listable (P : Set (ι → ℂ)) (m : ℕ) (S : (ι → ℂ) → Set Row) :=
  ∃ f : (ι → ℂ) → Fin m → Row,
    (∀ j a, PolyOn id (fun x ↦ f x j a)) ∧ ∀ x ∈ P, Set.range (f x) = S x

def Vary (H : HF) (P : Set (ι → ℂ)) (R : (ι → ℂ) → System) :=
  ∀ k, 0 < k → k ≤ lastDegree H → Listable P (coeff H k) (fun x ↦ R x k)

abbrev Tags (H : HF) := (t : Fin (lastDegree H)) × Fin (coeff H (t.val+1))

theorem tags (H : HF) : Fintype.card (Tags H) = radicalDim H := by
  rw [← total H]
  unfold Blocks Tags
  rw [finrank_pi_fintype,Fintype.card_sigma]
  simp only [finrank_pi,Vec,Fintype.card_fin]

theorem Vary.values {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}
    (hv : ∀ x ∈ P, Valid H (R x)) (h : Vary H P R) :
    ∃ v : (ι → ℂ) → W → Space H, (∀ a j, PolyOn id (fun x ↦ v x a j)) ∧
      ∀ x ∈ P, Coordinates (R x) (v x) := by
  classical
  let e := Fintype.equivFinOfCardEq (tags H)
  choose f hf he using fun i : Fin (lastDegree H) ↦ h (i.val+1) (by omega) i.isLt
  change ∀ i x, x ∈ P → Set.range (f i x) = R x (i.val+1) at he
  let g := fun x (i : Fin (radicalDim H)) ↦ f (e.symm i).1 x (e.symm i).2
  let v := fun x (a : W) i ↦ g x i a
  refine ⟨v,fun a j ↦ hf _ _ _,fun x hx ↦ ⟨?_,?_⟩⟩
  · have ht : reads (R x) ≤ tab (v x) := by
      apply Submodule.span_le.mpr
      rintro u hu
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hu
      by_cases hk' : k < lastDegree H
      · rw [← he ⟨k,hk'⟩ x hx] at hk
        obtain ⟨j,rfl⟩ := hk
        refine ⟨LinearMap.proj (e ⟨⟨k,hk'⟩,j⟩),fun a _ ↦ ?_⟩
        exact congrArg (fun i : Tags H ↦ f i.1 x i.2 a)
          (e.symm_apply_apply ⟨⟨k,hk'⟩,j⟩)
      · rw [(hv x hx).cut _ (by omega) (by omega)] at hk
        contradiction
    exact fun _ hu ↦ ht hu
  intro L
  refine ⟨∑ i, L (basisVector i) • g x i,?_,?_⟩
  · apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply read (k := (e.symm i).1.val+1) (by omega)
    rw [← he _ x hx]
    exact Set.mem_range_self _
  · intro a
    conv_lhs => rw [← TopLayer.expand (v x a),map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem Coordinates.model {R : System} {v : W → Space H}
    (h : Valid H R) (hv : Coordinates R v) : ∃ B : Model H R, B.val = v := by
  obtain ⟨m,hm⟩ := product h hv
  have ht := generates h hv.observed
  refine ⟨⟨m,⟨h.wf,hm.comm ht,hm.assoc ht,?_,?_⟩,v,hm,hv,hm.powers ht⟩,rfl⟩
  · rw [← Submodule.finrank_eq_zero,hm.powers ht,ranks h hv.observed _ le_rfl,
      List.drop_eq_nil_of_le (by unfold lastDegree;omega),List.sum_nil]
  · intro t ht'
    rw [hm.powers ht,ranks h hv.observed _ ht']

/-- Arbitrary modality lower bound for a polynomial inverse system with
a uniform dimension bound on the parameters representing any one class. -/
theorem countRows [Fintype ι] {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}
    (hp : ConstructibleSet P) (hv : ∀ x ∈ P, Valid H (R x)) (h : Vary H P R)
    (hd : natDim (r+k) ≤ affineDim P)
    (hs : ∀ y ∈ P, ∀ C : Model H (R y), ∃ U, affineDim U ≤ natDim k ∧
      ∀ x ∈ P, ∀ B : Model H (R x), Arrow B C → x ∈ U) : ModalityAtLeast H r := by
  obtain ⟨v,hw,he⟩ := h.values hv
  refine count_graph (R := R) hp (wordGraph v) (table_graph hw).constructible ?_ hd hs
  intro x hx
  obtain ⟨B,hB⟩ := Coordinates.model (hv x hx) (he x hx)
  have ht := B.tab
  rw [hB] at ht
  refine ⟨B,?_⟩
  ext z
  constructor
  · intro hz
    have heq := Table.unique hz ht (generates (hv x hx) (he x hx).observed)
    exact Set.mem_singleton_iff.mpr ((lawCoordinates_lawOfCoordinates z).symm.trans
      (congrArg lawCoordinates heq))
  rw [Set.mem_singleton_iff]
  rintro rfl
  change Table (v x) (lawOfCoordinates (lawCoordinates B.law))
  rw [lawOfCoordinates_lawCoordinates]
  exact ht

variable {P : Set (ι → ℂ)} {R : (ι → ℂ) → System} {S T : (ι → ℂ) → Set Row} {m : ℕ}

theorem Listable.range [Fintype κ] (f : (ι → ℂ) → κ → Row)
    (hc : Fintype.card κ = m) (hp : ∀ j a, PolyOn id (fun x ↦ f x j a))
    (he : ∀ x ∈ P, Set.range (f x) = S x) : Listable P m S := by
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨fun x j ↦ f x (e.symm j),fun j ↦ hp _,fun x hx ↦
    (show Set.range (f x ∘ e.symm) = Set.range (f x) by
      rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ]).trans (he x hx)⟩

theorem Listable.of_const (hs : Sized k m (S default))
    (he : ∀ x ∈ P, S x = S default) : Listable P m S := by
  obtain ⟨f,hf,_⟩ := hs
  exact ⟨fun _ ↦ f,fun _ _ ↦ .const _ _,fun x hx ↦ hf.trans (he x hx).symm⟩

theorem Listable.congr (h : Listable P m S) (he : ∀ x ∈ P, S x = T x) :
    Listable P m T := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun x hx ↦ (h x hx).trans (he x hx)⟩

theorem fixed (hv : ∀ x ∈ P, Valid H (R x)) (hk : 0 < k) (he : k ≤ lastDegree H)
    (h : ∀ x y, R x k = R y k) : Listable P (coeff H k) (fun x ↦ R x k) := by
  rcases P.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · exact ⟨fun _ _ ↦ 0,fun _ _ ↦ .const _ _,by simp⟩
  obtain ⟨f,hf,_⟩ := (hv y hy).size k hk he
  exact ⟨fun _ ↦ f,fun _ _ ↦ .const _ _,fun x _ ↦ hf.trans (h y x)⟩

theorem Listable.one {f : (ι → ℂ) → Row} (hm : m = 1)
    (hp : ∀ a, PolyOn id (fun x ↦ f x a)) (h : ∀ x ∈ P, S x = {f x}) : Listable P m S :=
  Listable.range (fun x (_ : Unit) ↦ f x) (by simp [hm]) (fun _ ↦ hp)
    (fun x hx ↦ by rw [Set.range_const,h x hx])
end HilbertModality.Rows
