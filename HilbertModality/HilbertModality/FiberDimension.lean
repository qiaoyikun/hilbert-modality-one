import HilbertModality.FiberCells
import HilbertModality.Chevalley
import HilbertModality.TransportProof

/-!
# Fiber dimensions for finite decompositions
-/

noncomputable section
namespace HilbertModality.Fibers
variable {ι κ : Type} {R : Relation ι κ} {S : Set (ι → ℂ)} {m n : ℕ}

theorem nonempty_of_dim (h : natDim m ≤ affineDim S) : S.Nonempty := by
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty.mp he, affineDim_empty] at h
  simp [natDim] at h

theorem max_cover {α : Type} [Finite α] (hs : S.Nonempty)
    (f : α → Set (ι → ℂ)) (hc : ∀ x ∈ S, ∃ i, x ∈ f i) :
    ∃ i, affineDim S ≤ affineDim (f i) := by
  classical
  letI := Fintype.ofFinite α
  obtain ⟨x,hx⟩ := hs
  obtain ⟨a,_⟩ := hc x hx
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ affineDim (f i))
    ⟨a,Finset.mem_univ _⟩
  refine ⟨i,(affineDim_mono (T := ⋃ i, f i) ?_).trans
    (affineDim_iUnion_le fun j ↦ hi j (Finset.mem_univ _))⟩
  exact fun y hy ↦ Set.mem_iUnion.mpr (hc y hy)

variable [Fintype ι] [Fintype κ]

theorem affine_nat (hs : S.Nonempty) : ∃ k, affineDim S = natDim k := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨n,hn⟩ := exists_affine_bound ι
  exact dim_eq_nat_of_bounds ((affineDim_singleton x).ge.trans
    (affineDim_mono (Set.singleton_subset_iff.mpr hx))) (hn S)

theorem cancel_dim (h : natDim (m + n) ≤ affineDim S + natDim n) :
    natDim m ≤ affineDim S := by
  rcases S.eq_empty_or_nonempty with he | hs
  · simp [he,natDim] at h
  obtain ⟨k,hk⟩ := affine_nat hs
  rw [hk, ← natDim_add, natDim_le_natDim] at h
  rw [hk, natDim_le_natDim]
  omega

theorem Piece.dim (c : Piece R) {x : ι → ℂ} (hx : x ∈ baseSet c.part) :
    affineDim (c.part x) = natDim c.k := by
  rw [← over_singleton_dim, c.dims, Set.inter_eq_self_of_subset_left
    (Set.singleton_subset_iff.mpr hx), affineDim_singleton, ← natDim_add, zero_add]

theorem Piece.base (c : Piece R) : ConstructibleSet (baseSet c.part) :=
  c.definable.project

theorem Piece.le (c : Piece R) {x : ι → ℂ} (hx : x ∈ baseSet c.part) :
    natDim c.k ≤ affineDim (R x) := (c.dim hx).ge.trans (affineDim_mono (c.sub x))

theorem Decomposition.stratum (hd : Decomposition R) (n : ℕ) :
    ConstructibleSet {x | affineDim (R x) = natDim n} := by
  classical
  obtain ⟨α,_,c,hc⟩ := hd
  let U := fun j ↦ ⋃ i : {i // j ≤ (c i).k}, baseSet (c i.val).part
  have hu (j) : ConstructibleSet (U j) := constructible_iUnion fun i ↦ (c i.val).base
  have he (j) (x : ι → ℂ) : x ∈ U j ↔ natDim j ≤ affineDim (R x) := by
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact (natDim_le_natDim.mpr i.property).trans ((c i.val).le hi)
    · intro h
      obtain ⟨i,hi⟩ := max_cover (nonempty_of_dim h) (fun i ↦ (c i).part x) (hc x)
      have hx : x ∈ baseSet (c i).part := nonempty_of_dim (h.trans hi)
      rw [(c i).dim hx] at hi
      exact Set.mem_iUnion.mpr ⟨⟨i,natDim_le_natDim.mp (h.trans hi)⟩,hx⟩
  suffices e : {x | affineDim (R x) = natDim n} = U n \ U (n+1) by
    rw [e]
    exact (hu n).diff (hu _)
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_diff, he]
  constructor
  · intro h
    rw [h, natDim_le_natDim, natDim_le_natDim]
    omega
  · rintro ⟨h,h'⟩
    obtain ⟨k,hk⟩ := affine_nat (nonempty_of_dim h)
    rw [hk,natDim_le_natDim] at h h'
    exact hk.trans (congrArg natDim (by omega))

theorem Decomposition.largePiece (hd : Decomposition R) (hs : S.Nonempty)
    (h : ∀ x ∈ S, affineDim (R x) = natDim n) :
    ∃ c : Piece R, c.k = n ∧ affineDim S ≤ affineDim (S ∩ baseSet c.part) := by
  classical
  obtain ⟨α,_,c,hc⟩ := hd
  have hcov (x) (hx : x ∈ S) : ∃ i : {i // (c i).k = n},
      x ∈ S ∩ baseSet (c i.val).part := by
    have hn := (h x hx).ge
    obtain ⟨i,hi⟩ := max_cover (nonempty_of_dim hn) (fun i ↦ (c i).part x) (hc x)
    have hi' : x ∈ baseSet (c i).part := nonempty_of_dim (hn.trans hi)
    have he := le_antisymm ((c i).le hi') (hi.trans ((c i).dim hi').le)
    exact ⟨⟨i,natDim_injective (he.trans (h x hx))⟩, hx,hi'⟩
  obtain ⟨i,hi⟩ := max_cover hs (fun i : {i // (c i).k = n} ↦ S ∩ baseSet (c i.val).part) hcov
  exact ⟨_,i.property,hi⟩

theorem Decomposition.upper (hd : Decomposition R)
    (h : ∀ x ∈ S, affineDim (R x) ≤ natDim n) :
    affineDim (overSet R S) ≤ affineDim S + natDim n := by
  obtain ⟨α,_,c,hc⟩ := hd
  refine (affineDim_mono (T := ⋃ i, overSet (c i).part S) ?_).trans (affineDim_iUnion_le ?_)
  · rintro z ⟨hs,hz⟩
    obtain ⟨i,hi⟩ := hc _ _ hz
    exact Set.mem_iUnion.mpr ⟨i,hs,hi⟩
  intro i
  rw [(c i).dims]
  rcases (S ∩ baseSet (c i).part).eq_empty_or_nonempty with he | ⟨x,hx,hb⟩
  · simp [he]
  exact add_le_add (affineDim_mono Set.inter_subset_left) (((c i).le hb).trans (h x hx))

theorem Decomposition.dimension (hd : Decomposition R) (hs : S.Nonempty)
    (h : ∀ x ∈ S, affineDim (R x) = natDim n) :
    affineDim (overSet R S) = affineDim S + natDim n := by
  refine le_antisymm (hd.upper fun x hx ↦ (h x hx).le) ?_
  obtain ⟨c,hk,hc⟩ := hd.largePiece hs h
  rw [← hk]
  refine (add_le_add hc le_rfl).trans ?_
  rw [← c.dims]
  exact affineDim_mono fun z hz ↦ ⟨hz.1,c.sub _ hz.2⟩

variable {T : Set (κ → ℂ)}

def reverse (R : Relation ι κ) (S : Set (ι → ℂ)) : Relation κ ι :=
  fun y ↦ {x | x ∈ S ∧ y ∈ R x}

omit [Fintype κ] in
theorem over_def (hr : ConstructibleSet (graph R)) (hs : ConstructibleSet S) :
    ConstructibleSet (overSet R S) :=
  (hs.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)).inter hr

theorem reverse_def (hr : ConstructibleSet (graph R)) (hs : ConstructibleSet S) :
    ConstructibleSet (graph (reverse R S)) :=
  (over_def hr hs).preimage (f := fun z ↦ z ∘ Equiv.sumComm ι κ)
    (fun _ ↦ PolyOn.coord id _)

theorem reverse_dim (h : ∀ x ∈ S, R x ⊆ T) :
    affineDim (overSet R S) = affineDim (overSet (reverse R S) T) := by
  let e := Equiv.sumComm κ ι
  rw [← affineDim_relabel e (overSet R S)]
  apply congrArg affineDim
  ext z
  constructor
  · rintro ⟨w,⟨hs,hr⟩,rfl⟩
    exact ⟨h _ hs hr,hs,hr⟩
  · rintro ⟨_,hs,hr⟩
    exact ⟨z ∘ e.symm,⟨hs,hr⟩,by funext i; simp⟩

def slice (T : Set (κ → ℂ)) (p : Fin n → κ) : Relation (Fin n) κ :=
  fun v ↦ {y ∈ T | y ∘ p = v}

theorem slice_def (ht : ConstructibleSet T) (p : Fin n → κ) :
    ConstructibleSet (graph (slice T p)) := by
  have h : graph (slice T p) = (fun z : Fin n ⊕ κ → ℂ ↦ z ∘ Sum.inr) ⁻¹' T ∩
      ⋂ i, {z | z (.inr (p i)) = z (.inl i)} := by
    ext z
    simp only [graph,slice,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [h]
  exact (ht.preimage (fun _ ↦ PolyOn.coord id _)).inter (constructible_iInter fun i ↦
    constructible_eq (PolyOn.coord id _) (PolyOn.coord id _))

theorem Decomposition.slice_large (p : Fin n → κ) (hd : Decomposition (slice T p))
    (ht : natDim (n + m) ≤ affineDim T) :
    ∃ v, natDim m ≤ affineDim (slice T p v) := by
  let U : Set (Vec n) := Set.univ
  let V := overSet (slice T p) U
  have hV : natDim (n + m) ≤ affineDim V := by
    let f := fun z : Fin n ⊕ κ → ℂ ↦ z ∘ Sum.inr
    have he : T ⊆ f '' V := by
      intro y hy
      exact ⟨Sum.elim (y ∘ p) y,⟨Set.mem_univ _,hy,rfl⟩,rfl⟩
    exact ht.trans ((affineDim_mono he).trans
      (affineDim_polynomial_image _ (f := f) (fun _ ↦ PolyOn.coord id _)))
  obtain ⟨α,_,c,hc⟩ := hd
  obtain ⟨i,hi⟩ := max_cover (nonempty_of_dim hV) (fun i ↦ overSet (c i).part U)
    (by
      rintro z ⟨hz,hr⟩
      obtain ⟨i,h⟩ := hc _ _ hr
      exact ⟨i,hz,h⟩)
  have h := hV.trans hi
  obtain ⟨z,_,hz⟩ := nonempty_of_dim h
  rw [(c i).dims] at h
  have hb : affineDim (U ∩ baseSet (c i).part) ≤ natDim n :=
    (ringKrullDim_quotient_le _).trans (krull_polynomial n).le
  have hk := h.trans (add_le_add hb le_rfl)
  rw [← natDim_add, natDim_le_natDim] at hk
  exact ⟨z ∘ Sum.inl, (natDim_le_natDim.mpr (by omega : m ≤ (c i).k)).trans
    ((c i).le ⟨_,hz⟩)⟩

end HilbertModality.Fibers
