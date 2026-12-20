import HilbertModality.FiberInduction
import HilbertModality.FiberDimension

/-!
# Constructible slices and parameter counts

For a constructible equivalence relation with constant class dimension j
on an invariant set, a coordinate slice of one piece meets every class in
finitely many points. Swapping the incidence coordinates first bounds the
dimension lost in taking that slice.
-/

noncomputable section
namespace HilbertModality.Fibers

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {S : Set (ι → ℂ)} {T : Set (κ → ℂ)} {n r : ℕ}

theorem reverse_upper {R : Relation ι κ} (hr : ConstructibleSet (graph R))
    (hs : ConstructibleSet S) (h : ∀ x ∈ S, R x ⊆ T)
    (hy : ∀ y ∈ T, affineDim (reverse R S y) ≤ natDim n) :
    affineDim (overSet R S) ≤ affineDim T + natDim n := by
  rw [reverse_dim h]
  exact (decomposition _ (reverse_def hr hs)).upper hy

theorem transversal {R : Relation ι ι} (hr : ConstructibleSet (graph R))
    (hs : ConstructibleSet S) (he : ∀ x y, y ∈ R x → R y = R x)
    (hsym : ∀ x y, y ∈ R x → x ∈ R y)
    (hsub : ∀ x ∈ S, R x ⊆ S) (hd : ∀ x ∈ S, affineDim (R x) = natDim n)
    (hl : natDim (n + r) ≤ affineDim S) :
    ∃ U ⊆ S, ConstructibleSet U ∧ natDim r ≤ affineDim U ∧ ∀ x, (U ∩ R x).Finite := by
  obtain ⟨c,hk,hbase⟩ := (decomposition _ hr).largePiece (nonempty_of_dim hl) hd
  let T := baseSet (reverse c.part S)
  have ht : ConstructibleSet T := (reverse_def c.definable hs).project
  have hT : T ⊆ S := by
    rintro y ⟨x,hx,hy⟩
    exact hsub x hx (c.sub x hy)
  have ha : affineDim (overSet c.part S) ≤ affineDim T + natDim n := by
    refine reverse_upper c.definable hs (fun x hx y hy ↦ ⟨x,hx,hy⟩) ?_
    intro y hy
    exact (affineDim_mono (T := R y) fun x hx ↦ hsym x y (c.sub x hx.2)).trans
      (hd y (hT hy)).le
  have hb : natDim (c.k + r) ≤ affineDim T := by
    rw [c.dims,hk] at ha
    rw [hk]
    apply cancel_dim (n := n)
    rw [natDim_add]
    exact (add_le_add (hl.trans hbase) le_rfl).trans ha
  have hc := slice_def ht c.select
  obtain ⟨v,hv⟩ := Decomposition.slice_large c.select (decomposition _ hc) hb
  refine ⟨slice T c.select v, fun y hy ↦ hT hy.1, ?_,hv,?_⟩
  · exact hc.preimage (f := fun y ↦ Sum.elim v y)
      (by
        rintro (i | i)
        · exact PolyOn.const _ (v i)
        · exact PolyOn.coord id i)
  intro x
  apply (c.thin x v).subset
  rintro y ⟨⟨⟨z,_,hz⟩,hv'⟩,hy⟩
  have heq := (he z y (c.sub z hz)).symm.trans (he x y hy)
  exact ⟨(c.invariant z x heq) ▸ hz,hv'⟩

/-- A parameter set of dimension at least r+k with reverse fibers of dimension at most k
forces the target of the correspondence to have dimension at least n+r. -/
theorem parameter_bound {k : ℕ} {R : Relation ι κ} (hr : ConstructibleSet (graph R))
    (hs : ConstructibleSet S) (hl : natDim (r + k) ≤ affineDim S)
    (h : ∀ x ∈ S, R x ⊆ T) (hd : ∀ x ∈ S, affineDim (R x) = natDim n)
    (hf : ∀ y ∈ T, affineDim (reverse R S y) ≤ natDim k) : natDim (n + r) ≤ affineDim T := by
  have ha := reverse_upper hr hs h hf
  rw [(decomposition _ hr).dimension (nonempty_of_dim hl) hd] at ha
  apply cancel_dim (n := k)
  rw [show n + r + k = (r+k)+n by omega, natDim_add]
  exact (add_le_add hl le_rfl).trans ha

end HilbertModality.Fibers
