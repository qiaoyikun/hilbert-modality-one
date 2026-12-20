import HilbertModality.FiberCells
import HilbertModality.LineFiber
import HilbertModality.Transport

/-!
# Decomposition by successive projections

Project out one coordinate. Above each piece of the projection, finite
nonempty line fibers leave the dimension unchanged. Infinite line fibers
add one free coordinate, which we keep in the selected projection.
-/

noncomputable section
namespace HilbertModality.Fibers
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (R : Relation ι (κ ⊕ Unit))

def stacked : Set ((ι ⊕ κ) ⊕ Unit → ℂ) :=
  (fun z ↦ z ∘ (Equiv.sumAssoc ι κ Unit).symm) ⁻¹' graph R

theorem stacked_def (hr : ConstructibleSet (graph R)) : ConstructibleSet (stacked R) :=
  hr.preimage (f := fun z ↦ z ∘ (Equiv.sumAssoc ι κ Unit).symm)
    (fun _ ↦ PolyOn.coord id _)

def lastSet (x : ι → ℂ) (y : κ → ℂ) : Set ℂ := {t | Line.join y t ∈ R x}

omit [Fintype ι] [Fintype κ] in
theorem last_eq (z : ι ⊕ κ → ℂ) :
    lineFiber (stacked R) z = lastSet R (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  ext t
  change ((Line.join z t ∘ (Equiv.sumAssoc ι κ Unit).symm) ∘ Sum.inr) ∈
    R (z ∘ Sum.inl) ↔ Line.join (z ∘ Sum.inr) t ∈ R (z ∘ Sum.inl)
  have he : (Line.join z t ∘ (Equiv.sumAssoc ι κ Unit).symm) ∘ Sum.inr =
      Line.join (z ∘ Sum.inr) t := by
    funext i; cases i <;> rfl
  rw [he]

def below (p : Set ℂ → Prop) : Relation ι κ := fun x ↦ {y | p (lastSet R x y)}

def lifted (B : Relation ι κ) : Relation ι (κ ⊕ Unit) :=
  fun x ↦ {w | w ∈ R x ∧ w ∘ Sum.inl ∈ B x}

theorem lifted_def (hr : ConstructibleSet (graph R))
    {B : Relation ι κ} (hb : ConstructibleSet (graph B)) :
    ConstructibleSet (graph (lifted R B)) :=
  hr.inter (hb.preimage
    (f := fun z : ι ⊕ (κ ⊕ Unit) → ℂ ↦ z ∘ Sum.map id Sum.inl)
    (fun _ ↦ PolyOn.coord id _))

omit [Fintype ι] [Fintype κ] in
theorem lifted_base {B : Relation ι κ}
    (h : ∀ x y, y ∈ B x → (lastSet R x y).Nonempty) :
    baseSet (lifted R B) = baseSet B := by
  ext x
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨_,hw⟩
  · rintro ⟨y,hy⟩
    obtain ⟨t,ht⟩ := h x y hy
    exact ⟨Line.join y t, ht,hy⟩

theorem lifted_dim (B : Relation ι κ) (S : Set (ι → ℂ)) :
    affineDim (overSet (lifted R B) S) =
      affineDim {z | z ∈ stacked R ∧ z ∘ Sum.inl ∈ overSet B S} := by
  let e := Equiv.sumAssoc ι κ Unit
  rw [← affineDim_relabel e (overSet (lifted R B) S)]
  apply congrArg affineDim
  ext z
  constructor
  · rintro ⟨w,⟨hs,hR,hB⟩,rfl⟩
    refine ⟨?_,hs,hB⟩
    change (w ∘ e) ∘ e.symm ∈ graph R
    rw [show (w ∘ e) ∘ e.symm = w by funext i; simp]
    exact hR
  · rintro ⟨hR,hs,hB⟩
    refine ⟨z ∘ e.symm, ⟨hs,hR,?_⟩, by funext i; simp⟩
    exact hB

omit [Fintype ι] [Fintype κ] in
theorem below_invariant (p : Set ℂ → Prop) (c : Piece (below R p)) (x y : ι → ℂ)
    (h : R x = R y) : lifted R c.part x = lifted R c.part y := by
  have he : below R p x = below R p y := by simp only [below,lastSet,h]
  simp only [lifted,h,c.invariant x y he]

def small (s : Set ℂ) := s.Nonempty ∧ s.Finite

def finiteLift (hr : ConstructibleSet (graph R)) (c : Piece (below R small)) :
    Piece R where
  part := lifted R c.part
  sub := fun _ _ h ↦ h.1
  invariant := below_invariant R small c
  definable := lifted_def R hr c.definable
  k := c.k
  select := Sum.inl ∘ c.select
  thin := by
    intro x v
    let f := fun y ↦ (Line.join y) '' lastSet R x y
    have hf : (⋃ y ∈ {y ∈ c.part x | y ∘ c.select = v}, f y).Finite :=
      (c.thin x v).biUnion fun y hy ↦ (c.sub x hy.1).2.image _
    apply hf.subset
    rintro w ⟨⟨hw,hy⟩,hv⟩
    refine Set.mem_biUnion ⟨hy,hv⟩ ⟨w (.inr ()),?_,Line.join_proj w⟩
    change Line.join _ _ ∈ R x
    rwa [Line.join_proj]
  dims := by
    intro S
    rw [lifted_dim, lifted_base R (B := c.part) (fun x _ hy ↦ (c.sub x hy).1), ← c.dims]
    apply affineDim_lineFinite (stacked_def R hr)
    intro z hz
    rw [last_eq]
    exact c.sub _ hz.2

def infiniteLift (hr : ConstructibleSet (graph R))
    (c : Piece (below R Set.Infinite)) : Piece R where
  part := lifted R c.part
  sub := fun _ _ h ↦ h.1
  invariant := below_invariant R Set.Infinite c
  definable := lifted_def R hr c.definable
  k := c.k + 1
  select := Fin.cons (.inr ()) (Sum.inl ∘ c.select)
  thin := by
    intro x v
    apply ((c.thin x (fun i ↦ v i.succ)).image (fun y ↦ Line.join y (v 0))).subset
    rintro w ⟨⟨_,hy⟩,hv⟩
    refine ⟨w ∘ Sum.inl, ⟨hy, ?_⟩, ?_⟩
    · funext i
      simpa [Function.comp] using congrFun hv i.succ
    · have h : w (.inr ()) = v 0 := by simpa using congrFun hv 0
      rw [← h]
      exact Line.join_proj w
  dims := by
    intro S
    rw [lifted_dim, lifted_base R (B := c.part)
      (fun x _ hy ↦ Set.Infinite.nonempty (c.sub x hy)), natDim_add, ← add_assoc, ← c.dims]
    apply affineDim_lineInfinite (stacked_def R hr)
    intro z hz
    rw [last_eq]
    exact c.sub _ hz.2

theorem step (ih : Property ι κ) : Property ι (κ ⊕ Unit) := by
  intro R hr
  have hs := stacked_def R hr
  have h₁ : ConstructibleSet (graph (below R small)) := by
    simpa only [last_eq, graph, below, small] using hs.lineFinite
  have h₂ : ConstructibleSet (graph (below R Set.Infinite)) := by
    simpa only [last_eq, graph, below] using hs.lineInfinite
  obtain ⟨α,_,a,ha⟩ := ih _ h₁
  obtain ⟨β,_,b,hb⟩ := ih _ h₂
  refine ⟨α ⊕ β, inferInstance, Sum.elim (finiteLift R hr ∘ a) (infiniteLift R hr ∘ b), ?_⟩
  intro x w hw
  have ht : (lastSet R x (w ∘ Sum.inl)).Nonempty := by
    refine ⟨w (.inr ()),?_⟩
    change Line.join _ _ ∈ R x
    rwa [Line.join_proj]
  rcases (lastSet R x (w ∘ Sum.inl)).finite_or_infinite with h | h
  · obtain ⟨i,hi⟩ := ha x (w ∘ Sum.inl) ⟨ht,h⟩
    exact ⟨.inl i,hw,hi⟩
  · obtain ⟨i,hi⟩ := hb x (w ∘ Sum.inl) h
    exact ⟨.inr i,hw,hi⟩

theorem decomposition : Property ι κ := by
  refine Fintype.induction_empty_option (P := fun κ _ ↦ Property ι κ) ?_ ?_ ?_ κ
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact transfer_property e ih
  · exact empty_property
  · intro α _ ih
    let e : α ⊕ Unit ≃ Option α :=
      ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
        by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
    exact transfer_property e (step ih)

end HilbertModality.Fibers
