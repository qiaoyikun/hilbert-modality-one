import HilbertModality.Constructible
import HilbertModality.ProductDimension
import HilbertModality.CoordinateAlgebra

/-!
# Coordinate decompositions for constructible relations

A piece selects k of the fiber coordinates. They have finite fibers on
that piece. The same k computes its dimension over every base restriction.
Equality of the original fibers implies equality of the selected pieces.
-/

noncomputable section
namespace HilbertModality

theorem affineDim_param_le {Ω ι κ : Type} [Finite ι] [Finite κ]
    {x : Ω → ι → ℂ} {y : Ω → κ → ℂ}
    (h : ∀ i, PolyOn y (fun t ↦ x t i)) :
    affineDim (Set.range x) ≤ affineDim (Set.range y) :=
  dim_mono_funcs (funcs_le (fun i ↦ mem_funcs.mpr (h i)))

theorem affineDim_polynomial_image {ι κ : Type} [Finite ι] [Finite κ]
    (S : Set (ι → ℂ)) {f : (ι → ℂ) → κ → ℂ}
    (hf : ∀ i, PolyOn id (fun x ↦ f x i)) :
    affineDim (f '' S) ≤ affineDim S := by
  have h (i) : PolyOn (fun t : S ↦ t.val) (fun t ↦ f t.val i) := by
    obtain ⟨p,hp⟩ := hf i
    exact ⟨p,fun t ↦ hp t.val⟩
  have hd := affineDim_param_le (x := fun t : S ↦ f t.val) h
  rw [show Set.range (fun t : S ↦ f t.val) = f '' S from Set.image_eq_range f S |>.symm,
    Subtype.range_coe] at hd
  exact hd

theorem affineDim_relabel {ι κ : Type} [Finite ι] [Finite κ]
    (e : ι ≃ κ) (S : Set (κ → ℂ)) :
    affineDim ((fun z : κ → ℂ ↦ z ∘ e) '' S) = affineDim S := by
  let f := fun z : κ → ℂ ↦ z ∘ e
  let g := fun z : ι → ℂ ↦ z ∘ e.symm
  have he : g '' (f '' S) = S := by
    rw [Set.image_image, show (fun z ↦ g (f z)) = id by
      funext z i; simp [f,g], Set.image_id]
  refine le_antisymm (affineDim_polynomial_image S (f := f)
    (fun i ↦ PolyOn.coord id (e i))) ?_
  exact (congrArg affineDim he).ge.trans (affineDim_polynomial_image _ (f := g)
    (fun i ↦ PolyOn.coord id (e.symm i)))

namespace Fibers
variable {ι κ : Type}

abbrev Relation (ι κ : Type) := (ι → ℂ) → Set (κ → ℂ)

def overSet (R : Relation ι κ) (S : Set (ι → ℂ)) : Set (ι ⊕ κ → ℂ) :=
  {z | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ R (z ∘ Sum.inl)}

def graph (R : Relation ι κ) : Set (ι ⊕ κ → ℂ) :=
  {z | z ∘ Sum.inr ∈ R (z ∘ Sum.inl)}

def baseSet (R : Relation ι κ) : Set (ι → ℂ) := {x | (R x).Nonempty}

structure Piece (R : Relation ι κ) where
  part : Relation ι κ
  sub : ∀ x, part x ⊆ R x
  invariant : ∀ x y, R x = R y → part x = part y
  definable : ConstructibleSet (graph part)
  k : ℕ
  select : Fin k → κ
  thin : ∀ x v, {y ∈ part x | y ∘ select = v}.Finite
  dims : ∀ S : Set (ι → ℂ), affineDim (overSet part S) =
    affineDim (S ∩ baseSet part) + natDim k

def Decomposition (R : Relation ι κ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (c : α → Piece R), ∀ x y, y ∈ R x → ∃ a, y ∈ (c a).part x

theorem over_singleton_dim [Fintype ι] [Fintype κ] (R : Relation ι κ) (x : ι → ℂ) :
    affineDim (overSet R {x}) = affineDim (R x) := by
  let f := fun y : κ → ℂ ↦ Sum.elim x y
  let g := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr
  have e : f '' R x = overSet R {x} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨rfl,hy⟩
    · rintro ⟨hx,hz⟩
      change z ∘ Sum.inl = x at hx
      refine ⟨_,hx ▸ hz, ?_⟩
      change Sum.elim x (z ∘ Sum.inr) = z
      rw [← hx]
      funext i
      cases i <;> rfl
  have e' : g '' overSet R {x} = R x := by
    rw [← e, Set.image_image]
    exact Set.image_id _
  refine le_antisymm ((congrArg affineDim e).ge.trans
    (affineDim_polynomial_image _ (f := f) ?_)) ((congrArg affineDim e').ge.trans
      (affineDim_polynomial_image _ (f := g) (fun i ↦ PolyOn.coord id (Sum.inr i))))
  rintro (i | i)
  · exact PolyOn.const _ (x i)
  · exact PolyOn.coord id i


variable {τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def pull (e : κ ≃ τ) (R : Relation ι τ) : Relation ι κ :=
  fun x ↦ {y | y ∘ e.symm ∈ R x}

omit [Fintype κ] in
theorem pull_graph (e : κ ≃ τ) {R : Relation ι τ} (h : ConstructibleSet (graph R)) :
    ConstructibleSet (graph (pull e R)) := by
  exact h.preimage (f := fun z ↦ z ∘ Equiv.sumCongr (Equiv.refl ι) e.symm)
    (fun i ↦ PolyOn.coord id _)

omit [Fintype ι] [Fintype κ] [Fintype τ] in
theorem pull_base (e : κ ≃ τ) (R : Relation ι τ) :
    baseSet (pull e R) = baseSet R := by
  ext x
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y ∘ e.symm,h⟩
  · rintro ⟨y,h⟩
    refine ⟨y ∘ e, ?_⟩
    change (y ∘ e) ∘ e.symm ∈ R x
    simpa [Function.comp_def] using h

theorem pull_dim (e : κ ≃ τ) (R : Relation ι τ) (S : Set (ι → ℂ)) :
    affineDim (overSet (pull e R) S) = affineDim (overSet R S) := by
  let a := Equiv.sumCongr (Equiv.refl ι) e
  have he : (fun z ↦ z ∘ a) '' overSet R S = overSet (pull e R) S := by
    ext z
    constructor
    · rintro ⟨z,⟨hx,hy⟩,rfl⟩
      refine ⟨hx, ?_⟩
      change ((z ∘ a) ∘ Sum.inr) ∘ e.symm ∈ R (z ∘ Sum.inl)
      convert hy using 1
      funext i
      change z (Sum.inr (e (e.symm i))) = _
      rw [e.apply_symm_apply]
      rfl
    · rintro ⟨hx,hy⟩
      exact ⟨z ∘ a.symm, ⟨hx,hy⟩, by funext i; simp⟩
  rw [← he, affineDim_relabel]

def transfer (e : κ ≃ τ) {R : Relation ι τ} (c : Piece (pull e R)) : Piece R where
  part := pull e.symm c.part
  sub := by
    intro x y hy
    have h := c.sub x hy
    change (y ∘ e) ∘ e.symm ∈ R x at h
    simpa [Function.comp_def] using h
  invariant := by
    intro x y h
    have hp : pull e R x = pull e R y := by simp only [pull, h]
    simp only [pull, c.invariant x y hp]
  definable := pull_graph e.symm c.definable
  k := c.k
  select := e ∘ c.select
  thin := by
    intro x v
    refine ((c.thin x v).image (fun y ↦ y ∘ e.symm)).subset ?_
    rintro y ⟨hy,hv⟩
    exact ⟨y ∘ e,⟨hy,hv⟩, by funext i; simp⟩
  dims := by
    intro S
    rw [pull_dim, pull_base, c.dims]

def Property (ι κ : Type) : Prop :=
  ∀ R : Relation ι κ, ConstructibleSet (graph R) → Decomposition R

theorem transfer_property (e : κ ≃ τ) (ih : Property ι κ) : Property ι τ := by
  intro R hr
  obtain ⟨α, _, c, h⟩ := ih _ (pull_graph e hr)
  refine ⟨α, inferInstance, fun i ↦ transfer e (c i), ?_⟩
  intro x y hy
  have hm : y ∘ e ∈ pull e R x := by
    change (y ∘ e) ∘ e.symm ∈ R x
    simpa [Function.comp_def] using hy
  obtain ⟨a,ha⟩ := h x _ hm
  exact ⟨a,ha⟩

theorem empty_property [IsEmpty κ] : Property ι κ := by
  intro R hr
  have hd (S : Set (ι → ℂ)) : affineDim (overSet R S) =
      affineDim (S ∩ baseSet R) + natDim 0 := by
    have he : overSet R S = {z : ι ⊕ κ → ℂ | z ∘ Sum.inl ∈ S ∩ baseSet R} := by
      ext z
      constructor
      · rintro ⟨hs,hy⟩
        exact ⟨hs,_,hy⟩
      · rintro ⟨hs,y,hy⟩
        exact ⟨hs,Subsingleton.elim y (z ∘ Sum.inr) ▸ hy⟩
    rw [he, affineDim_product, Fintype.card_eq_zero]
  let c : Piece R := ⟨R, fun _ ↦ Set.Subset.rfl, fun _ _ h ↦ h, hr, 0,
    Fin.elim0, fun _ _ ↦ Set.toFinite _, hd⟩
  exact ⟨Unit, inferInstance, fun _ ↦ c, fun _ _ h ↦ ⟨(),h⟩⟩

end Fibers
end HilbertModality
