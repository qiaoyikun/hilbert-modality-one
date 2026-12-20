import HilbertModality.LineModality

/-! Polynomial families of corrections at the endpoints of point tails. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι : Type} {r k n d : ℕ}
open Lex

theorem Fan.vary {R : System} {b : ℕ} {p : ℕ → Point} {P : Set (ι → ℂ)}
    {f : (ι → ℂ) → ℕ → Row} (h : Fan H R r d b p)
    (he : ∀ x ∈ P, Edit R d b (f x))
    (hp : ∀ i a, PolyOn id fun x ↦ f x i a) :
    Vary H P (fun x ↦ rays H R r p (f x)) := by
  intro k hk hl
  by_cases hu : k ≤ r
  · apply fixed (fun x hx ↦ h.valid (he x hx)) hk hl
    intro x y
    simp [rays,hu]
  refine ⟨fun x i ↦ tip H p (f x) k i.val,?_,fun x _ ↦ by simp [rays,hu]⟩
  intro i a
  by_cases hh : k = height H i.val
  · simp only [tip,hh,↓reduceIte,Pi.add_apply]
    exact (PolyOn.const _ _).add (hp _ _)
  simp only [tip,if_neg hh,add_zero]
  exact PolyOn.const _ _

theorem Fan.rank_bound {R : System} {b : ℕ} {p : ℕ → Point}
    {f : Vec k → ℕ → Row} (h : Fan H R r d b p)
    (he : ∀ x, Edit R d b (f x)) (hp : ∀ i a, PolyOn id fun x ↦ f x i a)
    (hl : R 1 = plain (box n 1)) (ha : ∀ i, i < b → Active n (p i))
    (hi : ∀ s t, ∀ B : Model H (rays H R r p (f s)), ∀ C : Model H (rays H R r p (f t)),
      ∀ u : Arrow B C, ∀ A : Subst n, u.Has A →
      (∀ i : Fin b, ∃ c : ℂ, c ≠ 0 ∧ act A (p i.val) = c • p i.val) → s = t) :
    ModalityAtLeast H k := by
  let P : Set (Vec k) := Set.univ
  let Q := fun (_ : P) (i : Fin b) ↦ p i.val
  refine labeled_rank (P := P) constructible_univ (fun x _ ↦ h.valid (he x))
    (h.vary (fun x _ ↦ he x) hp) ?_ (fun _ ↦ h.first hl _)
    (fun s B ↦ h.letters (he s.val) hl B) Q (fun _ i ↦ ha _ i.isLt) Q ?_
    (fun s t B C u A hA hm ↦ Subtype.ext (hi _ _ B C u A hA hm))
  · rw [show P = Set.univ from rfl,Extra.univ_dim,Fintype.card_fin]
  intro s t B C u A hA i
  exact h.mark (he t) (he s) hl hA i.isLt (ha _ i.isLt)

variable {R : System} {b i : ℕ} {p : ℕ → Point} {f g : ℕ → Row}

theorem Fan.read_single (h : Fan H R r d b p)
    {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
    {u : Arrow B C} {A : Subst n} {c : ℂ}
    (hg : Edit R d b g) (hf : Edit R d b f) (hi : i < b) (hu : u.Has A)
    (hc : act A (p i) = c • p i) {w : W} (hw : w.card = d-1)
    (he : ∀ j, j < b → ev (p j) w = 0)
    (j) (hj : p i j = 0) (hl : d ≤ r → ∀ x ∈ R d, x (j ::ₘ w) = 0) :
    c ^ height H i * f i (j ::ₘ w) = pull A (j ::ₘ w) (g i) := by
  obtain ⟨_,hz⟩ := h.compare hi (e := 0) hu hc hg hf hw hw (fun a ha ↦ by rw [he a ha,zero_mul])
  simpa only [hj,zero_mul,sub_zero,add_zero] using hz j
    (fun hh x hx ↦ by rw [hl hh x hx,zero_mul])

structure InBox (n d : ℕ) (f : Row) : Prop where
  supp : Supported d f
  bound : Bounded n f

theorem InBox.point {q : Point} (hq : Active n q) : InBox n d (Rows.point q d) :=
  ⟨point_support _ _,hq.bound _⟩

theorem InBox.smul {u : Row} (h : InBox n d u) (z : ℂ) : InBox n d (z • u) :=
  ⟨h.supp.smul _,fun a ha ↦ by rw [Pi.smul_apply,h.bound a ha,smul_zero]⟩

theorem InBox.add {u v : Row} (h : InBox n d u) (g : InBox n d v) : InBox n d (u+v) :=
  ⟨h.supp.add g.supp,fun a ha ↦ by rw [Pi.add_apply,h.bound a ha,g.bound a ha,add_zero]⟩

theorem InBox.edit (hd : 2 ≤ d) (hm : plain (box n (d-1)) ⊆ R (d-1))
    (hf : ∀ i, i < b → InBox n d (f i)) : Edit R d b f := by
  refine ⟨fun i hi ↦ (hf i hi).supp,?_⟩
  intro i hi j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  exact in_box hm ((hf i hi).supp.shifted _) ((hf i hi).bound.shifted _)
end HilbertModality.Rows
