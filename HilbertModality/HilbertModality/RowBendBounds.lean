import HilbertModality.LineModality

/-! Dimension estimates for changes in a socle layer. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r n d : ℕ}

section
variable {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}

theorem Vary.const {R : System} (hv : Valid H R) : Vary H P (fun _ ↦ R) :=
  fun _ hk he ↦ fixed (fun _ _ ↦ hv) hk he (fun _ _ ↦ rfl)

theorem Vary.changed [Fintype κ] (h : Vary H P R) (w : κ → W)
    {c : (ι → ℂ) → κ → Row} (hc : ∀ i a, PolyOn id (fun x ↦ c x i a)) :
    Vary H P (fun x ↦ changed (R x) w (c x)) := by
  intro k hk he
  obtain ⟨f,hf,hh⟩ := h k hk he
  refine ⟨fun x j ↦ bend w (c x) (f x j),?_,fun x hx ↦ ?_⟩
  · intro j a
    simp only [bend_at]
    refine (hf _ _).add ?_
    apply PolyOn.sum
    exact fun i ↦ (hf _ _).mul (hc _ _)
  change Set.range ((bend w (c x)) ∘ (f x)) = bend w (c x) '' R x k
  rw [Set.range_comp,hh x hx]

namespace Gap
variable {m z t : ℕ}

theorem vary_data (h : Vary H P R) (d z) (w : Fin t → W)
    {p : (ι → ℂ) → Vec t} (hp : ∀ j, PolyOn id (fun x ↦ p x j)) :
    Vary H P (fun x ↦ data (R x) d z w (p x)) :=
  h.changed w (c := fun x ↦ factors d z (p x)) fun j _ ↦ (hp j).mul (.const _ _)

end Gap

end

namespace Gap
open Lex
variable {R : System} {m z t q : ℕ} {w : Fin t → W}

theorem count_rank (h : Family H R d r m z w) (hi : Function.Injective w) (hm : 0 < m) (hq : q ≤ m)
    (hr : R (r+1) = points axis (r+1) q) (hg : q + m*(m-q) + n ≤ t) :
    ModalityAtLeast H n := by
  have hv : Vary H Set.univ (data R d z w) :=
    vary_data (.const h.valid) _ _ _ (p := id) (PolyOn.coord id)
  refine countRows constructible_univ (fun x _ ↦ (h.bend x).valid) hv
    (k := q+m*(m-q)) ?_ ?_
  · rw [Extra.univ_dim,Fintype.card_fin,natDim_le_natDim];omega
  exact fibre_bound h hi hm hq hr

theorem axes_rank (h : Setup H d r m) (hq : coeff H (r+1) ≤ m)
    (hg : coeff H (r+1) + m*(m-coeff H (r+1)) + coeff H (r+1) + n ≤ monomialCount m r) :
    ModalityAtLeast H n := by
  let q := coeff H (r+1)
  have hx : (pureSet q r).card + (q + m*(m-q) + n) ≤ monomialCount m r := by
    have hh := pure_bound (q := q) (d := r)
    unfold q at *
    omega
  obtain ⟨w,hw,he⟩ := outside _ hx
  exact count_rank (axes_family h hq (fun i ↦ (he i).1) (fun i ↦ (he i).2)) hw
    (by have := h.pos;omega) hq (after h _) (by unfold q;omega)

end Gap
end HilbertModality.Rows
