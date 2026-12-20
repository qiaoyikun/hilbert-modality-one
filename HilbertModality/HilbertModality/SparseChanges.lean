import HilbertModality.DiagonalChanges

/-! Counting tangent matrices with marked coordinate axes. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι : Type} {r n : ℕ}

namespace Motion
open Lex
variable {R : (ι → ℂ) → System} {P : Set (ι → ℂ)}

theorem sparse_dim (hn : 0 < n) {q : ℕ} (hq : q ≤ n) :
    affineDim {A : Mat n n | Sparse q A} ≤ natDim (q+n*(n-q)) := by
  refine le_trans (b := affineDim (⋃ σ : Fin q → Fin n, Sparse.unpack σ '' Set.univ))
    (affineDim_mono ?_) (affineDim_iUnion_le (fun σ ↦ ?_))
  · intro A hA
    obtain ⟨σ,z,hz⟩ := Sparse.pack hA hq hn
    exact Set.mem_iUnion.mpr ⟨σ,z,Set.mem_univ _,hz⟩
  have hp (p : Fin n × Fin n) : PolyOn id (fun z ↦ Sparse.unpack σ z p) := by
    simpa only [sub,dif_pos p.1.isLt] using
      Sparse.poly (z := id) (PolyOn.coord id) σ p.1.val p.2
  exact (affineDim_polynomial_image _ hp).trans_eq (by rw [Extra.univ_dim,Sparse.size])

theorem sparse [Fintype ι] (f : Family H P R n) (hn : 0 < n)
    (hd : natDim (r+n) ≤ affineDim P)
    (hs : ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t),
      ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → Sparse n A)
    (hi : Changes H P R (fun s t A ↦ Fix (n := n) A n → s.val = t.val)) :
    ModalityAtLeast H r := by
  refine lower f le_rfl (b := n) (k := 0) hd (fun _ _ _ _ _ _ _ ↦ whole _)
    {A | Sparse n A} ?_ hs ?_
  · simpa using sparse_dim hn le_rfl
  intro t
  exact ⟨{t.val},(affineDim_singleton _).le,fun s B C u A hA hf ↦ hi s t B C u A hA hf⟩

end Motion

end HilbertModality.Rows
