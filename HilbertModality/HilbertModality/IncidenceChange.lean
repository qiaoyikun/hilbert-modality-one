import HilbertModality.IncidencePoints
import HilbertModality.OpenCoordinates
import HilbertModality.FramePoly

/-! Both coordinate systems become polynomial after adjoining the same scalar. -/
noncomputable section
namespace HilbertModality.Marked

variable {H : HF} {S : Set (Law (radicalDim H))} {u : Marks H}

private theorem left_bottom {ι : Type} (x : Marked S u → ι → ℂ)
    (h : ∀ i, PolyOn x (fun m ↦ m.left i)) (a : Trunc H) (j : Fin (radicalDim H)) :
    PolyOn x (fun m ↦ m.L a j) :=
  polyOn_bottom x law L compatible (fun i ↦ h (.inl i))
    (fun i k ↦ h (.inr (some i,k))) (fun k ↦ h (.inr (none,k))) a j

private theorem from_right (i) :
    PolyOn (invertCoord (right (S := S) (u := u)) denom) (fun m ↦ m.left i) := by
  let x := invertCoord (right (S := S) (u := u)) denom
  have hi : PolyOn x (fun m ↦ (m.denom)⁻¹) := PolyOn.coord x (.inr ())
  have hz (w j) : PolyOn x (fun m ↦ m.q (wordValue H w) j) :=
    PolyOn.coord x (.inl (.inl (w,j)))
  have hr (j) : PolyOn x (fun m ↦ rows u m.L j) := PolyOn.coord x (.inl (.inr j))
  obtain ⟨hb,hL⟩ := polyOn_law_of_chart (u := u) (J := J) (q := q) (L := L)
    (β := law) marked normalized kernel good hi compatible hz hr
  cases i with
  | inl i => exact hb i
  | inr i => exact hL _ i.2

private theorem from_left (i) :
    PolyOn (invertCoord (left (S := S) (u := u)) denom) (fun m ↦ m.right i) := by
  let x := invertCoord (left (S := S) (u := u)) denom
  have hi : PolyOn x (fun m ↦ (m.denom)⁻¹) := PolyOn.coord x (.inr ())
  have hL := left_bottom x (fun j ↦ PolyOn.coord x (.inl j))
  cases i with
  | inl i =>
    exact polyOn_chart (u := u) (J := J) (q := q) (L := L)
      marked normalized kernel good hi hL i.1 i.2
  | inr i => exact hL _ i.2

theorem change (S : Set (Law (radicalDim H))) (u : Marks H) :
    affineDim (Set.range (left (S := S) (u := u))) =
      affineDim (Set.range (right (S := S) (u := u))) := by
  have hL := left_bottom (left (S := S) (u := u)) (PolyOn.coord _)
  have hd {ι : Type} (x : Marked S u → ι → ℂ)
      (hr : ∀ i, PolyOn x (fun m ↦ rows u m.L i)) :
      (denom (S := S) (u := u)) ∈ funcs x :=
    mem_funcs.mpr (PolyOn.det (x := x) (M := fun m : Marked S u ↦ frame u (rows u m.L))
      (polyOn_frame u (fun m : Marked S u ↦ rows u m.L) hr))
  exact affineDim_change (hd left (fun i ↦ hL _ i.2))
    (hd right (fun i ↦ PolyOn.coord (right (S := S) (u := u)) (Sum.inr i))) good
    (fun i ↦ mem_funcs.mpr (from_right i)) (fun i ↦ mem_funcs.mpr (from_left i))

end HilbertModality.Marked
