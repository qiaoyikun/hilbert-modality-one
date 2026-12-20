import HilbertModality.IncidencePoints
import HilbertModality.FramePoly
import HilbertModality.DenseFiber
import HilbertModality.ProductDimension

/-! On every fixed ideal chart the allowable frames contain a nonempty
principal open. Over each law some word frame supplies such an open in
the generator coordinates, so the union of the word charts suffices. -/

noncomputable section
namespace HilbertModality.Marked

variable {H : HF} {S : Set (Law (radicalDim H))}

theorem right_dim (hi : ∀ β ∈ S, lawOrbit β ⊆ S) (u : Marks H) :
    affineDim (Set.range (right (S := S) (u := u))) =
      affineDim (chart H (idealCounterpart H S) u) + natDim (Fintype.card (FrameIndex H)) := by
  refine Eq.trans ?_ (affineDim_product (κ := FrameIndex H) _)
  apply affineDim_dense_fibers
  · rintro _ ⟨m, rfl⟩
    exact m.right_mem
  · intro z hz
    obtain ⟨⟨r, hr⟩, hs⟩ := right_exists hi hz
    have hdet : PolyOn (fun r : FrameIndex H → ℂ ↦ r) (fun r ↦ (frame u r).det) :=
      PolyOn.det (M := frame u) (polyOn_frame u (fun r ↦ r) (PolyOn.coord _))
    obtain ⟨p, hp⟩ := hdet
    refine ⟨p, ⟨r, ?_⟩, fun y hy ↦ hs y ?_⟩
    · change MvPolynomial.eval r p ≠ 0
      exact (hp r).symm.trans_ne hr
    · exact (hp y).trans_ne hy

private theorem variable_generators {β : Law (radicalDim H)} (hβ : β ∈ X H) :
    ∃ L : (GeneratorIndex H → ℂ) → BottomMap H,
      (∀ y, Compatible H β (L y)) ∧ (∀ y, generatorData (L y) = y) ∧
      (∀ a i, PolyOn (fun y ↦ y) (fun y ↦ L y a i)) := by
  choose L hc hv h1 using fun y : GeneratorIndex H → ℂ ↦
    exists_compatible hβ (fun i j ↦ y (some i,j)) (fun j ↦ y (none,j))
  refine ⟨L, hc, ?_, ?_⟩
  · intro y
    funext ⟨i,j⟩
    cases i with
    | none => exact congrFun (h1 y) j
    | some i => exact congrFun (hv y i) j
  · apply polyOn_bottom (fun y ↦ y) (fun _ ↦ β) L hc
    · exact fun i ↦ PolyOn.const _ (lawCoordinates β i)
    · exact fun i j ↦ (PolyOn.coord _ (some i,j)).congr fun y ↦ (congrFun (hv y i) j).symm
    · exact fun j ↦ (PolyOn.coord _ (none,j)).congr fun y ↦ (congrFun (h1 y) j).symm

private theorem generator_ext {β : Law (radicalDim H)} {L M : BottomMap H}
    (hl : Compatible H β L) (hm : Compatible H β M)
    (h : generatorData L = generatorData M) : L = M :=
  hl.ext hm (fun i ↦ funext fun j ↦ congrFun h (some i,j))
    (funext fun j ↦ congrFun h (none,j))

theorem left_union_dim (hs : S ⊆ X H) :
    affineDim (⋃ w : QuotIndex H → Word H, Set.range (left (S := S) (u := wordValue H ∘ w))) =
      lawDim S + natDim (Fintype.card (GeneratorIndex H)) := by
  refine Eq.trans ?_ (affineDim_product (κ := GeneratorIndex H) (lawCoordinates '' S))
  apply affineDim_dense_fibers
  · intro z hz
    obtain ⟨w, m, rfl⟩ := Set.mem_iUnion.mp hz
    exact m.left_mem
  · rintro _ ⟨β, hb, rfl⟩
    obtain ⟨L, hc, he, hp⟩ := variable_generators (hs hb)
    obtain ⟨M, hm, hsurj⟩ := exists_compatible_surj (hs hb)
    obtain ⟨w, hw⟩ := exists_goodFrame hsurj
    let u := wordValue H ∘ w
    have hr (i : FrameIndex H) : PolyOn (fun y ↦ y) (fun y ↦ rows u (L y) i) :=
      hp (u i.1) i.2
    obtain ⟨p, hdet⟩ := PolyOn.det (M := fun y ↦ frame u (rows u (L y)))
      (polyOn_frame u (fun y ↦ rows u (L y)) hr)
    refine ⟨p, ⟨generatorData M, ?_⟩, ?_⟩
    · have hM := generator_ext (hc (generatorData M)) hm (he _)
      have h := hdet (generatorData M)
      change (frame u (rows u (L (generatorData M)))).det = MvPolynomial.eval (generatorData M) p at h
      rw [hM] at h
      exact h.symm.trans_ne hw
    · intro y hy
      have hg : GoodFrame u (L y) := (hdet y).trans_ne hy
      apply Set.mem_iUnion.mpr
      refine ⟨w, ?_⟩
      have ht := left_exists hs hb (hc y) hg
      rwa [he] at ht

end HilbertModality.Marked
