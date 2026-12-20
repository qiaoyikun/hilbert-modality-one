import HilbertModality.Frame
import HilbertModality.Compatible
import HilbertModality.Transport

/-!
# Two coordinate systems on the same incidence set

The last d coordinates of the image of 1 are free. They add d dimensions
on both sides and allow arbitrary marks without separating the unit vector.
-/

noncomputable section
namespace HilbertModality

abbrev GeneratorIndex (H : HF) := Option (Fin (embDim H)) × Fin (radicalDim H)

def generatorData {H : HF} (L : BottomMap H) (i : GeneratorIndex H) : ℂ :=
  L (i.1.elim 1 (varT H)) i.2

structure Marked {H : HF} (S : Set (Law (radicalDim H))) (u : Marks H) where
  law : Law (radicalDim H)
  mem : law ∈ S
  L : BottomMap H
  compatible : Compatible H law L
  good : GoodFrame u L
  J : Ideal (Trunc H)
  presents : Presents H law J
  kernel : ∀ x, wide H L x = 0 ↔ x ∈ J
  q : Trunc H →ₗ[ℂ] Vec (radicalDim H+1)
  marked : ∀ i, q (u i) = basisVector i
  normalized : ∀ x, q x = 0 ↔ x ∈ J

namespace Marked
variable {H : HF} {S : Set (Law (radicalDim H))} {u : Marks H}

def left (m : Marked S u) : LawIndex (radicalDim H) ⊕ GeneratorIndex H → ℂ :=
  Sum.elim (lawCoordinates m.law) (generatorData m.L)

def right (m : Marked S u) : ChartIndex H ⊕ FrameIndex H → ℂ :=
  Sum.elim (fun i ↦ m.q (wordValue H i.1) i.2) (rows u m.L)

def denom (m : Marked S u) : ℂ := (frame u (rows u m.L)).det

theorem left_mem (m : Marked S u) : m.left ∘ Sum.inl ∈ lawCoordinates '' S :=
  ⟨m.law,m.mem,rfl⟩

theorem right_mem (m : Marked S u) :
    m.right ∘ Sum.inl ∈ chart H (idealCounterpart H S) u :=
  ⟨m.J,⟨m.law,m.mem,m.presents⟩,m.q,m.marked,m.normalized,fun _ _ ↦ rfl⟩

theorem left_exists (hs : S ⊆ X H) {β : Law (radicalDim H)} (hb : β ∈ S)
    {L : BottomMap H} (hc : Compatible H β L) (hg : GoodFrame u L) :
    Sum.elim (lawCoordinates β) (generatorData L) ∈
      Set.range (left (S := S) (u := u)) := by
  obtain ⟨J,hp,hk⟩ := compatible_presents (hs hb) hc (goodFrame_surjective hg)
  obtain ⟨q,hq,hqk⟩ := exists_frame_chart hg hk
  exact ⟨⟨β,hb,L,hc,hg,J,hp,hk,q,hq,hqk⟩,rfl⟩

theorem right_exists (hi : ∀ β ∈ S, lawOrbit β ⊆ S)
    {z} (hz : z ∈ chart H (idealCounterpart H S) u) :
    (∃ r, (frame u r).det ≠ 0) ∧
      ∀ r, (frame u r).det ≠ 0 →
        Sum.elim z r ∈ Set.range (right (S := S) (u := u)) := by
  obtain ⟨J,⟨β,hb,hp⟩,q,hq,hk,he⟩ := hz
  have hj := hp.2.1
  refine ⟨exists_frame hj hq hk, ?_⟩
  intro r hr
  obtain ⟨L,hL,hker⟩ := exists_chart_frame hj hq hk r hr
  have hg : GoodFrame u L := by unfold GoodFrame; rwa [hL]
  obtain ⟨γ,hγ,hc⟩ := exists_law_of_wide hj (goodFrame_surjective hg) hker
  have ho : γ ∈ lawOrbit β := (presents_orbit_iff hp hγ).mpr (idealOrbit_refl H J)
  refine ⟨⟨γ,hi β hb ho,L,hc,hg,J,hγ,hker,q,hq,hk⟩,?_⟩
  funext i
  cases i with
  | inl i => exact (he i.1 i.2).symm
  | inr i => exact congrFun hL i

end Marked
end HilbertModality
