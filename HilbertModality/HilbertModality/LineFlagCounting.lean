import HilbertModality.LineFlagMatrices

/-! A modality bound from the first three coordinates and the marked line. -/
noncomputable section
namespace HilbertModality.Rows.LineFlag
open Module Fibers TopLayer Lex
variable {H : HF} {ι : Type} {r n : ℕ} {q : ℕ} {A : Mat n n}

section
variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C}

theorem place (hn : 3 ≤ n) (hq : q ≤ 4)
    (hl : S 1 = plain (box n 1)) (hb : B.letters n) (hc : C.letters n)
    (hu : u.Has (sub A)) (hr : Valid H R) (hs : R 5 = points p 5 q)
    (ht : S 5 = points p 5 q) (hz : Motion.Closed (sub A) 2) :
    part hn A ∈ space q := by
  have hh (i : Fin 3) : ∃ (j : Fin 4) (a : ℂ), i.val < q →
      act (sub A) (p i.val) = a • p j.val := by
    by_cases hi : i.val < q
    · have hf := (Line.distinct 0 q).full (k := 4) (by rw [Fintype.card_fin];omega)
      obtain ⟨j,a,_,ha⟩ := Arrow.match_point hu hr hl hb hc hs hf
        (fun _ ↦ Line.nonzero _ _) ((Line.active 0 i).mono (by omega)) (Line.nonzero _ _)
        (by rw [ht];exact ⟨⟨i,hi⟩,rfl⟩)
      exact ⟨j.castLE hq,a,fun _ ↦ ha⟩
    exact ⟨0,1,fun h ↦ (hi h).elim⟩
  choose l a ha using hh
  have h0 (h : 1 ≤ q) : act (sub A) (axis 1) = a 0 • p (l 0) := ha 0 h
  have h1 (h : 2 ≤ q) : act (sub A) (axis 0) = a 1 • p (l 1) := by
    have he := ha 1 h
    rwa [show p (1 : Fin 3).val = axis 0 by simp [p,Line.pt,Line.t]] at he
  have he (j : Fin 3) (i : Fin 3) :
      part hn A (i,j) = act (sub A) (axis j.val) i.val := by
    rw [← show (j.castLE hn).val = j.val from rfl,act_axis,sub,dif_pos (i.isLt.trans_le hn)]
    rfl
  apply pack (l := l) (a := a 0) (b := a 1)
  refine ⟨fun j hj ↦ ?_,fun h i ↦ ?_,fun h i ↦ ?_,fun h ↦ ?_⟩
  · have hh := hz 2 le_rfl (j.castLE hn) hj
    rw [sub,dif_pos (show 2 < n from hn)] at hh
    exact hh
  · rw [he,show (1 : Fin 3).val = 1 from rfl,h0 h];rfl
  · rw [he,show (0 : Fin 3).val = 0 from rfl,h1 h];rfl
  have h2 := ha 2 h
  apply proportional (apart hn hl hb hc hu (ha 1 (by omega)) h2)
  rw [show p (2 : Fin 3).val = axis 0 + axis 1 by norm_num [p,Line.pt,Line.t],
    act_add,h1 (by omega),h0 (by omega)] at h2
  exact h2

end

theorem lower [Fintype ι] {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}
    (f : Motion.Family H P R n) (hn : 3 ≤ n) (hq : q ≤ 4)
    (hs : ∀ x : P, R x 5 = points p 5 q)
    (hd : natDim (r+cost q) ≤ affineDim P)
    (hb : Motion.Changes H P R (fun _ _ (A : Subst n) ↦ Motion.Closed A 2))
    (hc : Motion.Changes H P R (fun _ _ (A : Subst n) ↦ Motion.Closed A 3))
    (hi : Motion.Changes H P R (fun s t (A : Subst n) ↦ Motion.Fix A 3 → s.val = t.val)) :
    ModalityAtLeast H r := by
  refine Motion.lower f hn (k := 0) hd hc _ (dim q) ?_ ?_
  · intro s t B C u A hA
    exact place hn hq (f.low t) (f.letters s B) (f.letters t C) hA (f.valid _ s.property)
      (hs s) (hs t) (hb s t B C u A hA)
  intro t
  exact ⟨{t.val},(affineDim_singleton _).le,fun s B C u A hA hf ↦ hi s t B C u A hA hf⟩
end HilbertModality.Rows.LineFlag
