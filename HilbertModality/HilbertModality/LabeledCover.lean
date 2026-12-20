import HilbertModality.LineModality

/-! Dimensions for finite label choices, and extension of independent homogeneous rows. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r k n d : ℕ}

section
variable {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}

set_option maxHeartbeats 500000 in
theorem labeled_cover [Fintype ι] {σ : Type} [Finite σ] [Finite κ]
    (hc : ConstructibleSet P) (hv : ∀ x ∈ P, Valid H (R x))
    (h : Vary H P R) (hd : natDim (r+k) ≤ affineDim P)
    (hr : ∀ t : P, R t 1 = plain (Lex.box n 1))
    (hl : ∀ t : P, ∀ B : Model H (R t), B.letters n)
    (p : P → σ → Point) (hp : ∀ t i, Active n (p t i))
    (q : P → κ → Point)
    (mark : ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t), ∀ u : Arrow B C,
      ∀ A : Subst n, u.Has A → ∀ i, ∃ j, ∃ c : ℂ, c ≠ 0 ∧ act A (p t i) = c • q s j)
    (U : P → Set (ι → ℂ)) (hdim : ∀ t, affineDim (U t) ≤ natDim k)
    (hi : ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t), ∀ u : Arrow B C,
      ∀ A : Mat n n, u.Has (sub A) → (∀ i, ∃ c : ℂ, c ≠ 0 ∧ act (sub A) (p t i) = c • p s i) →
      s.val ∈ U t) :
    ModalityAtLeast H r := by
  classical
  refine countRows hc hv h hd ?_
  intro y hy C
  let z : P := ⟨y,hy⟩
  choose A hA using fun (s t : P) (B : Model H (R s)) (D : Model H (R t)) (u : Arrow B D) ↦
    u.matrix (hl s B) (hl t D)
  choose f hf using (fun (s : P) (B : Model H (R s)) (u : Arrow C B) ↦
    mark z s C B u _ (hA z s C B u))
  let L := {j : σ → κ | ∃ t : P, ∃ D : Model H (R t), ∃ v : Arrow C D, f t D v = j}
  choose t D v hv using (fun j : L ↦ j.property)
  refine ⟨⋃ j : L, U (t j),affineDim_iUnion_le (fun j ↦ hdim (t j)),?_⟩
  intro x hx B w
  let s : P := ⟨x,hx⟩
  let u := w.inv
  let j : L := ⟨f s B u,s,B,u,rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨j,?_⟩
  have hpu : ∀ (t : P) (D : Model H (R t)) (v : Arrow C D),
      f s B u = f t D v → s.val ∈ U t := by
    intro t D v he
    have hm := hA s z B C u.inv
    have hu := hA z s C B u
    have hv' := hA z t C D v
    have hw := hA s t B D (u.inv.thenMap v)
    refine hi s t B D (u.inv.thenMap v) (A s t B D (u.inv.thenMap v)) hw ?_
    intro i
    obtain ⟨a,ha,ha'⟩ := hf s B u i
    obtain ⟨b,hb,hb'⟩ := hf t D v i
    rw [← he] at hb'
    have he' := Arrow.reverse_act hu hm (hr s) (hp s i)
    rw [ha',act_smul] at he'
    refine ⟨b/a,div_ne_zero hb ha,?_⟩
    rw [Arrow.comp_act hm hv' hw (hr t) (hp t i),hb',act_smul]
    nth_rw 1 [← he']
    rw [smul_smul,div_mul_cancel₀ _ ha]
  exact hpu _ _ _ (hv j).symm

end

open Lex
variable {q t : ℕ}

theorem complete_rows {f : Fin q → Row} (hf : Full d f)
    (hb : ∀ i, Bounded n (f i)) (ht : q+t ≤ monomialCount n d) :
    ∃ x : Coeff n d t, Full d (Sum.elim f (free x)) := by
  let E := Box n d → ℂ
  let v : Fin q → E := fun i a ↦ f i a.val
  have hv : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    refine hf.zero_coeff c (fun a ha ↦ ?_)
    by_cases ha' : fits n a
    · have hh := congrFun hc (⟨a,mem_box.mpr ⟨ha,ha'⟩⟩ : Box n d)
      unfold E at hh
      simpa [v,Finset.sum_apply] using hh
    exact Finset.sum_eq_zero (fun i _ ↦ by rw [hb i _ ha',mul_zero])
  have ext (m) (hm : q+m ≤ monomialCount n d) :
      ∃ w : Fin (q+m) → E, LinearIndependent ℂ w ∧ ∀ i, w (Fin.castAdd m i) = v i := by
    induction m with
    | zero => exact ⟨v,hv,fun _ ↦ rfl⟩
    | succ m ih =>
      obtain ⟨w,hw,he⟩ := ih (by omega)
      have hh : q+m < finrank ℂ E := by
        rw [finrank_pi,box_count]
        omega
      obtain ⟨z,hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hw hh
      refine ⟨_,hz,fun i ↦ ?_⟩
      change (Fin.snoc (α := fun _ ↦ E) w z) (Fin.castAdd m i).castSucc = v i
      rw [Fin.snoc_castSucc,he]
  obtain ⟨w,hw,he⟩ := ext t ht
  let x : Coeff n d t := fun p ↦ w (Fin.natAdd q p.1) p.2
  have hx (i) (a : Box n d) : Sum.elim f (free x) i a.val = w (finSumFinEquiv i) a := by
    rcases i with i|i
    · exact (congrFun (he i) a).symm
    exact free_at x i a
  refine ⟨x,full_of_coeff (fun c hc ↦ ?_)⟩
  apply Fintype.linearIndependent_iff.mp (hw.comp _ finSumFinEquiv.injective) c
  funext a
  unfold E
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply,← hx]
  exact hc _ (mem_box.mp a.property).1
end HilbertModality.Rows
