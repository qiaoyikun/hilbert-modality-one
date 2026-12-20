import HilbertModality.TangentRestriction

/-! Parameter count retaining only the diagonal blocks of a triangular change. -/
noncomputable section
namespace HilbertModality.Rows.Motion
open Module Fibers TopLayer Lex
variable {H : HF} {ι : Type} {r n : ℕ}
variable {R : (ι → ℂ) → System} {P : Set (ι → ℂ)} {S : System} {m : ℕ}

def Diagonal (A : Subst n) (m : ℕ) :=
  Fix A m ∧ ∀ i, m ≤ i → ∀ j : Fin n, A i j = axis j.val i

abbrev Key (n m : ℕ) := {p : Fin n × Fin n // p.1.val < m ↔ p.2.val < m}

section
variable {T E : System} {B : Model H T} {C : Model H S} {D : Model H E}

theorem sameDiagonal (hu : m ≤ n) (hl : E 1 = plain (box n 1))
    {u : Arrow B C} {v : Arrow D C}
    {A F G J : Mat n n} (ha : u.Has (sub A)) (hf : v.Has (sub F))
    (hg : v.inv.Has (sub G)) (hj : (u.thenMap v.inv).Has (sub J))
    (ha' : Closed (sub A) m) (hf' : Closed (sub F) m) (hg' : Closed (sub G) m)
    (he : ∀ p : Key n m, A p.val = F p.val) : Diagonal (sub J) m := by
  refine ⟨agree hu hl ha hf hg hj ha' hf' hg' ?_,?_⟩
  · funext p
    exact he ⟨(p.1.castLE hu,p.2.castLE hu),iff_of_true p.1.isLt p.2.isLt⟩
  intro i hi j
  have hp := axis_active j.isLt
  have hr := Arrow.reverse_act hg (show v.inv.inv.Has (sub F) from hf) hl hp
  rw [← act_axis (sub J) j i,Arrow.comp_act ha hg hj hl hp,← congrFun hr i]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l.val < m
  · rw [ha' i hi l h,hf' i hi l h]
  by_cases hh : i < n
  · rw [sub,sub,dif_pos hh,dif_pos hh,he ⟨(⟨i,hh⟩,l),iff_of_false (not_lt.mpr hi) h⟩]
  simp [sub,hh]

end

theorem diagonal [Fintype ι] (f : Family H P R n) (hu : m ≤ n)
    (hd : natDim (r + Fintype.card (Key n m)) ≤ affineDim P)
    (hc : Changes H P R (fun _ _ A ↦ Closed (n := n) A m))
    (hi : Changes H P R (fun s t A ↦ Diagonal (n := n) A m → s.val = t.val)) :
    ModalityAtLeast H r := by
  refine count (κ := Key n m) f.locus f.valid f.poly (k := 0) hd ?_
  intro y hy C
  let z : P := ⟨y,hy⟩
  obtain ⟨L,hL⟩ := read_key (C := C) (f.low z) le_rfl
  refine ⟨fun j ↦ j.val.1.val,fun j ↦ L j.val,Set.univ,Extra.univ_dim.le,
    fun _ _ _ _ ↦ Set.mem_univ _,?_⟩
  intro a _
  refine fiber_le (fun t : P ↦ {t.val}) (fun t ↦ (affineDim_singleton _).le) ?_
  intro s t B D u v he
  obtain ⟨A,hA⟩ := u.matrix (f.letters s B) (f.letters z C)
  obtain ⟨F,hF⟩ := v.matrix (f.letters t D) (f.letters z C)
  obtain ⟨G,hG⟩ := v.inv.matrix (f.letters z C) (f.letters t D)
  obtain ⟨J,hJ⟩ := (u.thenMap v.inv).matrix (f.letters s B) (f.letters t D)
  refine hi s t B D (u.thenMap v.inv) J hJ (sameDiagonal hu (f.low t) hA hF hG hJ
    (hc s z B C u _ hA) (hc t z D C v _ hF) (hc z t C D v.inv _ hG) ?_)
  intro p
  exact (congrFun (hL hA) p.val).symm.trans ((he p).trans (congrFun (hL hF) p.val))

theorem Diagonal.cons {A : Subst n} (h : Diagonal A m) {i} (hi : m ≤ i) (hi' : i < n)
    (a : W) (p : Row) : pull A (i ::ₘ a) p = pull A a (fun b ↦ p (i ::ₘ b)) := by
  rw [pull_cons,Finset.sum_eq_single_of_mem (⟨i,hi'⟩ : Fin n) (Finset.mem_univ _)]
  · simp [h.2 i hi,axis]
  intro j _ hj
  rw [h.2 i hi,axis,if_neg (by intro he;exact hj (Fin.ext (by change j.val = i;omega))),zero_smul]

theorem Diagonal.pair {A : Subst n} (h : Diagonal A m) {i j}
    (hi : m ≤ i) (hi' : i < n) (hj : m ≤ j) (hj' : j < n) (p : Row) :
    pull A (i ::ₘ {j}) p = p (i ::ₘ {j}) := by
  rw [h.cons hi hi',show ({j} : W) = j ::ₘ 0 by rfl,h.cons hj hj',pull_zero]
end HilbertModality.Rows.Motion
