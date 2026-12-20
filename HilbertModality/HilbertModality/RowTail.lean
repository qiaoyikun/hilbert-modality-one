import HilbertModality.RowSlices

noncomputable section
namespace HilbertModality.Rows

variable {H : HF} {k j n : ℕ}

theorem pos (h : wellFormed H) (hk : 0 < k) (he : k ≤ lastDegree H) : 0 < coeff H k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hi : i < H.tail.length := by simp only [List.length_tail,lastDegree] at *;omega
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (List.getElem_mem hi)
  rw [List.getElem_tail] at ht
  have hj : i+1 < H.length := by unfold lastDegree at he;omega
  simpa [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using ht

theorem beyond (he : lastDegree H < k) : coeff H k = 0 := by
  simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none
    (show H.length ≤ k by unfold lastDegree at he;omega)]

theorem down (h : Admissible H) (hk : 0 < k) (hb : coeff H k ≤ k) :
    coeff H (k+1) ≤ coeff H k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := h.growth i
  rwa [macaulay,if_pos hb] at hh

theorem tail (h : Admissible H) (hk : 0 < k) (hb : coeff H k ≤ k) (hj : k ≤ j) :
    coeff H j ≤ coeff H k := by
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (down h (by omega) (by omega)).trans ih

theorem two_size {f g : Row} {a b : W} (ha : a.card = k) (hb : b.card = k)
    (h₁ : f a = 1) (h₂ : f b = 0) (h₃ : g a = 0) (h₄ : g b = 1) : Sized k 2 {f,g} := by
  refine ⟨![f,g],?_,full_pivots ![a,b] ?_ ?_⟩
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    rintro (rfl|hz)
    · exact ⟨0,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨1,rfl⟩
  · intro i;fin_cases i <;> simp [ha,hb]
  · intro i j;fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃,h₄]

theorem three_size {f g l : Row} {a b c : W}
    (ha : a.card = k) (hb : b.card = k) (hc : c.card = k)
    (h₁ : f a = 1) (h₂ : f b = 0) (h₃ : f c = 0)
    (h₄ : g a = 0) (h₅ : g b = 1) (h₆ : g c = 0)
    (h₇ : l a = 0) (h₈ : l b = 0) (h₉ : l c = 1) :
    Sized k 3 {f,g,l} := by
  refine ⟨![f,g,l],?_,full_pivots ![a,b,c] ?_ ?_⟩
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · intro i;fin_cases i <;> simp [ha,hb,hc]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

theorem delta_support (a : W) : Supported a.card (delta a) :=
  fun _ h ↦ if_neg (fun e ↦ h (congrArg Multiset.card e))

theorem delta_box {a : W} (hc : a.card = k) (hb : fits n a) :
    delta a ∈ plain (Lex.box n k) := delta_mem (Lex.mem_box.mpr ⟨hc,hb⟩)

theorem Supported.add {f g : Row} (hf : Supported k f) (hg : Supported k g) :
    Supported k (f+g) := fun a h ↦ by simp [hf a h,hg a h]

theorem Supported.sub {f g : Row} (hf : Supported k f) (hg : Supported k g) :
    Supported k (f-g) := fun a h ↦ by simp [hf a h,hg a h]

theorem Supported.smul {f : Row} (hf : Supported k f) (c : ℂ) :
    Supported k (c • f) := fun a h ↦ by simp [hf a h]

end HilbertModality.Rows
