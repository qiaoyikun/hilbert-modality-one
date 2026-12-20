import HilbertModality.RowSlices
import HilbertModality.RowCount

/-! A quartic and its two independent contractions give lengths 1,2,3,2,1. -/
noncomputable section
namespace HilbertModality.Rows.Quartic

def good : Set (Vec 5) := {c | c 0 * c 2 ≠ c 1 * c 1}

def pair (c : Vec 5) (i : Fin 2) := shift i.val (binary 4 c)

def data (c : Vec 5) : System
  | 1 => plain (Lex.box 2 1)
  | 2 => plain (Lex.box 2 2)
  | 3 => Set.range (pair c)
  | 4 => {binary 4 c}
  | _ => ∅

variable {c : Vec 5}

theorem nonzero (hc : c ∈ good) : ∃ a : W, a.card = 4 ∧ binary 4 c a ≠ 0 := by
  by_contra! h
  have hz (i : Fin 5) : c i = 0 :=
    (binary_at c i).symm.trans (h _ (binary_card (by omega)))
  exact hc (by simp [hz])

theorem pair_at (c : Vec 5) (i j : Fin 2) :
    pair c i (binaryWord 3 j.val) = c ⟨i.val+j.val,by omega⟩ := by
  have hj : (binaryWord 3 j.val).card = 3 := binary_card (by omega)
  have hn := Multiset.card_pos.mp (show 0 < (binaryWord 3 j.val).card by omega)
  have hb : i.val ::ₘ binaryWord 3 j.val ∈ Lex.box 2 4 := by
    refine Lex.mem_box.mpr ⟨by simp [hj],?_⟩
    simpa [fits] using And.intro i.isLt (binary_fits 3 j.val)
  rw [pair,shift_eval,if_neg hn,binary,dif_pos hb]
  apply congrArg c
  apply Fin.ext
  simp only [Multiset.count_cons,binary_count]
  split <;> omega

theorem pair_full (hc : c ∈ good) : Full 3 (pair c) := by
  apply full_by_test
  intro L hL
  let a := L (basisVector 0)
  let b := L (basisVector 1)
  have he (x : Vec 2) : L x = x 0 * a + x 1 * b := by
    conv_lhs => rw [← TopLayer.expand x,Fin.sum_univ_two,map_add,map_smul,map_smul]
    rfl
  have ha (j : Fin 2) := hL (binaryWord 3 j.val) (binary_card (by omega))
  have h := ha 0
  have g := ha 1
  rw [he,pair_at,pair_at] at h g
  change c 0 * a + c 1 * b = 0 at h
  change c 1 * a + c 2 * b = 0 at g
  have h₁ : a = 0 := by
    apply (mul_eq_zero.mp (show (c 0*c 2 - c 1*c 1)*a = 0 by
      linear_combination c 2 * h - c 1 * g)).resolve_left (sub_ne_zero.mpr hc)
  have h₂ : b = 0 := by
    apply (mul_eq_zero.mp (show (c 0*c 2 - c 1*c 1)*b = 0 by
      linear_combination c 0 * g - c 1 * h)).resolve_left (sub_ne_zero.mpr hc)
  exact LinearMap.ext fun x ↦ by simp [he x,h₁,h₂]

theorem degrees (c : Vec 5) (k : ℕ) (f : Row) (hf : f ∈ data c k) :
    Supported k f ∧ Bounded 2 f := by
  match k with
  | 0 | _+5 => contradiction
  | 1 | 2 => exact box_mem hf
  | 3 =>
    obtain ⟨i,rfl⟩ := hf
    exact ⟨(binary_support c).1.shifted i.val,(binary_support c).2.shifted i.val⟩
  | 4 =>
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact binary_support c

theorem valid (hc : c ∈ good) : Valid [1,2,3,2,1] (data c) where
  wf := by decide
  size := by
    intro k hk he
    change k ≤ 4 at he
    interval_cases k
    · exact box_size 2 1
    · exact box_size 2 2
    · exact sized (pair c) rfl (pair_full hc)
    · exact sized_one (nonzero hc)
  cut := by
    intro k hk he
    change 4 < k at he
    obtain ⟨m,rfl⟩ : ∃ m, k = m+5 := ⟨k-5,by omega⟩
    rfl
  support := fun k _ f hf a ha ↦ (degrees c k f hf).1 a ha.ne'
  step := by
    intro k _ f hf i
    obtain ⟨ht,hb⟩ := degrees c k f hf
    match k with
    | 0 | _+5 => contradiction
    | 1 => rw [ht.first]; exact Submodule.zero_mem _
    | 2 =>
      exact read_box (R := data c) (n := 2) (k := 1) (by decide) Set.Subset.rfl
        (ht.shifted i) (hb.shifted i)
    | 3 =>
      exact read_box (R := data c) (n := 2) (k := 2) (by decide) Set.Subset.rfl
        (ht.shifted i) (hb.shifted i)
    | 4 =>
      obtain rfl := Set.mem_singleton_iff.mp hf
      by_cases hi : i < 2
      · exact read (k := 3) (by decide) (show shift i (binary 4 c) ∈ Set.range (pair c)
          from ⟨⟨i,hi⟩,rfl⟩)
      have hz : shift i (binary 4 c) = 0 := by
        funext a
        rw [shift_eval]
        split
        · rfl
        exact hb _ (fun h ↦ hi (h _ (Multiset.mem_cons_self _ _)))
      rw [hz];exact Submodule.zero_mem _

theorem lower : ModalityAtLeast [1,2,3,2,1] 1 := by
  refine single_lower (n := 2) good data (fun _ ↦ valid) ?_ (k := 4) (by decide)
    (binary 4) (fun _ _ ↦ rfl) (fun x _ ↦ (binary_support x).1) (fun _ ↦ nonzero)
    (fun i ↦ binaryWord 4 i.val) (fun i ↦ binary_card (by omega)) (fun x _ ↦ binary_at x) ?_
  · intro x _ B
    apply letters_box B rfl
    exact fun k _ f hf i _ ↦ (degrees x k f hf).1 _ (by simp;omega)
  · have h : AlgebraicSet goodᶜ := by
      have p (i) : PolyOn id (fun x : Vec 5 ↦ x i) := PolyOn.coord id _
      simpa [good,Set.compl_setOf] using algebraic_equation ((p 0).mul (p 2)) ((p 1).mul (p 1))
    have hu : good.Nonempty := ⟨basisVector 1,by simp [good,basisVector,Pi.single_apply]⟩
    rw [Quad.dim_of_algebraic_compl h hu,Fintype.card_fin]

end HilbertModality.Rows.Quartic
