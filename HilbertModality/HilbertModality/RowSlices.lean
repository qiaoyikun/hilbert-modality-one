import HilbertModality.RowTangent

/-! Coefficient rows and the contractions of homogeneous rows. -/
noncomputable section
namespace HilbertModality.Rows
open Lex Module
variable {R : System} {n k : ℕ}

def delta (b : W) : Row := fun a ↦ if a = b then 1 else 0

def plain (s : Finset W) : Set Row := Set.range fun a : s ↦ delta a.val

def Supported (k : ℕ) (f : Row) := ∀ a : W, a.card ≠ k → f a = 0

def Bounded (n : ℕ) (f : Row) := ∀ a : W, ¬fits n a → f a = 0

theorem full_pivots {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Row}
    (w : ι → W) (hc : ∀ i, (w i).card = k)
    (he : ∀ i j, f j (w i) = if i = j then 1 else 0) : Full k f := by
  apply top_unique
  rw [← (Pi.basisFun ℂ ι).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨w i,hc i,?_⟩
  funext j
  simp [Pi.basisFun_apply,Pi.single_apply,he,eq_comm]

theorem plain_size {s : Finset W} (h : ∀ a ∈ s, a.card = k) :
    Sized k s.card (plain s) := by
  refine sized (fun a : s ↦ delta a.val) (Fintype.card_coe _) ?_
  apply full_pivots (fun a : s ↦ a.val) (fun i ↦ h i i.property)
  intro i j
  simp [delta,Subtype.val_inj]

theorem box_size (n k : ℕ) : Sized k (monomialCount n k) (plain (box n k)) := by
  rw [monomialCount,← Nat.multichoose_eq,← box_card]
  exact plain_size fun _ h ↦ (mem_box.mp h).1

theorem delta_mem {s : Finset W} {a : W} (h : a ∈ s) : delta a ∈ plain s :=
  ⟨⟨a,h⟩,rfl⟩

theorem plain_mem {s : Finset W} {f : Row} (h : f ∈ plain s) :
    ∃ a ∈ s, f = delta a := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,a.property,rfl⟩

theorem read_plain {f : Row} {s : Finset W}
    (hs : plain s ⊆ R k) (hk : 0 < k) (hf : ∀ a ∉ s, f a = 0) : f ∈ reads R := by
  have he : f = ∑ a ∈ s, f a • delta a := by
    funext a
    by_cases ha : a ∈ s <;> simp [Finset.sum_apply,delta,ha,hf]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (read hk (hs (delta_mem ha)))

theorem read_box {f : Row} (hk : 0 < k) (hs : plain (box n k) ⊆ R k)
    (ht : Supported k f) (hb : Bounded n f) : f ∈ reads R := by
  apply read_plain hs hk
  intro a ha
  by_cases h : a.card = k
  · exact hb a (fun hf ↦ ha (mem_box.mpr ⟨h,hf⟩))
  exact ht a h

theorem box_mem {f : Row} (h : f ∈ plain (box n k)) :
    Supported k f ∧ Bounded n f := by
  obtain ⟨a,ha,rfl⟩ := plain_mem h
  obtain ⟨hc,hf⟩ := mem_box.mp ha
  constructor
  · exact fun b hb ↦ if_neg (fun he : b = a ↦ hb (he ▸ hc))
  · exact fun b hb ↦ if_neg (fun he : b = a ↦ hb (he ▸ hf))

theorem shift_eval (i : ℕ) (f : Row) (a : W) : shift i f a =
    if a = 0 then 0 else f (i ::ₘ a) := rfl

theorem Supported.shifted {f : Row} (h : Supported (k+1) f) (i : ℕ) :
    Supported k (shift i f) := by
  intro a ha
  rw [shift_eval]
  split
  · rfl
  exact h _ (by simp [ha])

theorem Bounded.shifted {f : Row} (h : Bounded n f) (i : ℕ) :
    Bounded n (shift i f) := by
  intro a ha
  rw [shift_eval]
  split
  · rfl
  exact h _ (fun h ↦ ha (fun j hj ↦ h j (Multiset.mem_cons_of_mem hj)))

theorem Supported.first {f : Row} (h : Supported 1 f) (i : ℕ) : shift i f = 0 := by
  funext a
  by_cases ha : a = 0
  · simp [ha,shift_eval]
  exact h.shifted i _ (mt Multiset.card_eq_zero.mp ha)

end HilbertModality.Rows

/-! A binary form is indexed by the number of occurrences of the second letter. -/
namespace HilbertModality.Rows
open Multiset
variable {k : ℕ}

def binaryWord (k j : ℕ) : W := replicate (k-j) 0 + replicate j 1

theorem binary_card {j : ℕ} (hj : j ≤ k) : (binaryWord k j).card = k := by
  simp only [binaryWord,card_add,card_replicate]
  omega

theorem binary_count (k j : ℕ) : (binaryWord k j).count 1 = j := by
  simp [binaryWord,count_replicate]

theorem binary_fits (k j : ℕ) : fits 2 (binaryWord k j) := by
  intro i hi
  simp [binaryWord,mem_replicate] at hi
  rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

def binary (k : ℕ) (c : Vec (k+1)) : Row := fun a ↦
  if h : a ∈ Lex.box 2 k then
    c ⟨a.count 1, Nat.lt_succ_of_le ((count_le_card 1 a).trans_eq (Lex.mem_box.mp h).1)⟩
  else 0

theorem binary_at (c : Vec (k+1)) (j : Fin (k+1)) :
    binary k c (binaryWord k j.val) = c j := by
  have h := Lex.mem_box.mpr ⟨binary_card (show j.val ≤ k by omega),binary_fits k j.val⟩
  rw [binary,dif_pos h]
  exact congrArg c (Fin.ext (binary_count _ _))

theorem binary_support (c : Vec (k+1)) : Supported k (binary k c) ∧ Bounded 2 (binary k c) := by
  constructor
  · exact fun a h ↦ dif_neg (fun he ↦ h (Lex.mem_box.mp he).1)
  · exact fun a h ↦ dif_neg (fun he ↦ h (Lex.mem_box.mp he).2)

theorem sized_one {f : Row} (h : ∃ a : W, a.card = k ∧ f a ≠ 0) : Sized k 1 {f} := by
  obtain ⟨a,ha,hn⟩ := h
  refine ⟨fun _ ↦ f,Set.range_const,full_by_test ?_⟩
  intro L hL
  apply LinearMap.ext
  intro x
  have hx : x = (x 0 / f a) • (fun _ : Fin 1 ↦ f a) := by
    funext i
    rw [Subsingleton.elim i 0,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn]
  rw [hx,map_smul,hL a ha,smul_zero,LinearMap.zero_apply]

end HilbertModality.Rows
