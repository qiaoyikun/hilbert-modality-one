import HilbertModality.BinaryTable

/-! The one-parameter upper bound for all binary tails of length at least two. -/
noncomputable section
namespace HilbertModality.Binary
variable {A : LocalModel} {x z : A.carrier} {e b : ℕ}

theorem bounded (hz : x^(e+1) = 0) (hm : x^b*z = 0)
    {r j k : ℕ} {c : ℂ} (he : z^2 = x^r*z + x^(j+1) + c • x^(k+1)) :
    ∃ l : Label e b, z^2 = x^l.1.val*z + x^(l.2.1.val+1) + c • x^(l.2.2.val+1) := by
  have hp (n : ℕ) : x^(min n e+1) = x^(n+1) := by
    rcases le_total n e with hn | hn
    · rw [min_eq_left hn]
    rw [min_eq_right hn,hz,pow_eq_zero_of_le (Nat.succ_le_succ hn) hz]
  have hq : x^(min r b)*z = x^r*z := by
    rcases le_total r b with hr | hr
    · rw [min_eq_left hr]
    rw [min_eq_right hr,hm]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [pow_add,mul_assoc,hm,mul_zero]
  refine ⟨(⟨min r b,by omega⟩,⟨min j e,by omega⟩,⟨min k e,by omega⟩),?_⟩
  exact he.trans (by dsimp only;rw [hq,hp,hp])

theorem upper (t s : ℕ) (hs : 2 ≤ s) : ModalityAtMost (H t s) 1 := by
  let b := t+2
  let e := b+s
  let d := radicalDim (H t s)
  have hd : Fintype.card (Index e b) = Fintype.card (Fin d) := by
    simp [Index,e,b,d,radicalDim,H,block,List.sum_replicate]
    omega
  let I := Fintype.equivOfCardEq hd
  apply modalityAtMost_of_affine_tables
    (fun l i j ↦ base I l (I.symm i) (I.symm j))
    (fun l i j ↦ slope I l (I.symm i) (I.symm j))
  intro A ha
  obtain ⟨x,z,r,j,k,c,h,hm,he⟩ := parameter_form ha hs
  have hn := nil ha
  have hz := (h.vanish hn).1
  obtain ⟨l,hl⟩ := bounded (A := A) hz hm he
  let f := readWords (A := A) I x z
  have hp (i j : Fin d) :
      f (base I l (I.symm i) (I.symm j) + c • slope I l (I.symm i) (I.symm j)) =
        f (basisVector i)*f (basisVector j) := by
    simpa only [I.apply_symm_apply] using read_product I l c hz hm hl (I.symm i) (I.symm j)
  refine ⟨l,c,f,h.range hn f ?_ ?_ ?_ (fun i j ↦ ⟨_,hp i j⟩),hp⟩
  · exact ⟨pureVec I 0,by simpa using read_pure (A := A) (z := z) I hz 0⟩
  · exact ⟨mixedVec I 0,by simpa using read_mixed (A := A) I hm 0⟩
  · intro i
    obtain ⟨i,rfl⟩ := I.surjective i
    unfold f
    rw [read_basis]
    rcases i with i | i
    · change x^(i.val+1) ∈ maximal A
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ h.left
    · exact Ideal.mul_mem_left _ _ h.right

end HilbertModality.Binary

namespace HilbertModality

theorem rowA_upper {F : HF} (h : rowA F = true) : ModalityAtMost F 1 := by
  unfold rowA at h
  generalize F.tail.count 2 = k at h
  generalize F.tail.count 1 = s at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hs⟩,_⟩,rfl⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  exact Binary.upper t s hs

end HilbertModality
