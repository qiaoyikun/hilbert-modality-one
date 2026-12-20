import HilbertModality.BinaryModel
import HilbertModality.BinarySquare

/-! Finiteness from bounded presentations. The first t+2 positive degrees
of H t s have dimension two. The next s degrees have dimension one. -/
noncomputable section
namespace HilbertModality.Binary
open Module

def H (t s : ℕ) : HF := 1 :: 2 :: 2 :: (block 2 t ++ block 1 s)

theorem degree (t s : ℕ) : lastDegree (H t s) = t+2+s := by
  simp [H,block,lastDegree]
  omega

theorem size (t s : ℕ) : (H t s).sum = (t+2+s+1)+(t+2) := by
  simp [H,block,List.sum_replicate]
  omega

theorem cover {ι : Type} [Fintype ι] {F : HF} (R : ι → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (hc : ∀ A : LocalModel, HasHilbert A F → ∃ i, Nonempty (R i ≃ₐ[ℂ] A.carrier)) :
    FinitelyManyClasses F := by
  apply FinitelyManyClasses.of_models R
  intro A ha
  obtain ⟨i,⟨e⟩⟩ := hc A ha
  exact ⟨i,⟨e.symm⟩⟩

variable {t s : ℕ} {A : LocalModel}

theorem nil (ha : HasHilbert A (H t s)) : maximal A ^ (t+2+s+1) = ⊥ := by
  rw [← degree]
  exact ha.2.2.1

theorem form (ha : HasHilbert A (H t s)) :
    ∃ (x y : A.carrier) (k : ℕ), Gen A x y ∧ k ≤ t+2+s+1 ∧ y^2 = x^k := by
  rw [← degree]
  exact square_form ha

theorem Gen.vanish {x y : A.carrier} {e : ℕ} (h : Gen A x y) (hn : maximal A ^ (e+1) = ⊥) :
    x^(e+1) = 0 ∧ x^e*y = 0 := by
  have hx := Ideal.pow_mem_pow h.left (e+1)
  have hy : x^e*y ∈ maximal A ^ (e+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) h.right
  rw [hn] at hx hy
  exact ⟨hx,hy⟩

theorem constant_finite (t : ℕ) : FinitelyManyClasses (H t 0) := by
  let e := t+2
  apply cover (fun k : Fin (e+2) ↦ Alg (e+1) e k.val (e+1))
  intro A ha
  obtain ⟨x,y,k,h,hk,he⟩ := form ha
  have hn := nil ha
  obtain ⟨hd,hm⟩ := h.vanish hn
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,presentation h ⟨_,hn⟩ hd he ?_ ?_⟩
  · exact hm.trans hd.symm
  · rw [ha.finrank_sum,size]

end HilbertModality.Binary
