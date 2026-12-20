import HilbertModality.BinarySpan
import HilbertModality.BinaryParameter
import HilbertModality.AffineTables

/-! Coordinates in the two chains x,...,x^e and z,...,x^(b-1) z.
Multiplication is affine in the one scalar of the normalized equation. -/
noncomputable section
namespace HilbertModality.Binary
open Module

abbrev Index (e b : ℕ) := Fin e ⊕ Fin b
abbrev Label (e b : ℕ) := Fin (b+1) × Fin (e+1) × Fin (e+1)

variable {e b d : ℕ} (I : Index e b ≃ Fin d)

def pureVec (n : ℕ) : Vec d :=
  if h : n < e then basisVector (I (.inl ⟨n,h⟩)) else 0

def mixedVec (n : ℕ) : Vec d :=
  if h : n < b then basisVector (I (.inr ⟨n,h⟩)) else 0

def base (l : Label e b) : Index e b → Index e b → Vec d
  | .inl i,.inl j => pureVec I (i.val+j.val+1)
  | .inl i,.inr j => mixedVec I (i.val+j.val+1)
  | .inr i,.inl j => mixedVec I (i.val+j.val+1)
  | .inr i,.inr j => mixedVec I (i.val+j.val+l.1.val) + pureVec I (i.val+j.val+l.2.1.val)

def slope (l : Label e b) : Index e b → Index e b → Vec d
  | .inr i,.inr j => pureVec I (i.val+j.val+l.2.2.val)
  | _,_ => 0

variable {A : LocalModel} {x z : A.carrier}

def words (x z : A.carrier) : Index e b → A.carrier :=
  Sum.elim (fun i ↦ x^(i.val+1)) (fun i ↦ x^i.val*z)

def readWords (x z : A.carrier) : Vec d →ₗ[ℂ] A.carrier :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (words (A := A) x z ∘ I.symm)

theorem read_basis (x z : A.carrier) (i : Index e b) :
    readWords (A := A) I x z (basisVector (I i)) = words (A := A) x z i := by
  rw [show basisVector (I i) = Pi.basisFun ℂ (Fin d) (I i) from
    (Pi.basisFun_apply ℂ (Fin d) (I i)).symm]
  simp only [readWords,Basis.constr_basis,Function.comp_apply,I.symm_apply_apply]

theorem read_pure (hz : x^(e+1) = 0) (n : ℕ) :
    readWords (A := A) I x z (pureVec I n) = x^(n+1) := by
  unfold pureVec
  split
  · rw [read_basis];rfl
  · rw [map_zero,pow_eq_zero_of_le (by omega : e+1 ≤ n+1) hz]

theorem read_mixed (hm : x^b*z = 0) (n : ℕ) :
    readWords (A := A) I x z (mixedVec I n) = x^n*z := by
  unfold mixedVec
  split
  · rw [read_basis];rfl
  · rename_i hn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
    rw [map_zero,pow_add,mul_assoc,hm,mul_zero]

theorem read_product (l : Label e b) (c : ℂ) (hz : x^(e+1) = 0) (hm : x^b*z = 0)
    (he : z^2 = x^l.1.val*z + x^(l.2.1.val+1) + c • x^(l.2.2.val+1))
    (i j : Index e b) :
    readWords (A := A) I x z (base I l i j + c • slope I l i j) =
      readWords (A := A) I x z (basisVector (I i))*readWords (A := A) I x z (basisVector (I j)) := by
  rw [read_basis,read_basis]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [base,slope,smul_zero,add_zero,map_add,map_smul,read_pure I hz,
      read_mixed I hm,words,Sum.elim_inl,Sum.elim_inr,pow_add,pow_one,map_zero]
  · ring
  · ring
  · ring
  · simp only [pow_add,pow_one,Algebra.smul_def] at he ⊢
    linear_combination -(x^i.val*x^j.val)*he

end HilbertModality.Binary
