import HilbertModality.TernarySpan
import HilbertModality.ResonanceLaw
import HilbertModality.AffineTables

/-! For both leading types on a pure plateau take s = 0 and two strings of equal length. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module
abbrev Index (n : ℕ) := Resonance.Words (n+3)
variable {n d : ℕ} (I : Index n ≃ Fin d)

def pureVec (i : ℕ) : Vec d :=
  if h : i < n+3 then basisVector (I (.inl ⟨i,h⟩)) else 0

def otherVec (i : ℕ) : Vec d :=
  if h : i < n+3 then basisVector (I (.inr (.inl ⟨i,h⟩))) else 0

def thirdVec : Vec d := basisVector (I (.inr (.inr ())))

variable {A : LocalModel} (x z : A.carrier) (v : ℕ → A.carrier)

def words : Index n → A.carrier :=
  Sum.elim (fun i ↦ x^(i.val+1)) (Sum.elim (fun i ↦ v i.val) (fun _ ↦ z))

def readWords : Vec d →ₗ[ℂ] A.carrier :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (words (A := A) x z v ∘ I.symm)

theorem read_basis (i : Index n) :
    readWords (A := A) I x z v (basisVector (I i)) = words (A := A) x z v i := by
  rw [show basisVector (I i) = Pi.basisFun ℂ (Fin d) (I i) from
    (Pi.basisFun_apply ℂ (Fin d) (I i)).symm]
  simp only [readWords,Basis.constr_basis,Function.comp_apply,I.symm_apply_apply]

theorem read_third : readWords (A := A) I x z v (thirdVec I) = z := by
  rw [thirdVec,read_basis]; rfl

theorem read_pure (hx : x^(n+4) = 0) (i : ℕ) :
    readWords (A := A) I x z v (pureVec I i) = x^(i+1) :=
  Narrow.read_pure (A := A) (n := n+1) (s := 0) I x z v hx i

theorem read_other (hv : ∀ i, n+3 ≤ i → v i = 0) (i : ℕ) :
    readWords (A := A) I x z v (otherVec I i) = v i :=
  Narrow.read_other (A := A) (n := n+1) (s := 0) I x z v hv i

theorem read_range {y : A.carrier} (h : Gen A x y z) (hn : maximal A ^ (n+4) = ⊥)
    (hy : v 0 = y) (hv : ∀ i, v i ∈ maximal A)
    (hp : ∀ i j : Index n, words (A := A) x z v i * words (A := A) x z v j ∈
      LinearMap.range (readWords (A := A) I x z v)) :
    LinearMap.range (readWords (A := A) I x z v) = powerSpace A 1 :=
  Narrow.read_range (A := A) (n := n+1) (s := 0) I x z v h hn hy hv hp

end HilbertModality.Ternary.Ten

/-! Multiplication in the words x^(i+1), y^(i+1), z when xy vanishes. -/
namespace HilbertModality.Ternary.Ten
variable {n d : ℕ} (I : Index n ≃ Fin d)

def forkBase (b c l m : ℂ) : Index n → Index n → Vec d
  | .inl i, .inl j => pureVec I (i.val+j.val+1)
  | .inr (.inl i), .inr (.inl j) => otherVec I (i.val+j.val+1)
  | .inl i, .inr (.inr _) | .inr (.inr _), .inl i =>
    if i.val = 0 then b • otherVec I (n+2) else 0
  | .inr (.inl j), .inr (.inr _) | .inr (.inr _), .inr (.inl j) =>
    if j.val = 0 then c • pureVec I (n+2) else 0
  | .inr (.inr _), .inr (.inr _) => m • pureVec I (n+2) + l • otherVec I (n+2)
  | _, _ => 0

variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier

private theorem orthogonal (h : x*y = 0) (i j : ℕ) : x^(i+1)*y^(j+1) = 0 := by
  rw [pow_succ,pow_succ,mul_mul_mul_comm,h,mul_zero]

private theorem endpoint {a : ℂ} (h : x*y = 0) (he : x*z = φ a*y^(n+3)) (i : ℕ) :
    x^(i+1)*z = if i = 0 then φ a*y^(n+3) else 0 := by
  cases i with
  | zero => simpa using he
  | succ i =>
    rw [if_neg (by omega),pow_succ,mul_assoc,he,mul_left_comm,orthogonal h,mul_zero]

theorem forkProduct {b c l m : ℂ}
    (hx : x^(n+4) = 0) (hy : y^(n+4) = 0) (h0 : x*y = 0)
    (h1 : x*z = φ b*y^(n+3)) (h2 : y*z = φ c*x^(n+3))
    (h3 : z^2 = φ m*x^(n+3)+φ l*y^(n+3)) (i j : Index n) :
    readWords (A := A) I x z (fun k ↦ y^(k+1)) (forkBase I b c l m i j) =
      words (A := A) x z (fun k ↦ y^(k+1)) i * words (A := A) x z (fun k ↦ y^(k+1)) j := by
  have hv (k : ℕ) (hk : n+3 ≤ k) : y^(k+1) = 0 := pow_eq_zero_of_le (by omega) hy
  have h0' : y*x = 0 := by rw [mul_comm,h0]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [forkBase,words,Sum.elim_inl,Sum.elim_inr,apply_ite, map_zero,map_add,map_smul,
      read_pure (A := A) I x z _ hx,read_other (A := A) I x z (fun k ↦ y^(k+1)) hv]
  all_goals try simp only [Algebra.smul_def]
  · rw [← pow_add,show i.val+j.val+1+1=i.val+1+(j.val+1) by omega]
  · rw [orthogonal h0]
  · rw [endpoint h0 h1]
  · rw [orthogonal h0']
  · rw [← pow_add,show i.val+j.val+1+1=i.val+1+(j.val+1) by omega]
  · rw [endpoint h0' h2]
  · rw [mul_comm z,endpoint h0 h1]
  · rw [mul_comm z,endpoint h0' h2]
  · rw [← pow_two,h3]

end HilbertModality.Ternary.Ten

/-! Multiplication in the words x^(i+1), x^i y, z. Only z² has a variable coefficient. -/
namespace HilbertModality.Ternary.Ten
variable {n d : ℕ} (I : Index n ≃ Fin d)

def mixedTop (c b : ℂ) (i : ℕ) : Vec d :=
  b • pureVec I (i+(n+2)) + c • otherVec I (i+(n+2))

def squareBase (p : ℕ) (c b m : ℂ) : Index n → Index n → Vec d
  | .inl i, .inl j => pureVec I (i.val+j.val+1)
  | .inl i, .inr (.inl j) => otherVec I (i.val+j.val+1)
  | .inr (.inl i), .inl j => otherVec I (i.val+j.val+1)
  | .inr (.inl i), .inr (.inl j) => pureVec I (i.val+j.val+(p-1))
  | .inr (.inl i), .inr (.inr _) => mixedTop I c b i.val
  | .inr (.inr _), .inr (.inl j) => mixedTop I c b j.val
  | .inr (.inr _), .inr (.inr _) => m • pureVec I (n+2)
  | _, _ => 0

def squareSlope : Index n → Index n → Vec d
  | .inr (.inr _), .inr (.inr _) => otherVec I (n+2)
  | _, _ => 0

variable {A : LocalModel} {x y z : A.carrier}
local notation "φ" => algebraMap ℂ A.carrier

theorem squareProduct {p : ℕ} {c b l m : ℂ} (hp : 3 ≤ p)
    (hx : x^(n+4) = 0) (hy : x^(n+3)*y = 0) (h0 : x*z = 0) (h1 : y^2 = x^p)
    (h2 : y*z = φ b*x^(n+3)+φ c*x^(n+2)*y)
    (h3 : z^2 = φ m*x^(n+3)+φ l*x^(n+2)*y) (i j : Index n) :
    readWords (A := A) I x z (fun k ↦ x^k*y)
      (squareBase I p c b m i j + l • squareSlope I i j) =
      words (A := A) x z (fun k ↦ x^k*y) i * words (A := A) x z (fun k ↦ x^k*y) j := by
  have hv (k : ℕ) (hk : n+3 ≤ k) : x^k*y = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add,mul_assoc,hy,mul_zero]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [squareBase,squareSlope,mixedTop,words,Sum.elim_inl,Sum.elim_inr,
      smul_zero,add_zero,map_zero,map_add,map_smul,read_pure I _ _ _ hx,
      read_other (A := A) I x z (fun k ↦ x^k*y) hv]
  all_goals try simp only [Algebra.smul_def]
  · rw [← pow_add,show i.val+j.val+1+1=i.val+1+(j.val+1) by omega]
  · rw [← mul_assoc,← pow_add,show i.val+j.val+1=i.val+1+j.val by omega]
  · rw [pow_succ,mul_assoc,h0,mul_zero]
  · rw [mul_right_comm _ y,← pow_add,show i.val+j.val+1=i.val+(j.val+1) by omega]
  · rw [show i.val+j.val+(p-1)+1=i.val+j.val+p by omega,pow_add,pow_add]
    linear_combination -(x^i.val*x^j.val)*h1
  · rw [show i.val+(n+2)+1=i.val+(n+3) by omega,pow_add x i.val,pow_add x i.val]
    linear_combination -x^i.val*h2
  · rw [mul_comm z,pow_succ,mul_assoc,h0,mul_zero]
  · rw [show j.val+(n+2)+1=j.val+(n+3) by omega,pow_add x j.val,pow_add x j.val]
    linear_combination -x^j.val*h2
  · linear_combination -h3

end HilbertModality.Ternary.Ten
