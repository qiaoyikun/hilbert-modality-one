import HilbertModality.NarrowForms
import HilbertModality.PolynomialTables

/-! Polynomial multiplication tables and the uniform bound of two. -/
noncomputable section
namespace HilbertModality.Narrow
open Module Ternary
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation (name := phiNRead) "φ" => algebraMap ℂ A.carrier

section
variable {n s d : ℕ} (I : Words n s ≃ Fin d)
variable {r j a : ℕ} {u v w : Bool} {p q : ℂ}

def edge (l : Bool) : Vec d := tip l (otherVec I (n+1)) (pureVec I (n+1+s))

def table (r j a : ℕ) (u v w : Bool) (p q : ℂ) : Words n s → Words n s → Vec d
  | .inl i, .inl l => pureVec I (i.val+l.val+1)
  | .inl i, .inr (.inl l) | .inr (.inl l), .inl i => otherVec I (i.val+l.val+1)
  | .inr (.inl i), .inr (.inl l) =>
    otherVec I (i.val+l.val+r)+pureVec I (i.val+l.val+j)+p • pureVec I (i.val+l.val+a)
  | .inr (.inl l), .inr (.inr _) | .inr (.inr _), .inr (.inl l) =>
    if l.val = 0 then value u • edge I v else 0
  | .inr (.inr _), .inr (.inr _) => q • edge I w
  | _, _ => 0

theorem mixed_zero (hy : x^(n+2)*y = 0) (i : ℕ) (hi : n+2 ≤ i) : x^i*y = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add,mul_assoc,hy,mul_zero]

theorem zprod (hz : x*z = 0)
    (ht : y*z = value u • tip v (x^(n+1)*y) (x^(n+2+s))) (i : ℕ) :
    x^i*y*z = if i = 0 then value u • tip v (x^(n+1)*y) (x^(n+2+s)) else 0 := by
  cases i with
  | zero => simpa using ht
  | succ i =>
    rw [if_neg (by omega),pow_succ]
    linear_combination x^i*y*hz

theorem product (hx : x^(n+2+s+1) = 0) (hz : x*z = 0) (hy : x^(n+2)*y = 0)
    (hs : y^2 = x^r*y+x^(j+1)+p • x^(a+1))
    (ht : y*z = value u • tip v (x^(n+1)*y) (x^(n+2+s)))
    (hw : z^2 = q • tip w (x^(n+1)*y) (x^(n+2+s))) (i l : Words n s) :
    readWords (A := A) I x z (fun k ↦ x^k*y) (table I r j a u v w p q i l) =
      words (A := A) x z (fun k ↦ x^k*y) i * words (A := A) x z (fun k ↦ x^k*y) l := by
  let f := readWords (A := A) I x z (fun k ↦ x^k*y)
  have hf (b : Bool) : f (edge I b) = tip b (x^(n+1)*y) (x^(n+2+s)) := by
    unfold f edge
    cases b <;> simp only [tip, Bool.false_eq_true,if_false,if_true,read_pure _ _ _ _ hx,
      read_other _ _ _ _ (mixed_zero hy),show n+1+s+1=n+2+s by omega]
  unfold f at hf
  rcases i with i|i|i <;> rcases l with l|l|l <;>
    simp only [table,words,Sum.elim_inl,Sum.elim_inr,apply_ite,map_zero,map_add,map_smul,
      read_pure _ _ _ _ hx,read_other _ _ _ _ (mixed_zero hy),hf]
  · simp only [pow_add,pow_one];ring
  · simp only [pow_add,pow_one];ring
  · rw [pow_succ,mul_assoc,hz,mul_zero]
  · simp only [pow_add,pow_one];ring
  · simp only [pow_add,pow_one,Algebra.smul_def] at hs ⊢
    linear_combination -x^i.val*x^l.val*hs
  · exact (zprod hz ht _).symm
  · rw [mul_comm z,pow_succ,mul_assoc,hz,mul_zero]
  · rw [mul_comm z];exact (zprod hz ht _).symm
  · rw [← pow_two,hw]

abbrev Code (n s : ℕ) :=
  Fin (n+3) × Fin (n+2+s+1) × Fin (n+2+s+1) × Bool × Bool × Bool

def planeTable (k : Code n s) (t : Vec 2) : Words n s → Words n s → Vec d :=
  table I k.1.val k.2.1.val k.2.2.1.val k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 (t 0) (t 1)

open MvPolynomial in
theorem polynomial (k : Code n s) (i j : Words n s) (l : Fin d) :
    ∃ g : MvPolynomial (Fin 2) ℂ, ∀ t, eval t g = planeTable I k t i j l := by
  rcases k with ⟨r,j',a,u,v,w⟩
  rcases i with i|i|i <;> rcases j with j|j|j <;> simp only [planeTable,table]
  all_goals first
    | exact ⟨C _,fun _ ↦ by rw [eval_C]⟩
    | skip
  · exact ⟨C ((otherVec I (i.val+j.val+r.val)+pureVec I (i.val+j.val+j'.val)) l)
        + MvPolynomial.X 0 * C (pureVec I (i.val+j.val+a.val) l),
      fun t ↦ by simp⟩
  · exact ⟨MvPolynomial.X 1 * C (edge I w l),fun t ↦ by simp⟩

theorem pure_cut (hx : x^(e+1) = 0) (i : ℕ) : x^(min i e+1) = x^(i+1) := by
  rcases le_total i e with hi|hi
  · rw [min_eq_left hi]
  rw [min_eq_right hi,hx,pow_eq_zero_of_le (by omega : e+1 ≤ i+1) hx]

theorem shapeTable (hn : maximal A^(n+2+s+1) = ⊥)
    (h : Shape A (n+1) (n+2+s) r j a u v w p q) :
    ∃ (k : Code n s) (f : Vec d →ₗ[ℂ] A.carrier), LinearMap.range f = powerSpace A 1 ∧
      ∀ i l, f (planeTable I k ![p,q] (I.symm i) (I.symm l)) =
        f (basisVector i)*f (basisVector l) := by
  obtain ⟨x,y,z,h,hz,hy,hs,ht,hw⟩ := h
  have hx := Ideal.pow_mem_pow h.left (n+2+s+1)
  rw [hn] at hx
  change x^(n+2+s+1) = 0 at hx
  let k : Code n s := (⟨min r (n+2),by omega⟩,⟨min j (n+2+s),by omega⟩,
    ⟨min a (n+2+s),by omega⟩,u,v,w)
  have hm : x^(min r (n+2))*y = x^r*y := by
    rcases le_total r (n+2) with hr|hr
    · rw [min_eq_left hr]
    rw [min_eq_right hr,hy,mixed_zero hy r hr]
  have hp := product (r := min r (n+2)) (j := min j (n+2+s)) (a := min a (n+2+s))
    (p := p) I hx hz hy (by rw [hm,pure_cut hx,pure_cut hx,hs]) ht hw
  refine ⟨k,_,read_range I x z (fun i ↦ x^i*y) h hn (by simp)
    (fun i ↦ Ideal.mul_mem_left _ _ h.mid) (fun i l ↦ ⟨_,hp i l⟩),?_⟩
  intro i l
  obtain ⟨i,rfl⟩ := I.surjective i
  obtain ⟨l,rfl⟩ := I.surjective l
  rw [I.symm_apply_apply,I.symm_apply_apply,read_basis,read_basis]
  exact hp i l

end

theorem upper {n s : ℕ} (hs : 1 ≤ s) : ModalityAtMost (H n s) 2 := by
  have hd : Fintype.card (Words n s) = Fintype.card (Fin (radicalDim (H n s))) := by
    simp [Words,H,radicalDim,block,List.sum_replicate]
    omega
  let I := Fintype.equivOfCardEq hd
  apply modalityAtMost_of_polynomial_tables
    (fun k t i j ↦ planeTable I k t (I.symm i) (I.symm j))
  · exact fun k i j ↦ polynomial I k (I.symm i) (I.symm j)
  intro A ha
  have hn := ha.2.2.1
  rw [degree] at hn
  obtain ⟨_,_,_,_,_,_,p,q,h⟩ := shapes ha hs
  obtain ⟨k,f,hr,hf⟩ := shapeTable I hn h
  exact ⟨k,![p,q],f,hr,hf⟩

theorem allPositive (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    ModalityAtMost (narrow k s) 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact upper (n := n) hs

theorem exactRange (k s : ℕ) (hk : 3 ≤ k) (hr : exactTwoRange k s = true) :
    ModalityAtMost (narrow k s) 2 := by
  simp only [exactTwoRange,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  exact allPositive k s (by omega) (by omega)
end HilbertModality.Narrow
