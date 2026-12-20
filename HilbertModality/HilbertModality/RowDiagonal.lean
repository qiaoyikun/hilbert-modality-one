import HilbertModality.BendCompare
import HilbertModality.RowAction

noncomputable section
namespace HilbertModality.Rows
open TopLayer
variable {n m : ℕ} {A : Subst n} {a : W} {p : Row}

theorem diagonal_pull (hn : m ≤ n) {t : Point}
    (he : ∀ i < m, act A (axis i) = t i • axis i)
    (ha : fits m a) (hp : Bounded m p) :
    pull A a p = ev t a * p a := by
  induction a using Multiset.induction_on generalizing p with
  | empty => simp [ev]
  | cons i a ih =>
    have hi := ha _ (Multiset.mem_cons_self _ _)
    have ht := hi.trans_le hn
    have hA (j : Fin n) (hj : j.val < m) :
        A i j = if i = j.val then t j.val else 0 := by
      rw [← act_axis A j i,he _ hj,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_one,mul_zero]
    rw [pull_cons,Finset.sum_eq_single_of_mem (⟨i,ht⟩ : Fin n) (Finset.mem_univ _)]
    · have ha' : fits m a := fun j hj ↦ ha j (Multiset.mem_cons_of_mem hj)
      have hp' : Bounded m (fun b ↦ p (i ::ₘ b)) := by
        intro b hb;exact hp _ fun hh ↦ hb fun j hj ↦ hh _ (Multiset.mem_cons_of_mem hj)
      rw [hA _ hi,if_pos rfl,ih ha' hp',ev_cons,smul_eq_mul,mul_assoc]
    intro j _ hj
    by_cases h : j.val < m
    · rw [hA _ h,if_neg (fun e ↦ hj (Fin.ext e.symm)),zero_smul]
    rw [pull_vanish A (f := fun x ↦ p (j.val ::ₘ x))
      (fun _ _ _ ↦ hp _ (fun hf ↦ h (hf _ (Multiset.mem_cons_self _ _)))),smul_zero]

theorem scalar_pull (hn : m ≤ n) {s : ℂ}
    (he : ∀ i < m, act A (axis i) = s • axis i)
    (ha : fits m a) (hp : Bounded m p) : pull A a p = s^a.card * p a := by
  rw [diagonal_pull hn (t := fun _ ↦ s) he ha hp]
  suffices h : ev (fun _ ↦ s) a = s^a.card by rw [h]
  clear ha
  induction a using Multiset.induction_on with
  | empty => simp [ev]
  | cons i a ih => rw [ev_cons,ih,Multiset.card_cons,pow_succ']

theorem binary_ev (p : Point) (r j : ℕ) :
    ev p (binaryWord r j) = p 0 ^ (r-j) * p 1 ^ j := by
  rw [binaryWord,ev_add,ev_pure,ev_pure]

end HilbertModality.Rows
