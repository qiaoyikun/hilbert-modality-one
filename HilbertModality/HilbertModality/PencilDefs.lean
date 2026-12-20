import HilbertModality.Statements

/-! A diagonal pencil whose four output directions have coordinates 0, ∞, 1 and t. -/

noncomputable section
namespace HilbertModality.Pencil

def a : Vec 6 := basisVector 4
def b : Vec 6 := basisVector 5

def p (t : ℂ) : Fin 4 → Vec 6 := ![a, b, a + b, a + t • b]

def idx (i : Fin 4) : Fin 6 := i.castLE (by decide)

def law (t : ℂ) : Law 6 :=
  LinearMap.mk₂ ℂ (fun u v ↦ ∑ i : Fin 4, (u (idx i) * v (idx i)) • p t i)
    (by intros; simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.smul_sum, smul_smul])
    (by intros; simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.smul_sum, smul_smul])

theorem law_apply (t : ℂ) (u v : Vec 6) :
    law t u v = ∑ i : Fin 4, (u (idx i) * v (idx i)) • p t i := rfl

theorem idx_injective : Function.Injective idx :=
  fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin 6 ↦ i.val) h)

theorem law_basis (t : ℂ) (i : Fin 4) (x : Vec 6) :
    law t (basisVector (idx i)) x = x (idx i) • p t i := by
  rw [law_apply, Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ h
    simp [basisVector, Pi.single_apply, idx_injective.ne h]
  · simp

theorem law_comm (t : ℂ) (u v : Vec 6) : law t u v = law t v u := by
  rw [law_apply, law_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

theorem p_ne_zero (t : ℂ) (i : Fin 4) : p t i ≠ 0 := by
  intro h
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp [p, a, b, basisVector] at h4 h5

end HilbertModality.Pencil
