import HilbertModality.JetChanges

/-! Splitting off a nonsingular quadratic direction at arbitrary finite order. -/
noncomputable section
namespace HilbertModality.Hypersurface
open Module MvPolynomial
variable {n e k : ℕ}

section
variable {p : Poly (n+1)}

def drop (n : ℕ) : Poly (n+1) →ₐ[ℂ] Poly n := aeval (Fin.cases 0 var)
def skipHead (n : ℕ) := (up n).comp (drop n)

theorem drop_head : drop n (head n) = 0 := by simp [drop,head,var]
theorem drop_var (i : Fin n) : drop n (var i.succ) = var i := by simp [drop,var]

theorem drop_mem : Pointed (drop n) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [show var (0 : Fin (n+1)) = head n from rfl,drop_head];exact Ideal.zero_mem _
  | succ i => rw [drop_var]; exact mem _

theorem skipHead_mem : Pointed (skipHead n) := fun i ↦ up_mem.send (drop_mem i)

theorem diff_head (p : Poly (n+1)) : ∃ g, p - skipHead n p = head n * g := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,add_sub_add_comm,ha,hb,mul_add]⟩
  | mul_X p i ih =>
    obtain ⟨a,ha⟩ := ih
    cases i using Fin.cases with
    | zero =>
      refine ⟨p,?_⟩
      change p * head n - skipHead n (p * head n) = head n * p
      simp only [skipHead,AlgHom.comp_apply,map_mul,drop_head,map_zero,
        zero_mul,mul_zero,sub_zero,mul_comm]
    | succ i =>
      have he : skipHead n (var i.succ) = var i.succ := by
        rw [skipHead,AlgHom.comp_apply,drop_var,up_var]
      refine ⟨a * var i.succ,?_⟩
      change p * var i.succ - skipHead n (p * var i.succ) = _
      rw [map_mul,he,← sub_mul,ha,mul_assoc]

theorem diff_pow (hp : p ∈ M (n+1) (k+1)) :
    ∃ g ∈ M (n+1) k, p - skipHead n p = head n * g := by
  induction k generalizing p with
  | zero =>
    obtain ⟨g,hg⟩ := diff_head p
    exact ⟨g,by simp [M,Ideal.one_eq_top],hg⟩
  | succ k ih =>
    rw [M,pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      obtain ⟨a,ha,hax⟩ := ih hx
      obtain ⟨b,hb⟩ := diff_head y
      refine ⟨a*y + skipHead n x*b,(M _ _).add_mem ?_ ?_,?_⟩
      · rw [M,pow_succ];exact Ideal.mul_mem_mul ha hy
      · exact Ideal.mul_mem_right _ _ (skipHead_mem.map hx)
      rw [map_mul];linear_combination y*hax + skipHead n x*hb
    intro x y hx hy
    obtain ⟨a,ha,hax⟩ := hx
    obtain ⟨b,hb,hby⟩ := hy
    exact ⟨a+b,(M _ _).add_mem ha hb,by rw [map_add,add_sub_add_comm,hax,hby,mul_add]⟩

end

theorem half (a : Poly n) (ha : a ∈ M n k) :
    ∃ b ∈ M n k, a = 2*b := by
  refine ⟨(2:ℂ)⁻¹ • a,(M n k).restrictScalars ℂ |>.smul_mem _ ha,?_⟩
  rw [← show (algebraMap ℂ (Poly n)) 2 = 2 from map_ofNat _ _,
    ← Algebra.smul_def,smul_inv_smul₀ (by norm_num)]

/-- Improve an approximate square one degree at a time. -/
theorem refine_square {p w : Poly (n+1)} {q : Poly n} (hk : 2 ≤ k)
    (hw : w - head n ∈ M (n+1) 2) (hq : q ∈ M n 2)
    (hp : p - (w^2 + up n q) ∈ M (n+1) (k+1)) :
    ∃ w' q', w' - head n ∈ M (n+1) 2 ∧ q' ∈ M n 2 ∧
      p - (w'^2 + up n q') ∈ M (n+1) (k+2) := by
  let z := p - (w^2 + up n q)
  obtain ⟨g,hg,h⟩ := diff_pow hp
  obtain ⟨b,hb,rfl⟩ := half g hg
  refine ⟨w+b,q + drop n z,?_,?_,?_⟩
  · rw [add_sub_right_comm]
    exact (M _ _).add_mem hw (lower hb hk)
  · exact (M _ _).add_mem hq (lower (drop_mem.map hp) (by omega))
  have he : p - ((w+b)^2 + up n (q + drop n z)) =
      -(2 * (b*(w-head n)) + b*b) := by
    rw [map_add]
    change z - up n (drop n z) = head n * (2*b) at h
    unfold z at *
    linear_combination h
  rw [he]
  exact (M (n+1) (k+2)).neg_mem ((M (n+1) (k+2)).add_mem
     (Ideal.mul_mem_left _ _ (times hb hw))
    (lower (times hb hb) (by omega)))

theorem shift {w : Poly (n+1)} (hw : w - head n ∈ M (n+1) 2) :
    Near (extend w (up n)) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [show var (0 : Fin (n+1)) = head n from rfl,extend_head]
    exact hw
  | succ i => rw [extend_var,up_var,sub_self];exact Ideal.zero_mem _

theorem complete {p : Poly (n+1)} {r : Poly n} (he : 2 ≤ e)
    (hr : r ∈ M n 2) (hp : p - adjoin r ∈ M (n+1) 3) :
    ∃ q ∈ M n 2, Same e p (adjoin q) := by
  have h : ∃ w q, w - head n ∈ M (n+1) 2 ∧ q ∈ M n 2 ∧
      p - (w^2 + up n q) ∈ M (n+1) (e+1) := by
    induction e,he using Nat.le_induction with
    | base => exact ⟨head n,r,by simp [M],hr,hp⟩
    | succ i hi ih =>
      obtain ⟨w,q,hw,hq,h⟩ := ih
      exact refine_square hi hw hq h
  obtain ⟨w,q,hw,hq,h⟩ := h
  refine ⟨q,hq,Same.symm (.step _ (shift hw).good ?_)⟩
  rw [adjoin,map_add,map_pow,extend_head,extend_up]
  simpa only [neg_sub] using (M (n+1) (e+1)).neg_mem h

theorem change_good (g : Vec n ≃ₗ[ℂ] Vec n) : Good (changeVars g) := by
  refine ⟨?_,.inr ⟨changeVars g.symm,change_inv g⟩⟩
  intro i
  rw [var,changeVars,aeval_X]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (mem j)

theorem evaluated {p q : Poly n} (g : Vec n ≃ₗ[ℂ] Vec n)
    (h : ∀ x, MvPolynomial.eval (g x) p = MvPolynomial.eval x q) :
    Same e p q := by
  have he : changeVars g p = q :=
    MvPolynomial.funext fun x ↦ (eval_change _ _ _).trans (h x)
  exact he ▸ Same.map p (change_good g)

def diag (w : Fin n → Bool) : Poly n := ∑ i, if w i then (var i)^2 else 0

theorem eval_diag (w : Fin n → Bool) (x : Vec n) :
    MvPolynomial.eval x (diag w) = OneOutput.form w x := by
  simp only [diag,map_sum,OneOutput.form,QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : w i <;> simp [var,pow_two]

theorem diag_mem (w : Fin n → Bool) : diag w ∈ M n 2 := by
  apply Ideal.sum_mem
  intro i _
  split
  · exact Ideal.pow_mem_pow (mem _) _
  exact Ideal.zero_mem _

theorem diag_swap (w : Fin n → Bool) (s : Equiv.Perm (Fin n)) (x : Vec n) :
    OneOutput.form w (LinearEquiv.funCongrLeft ℂ ℂ s.symm x) = OneOutput.form (w ∘ s) x := by
  simp only [OneOutput.form,QuadraticMap.weightedSumSquares_apply]
  rw [← Equiv.sum_comp s (fun i ↦ (if w i then (1:ℂ) else 0) •
    (LinearEquiv.funCongrLeft ℂ ℂ s.symm x i * LinearEquiv.funCongrLeft ℂ ℂ s.symm x i))]
  apply Finset.sum_congr rfl
  intro i _
  change (if w (s i) then (1:ℂ) else 0) • (x (s.symm (s i)) * x (s.symm (s i))) = _
  rw [s.symm_apply_apply]
  rfl

theorem split_diag {w : Fin (n+1) → Bool} (hw : w 0 = true) :
    diag w = adjoin (diag fun i : Fin n ↦ w i.succ) := by
  rw [diag,Fin.sum_univ_succ,if_pos hw,adjoin,diag,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [apply_ite (up n),up_var]

/-- A finite-jet version of splitting off one nonsingular direction.
All variables left over still carry a jet of order at least two. -/
theorem split_square {p : Poly (n+1)} (he : 2 ≤ e) (hp : p ∈ M (n+1) 2)
    (hn : p ∉ M (n+1) 3) : ∃ q ∈ M n 2, Same e p (adjoin q) := by
  let a := homogeneousComponent 2 p
  have h : p - a ∈ M (n+1) 3 := remainder_mem_variable_power hp
  obtain ⟨Q,hQ⟩ := quadratic (homogeneousComponent_mem 2 p)
  obtain ⟨w,G,hG⟩ := OneOutput.diagonalize Q
    (show finrank ℂ (Vec (n+1)) = n+1 by simp [Vec])
  have hpos : ∃ i, w i = true := by
    by_contra! hz
    have ha : a = 0 := by
      apply MvPolynomial.funext
      intro v
      obtain ⟨x,rfl⟩ := G.surjective v
      rw [hQ,hG,← eval_diag]
      simp [diag,hz]
    exact hn (by simpa [ha] using h)
  obtain ⟨i,hi⟩ := hpos
  let s := Equiv.swap (0 : Fin (n+1)) i
  let L := (LinearEquiv.funCongrLeft ℂ ℂ s.symm).trans G
  let r := diag (fun j : Fin n ↦ w (s j.succ))
  have hd : changeVars L a = adjoin r := by
    have hs : (w ∘ s) 0 = true := by simp [s,hi]
    apply MvPolynomial.funext
    intro x
    rw [eval_change,hQ,LinearEquiv.trans_apply,hG,diag_swap,← eval_diag,split_diag hs]
    rfl
  have ht : changeVars L p - adjoin r ∈ M (n+1) 3 := by
    rw [← hd,← map_sub]
    exact (change_good L).1.map h
  obtain ⟨q,hq,h'⟩ := complete he (diag_mem _) ht
  exact ⟨q,hq,(Same.map p (change_good L)).trans h'⟩
end HilbertModality.Hypersurface
