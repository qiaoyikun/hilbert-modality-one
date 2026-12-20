import HilbertModality.BinaryColumns

/-! Count standard monomials when each reduction decreases a natural measure. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {n e : ℕ} {u v : A.carrier}

variable {R : Type} [CommRing R] {X Y : R} {ψ : ℂ →+* R} {m : ℕ}

inductive Descending (ψ : ℂ →+* R) (X Y : R) (m n : ℕ) (e : ℕ) (C : ℕ → ℕ → ℕ) : R → Prop
| zero : Descending ψ X Y m n e C 0
| term (i j : ℕ) (h : ∀ r s : ℕ, r+m+(s+n) ≤ e →
    C (r+i) (s+j) < C (r+m) (s+n)) :
    Descending ψ X Y m n e C (X^i*Y^j)
| add {u v} : Descending ψ X Y m n e C u → Descending ψ X Y m n e C v →
    Descending ψ X Y m n e C (u+v)
| mul (a : ℂ) {u} : Descending ψ X Y m n e C u → Descending ψ X Y m n e C (ψ a*u)

def Stops (X Y : R) (e : ℕ) := ∀ i j : ℕ, e < i+j → X^i*Y^j = 0

def cardinal (e m n : ℕ) := (∑ i : Fin m, (e+1-i.val)) + ∑ j : Fin n, (e+1-m-j.val)

theorem bounded {C : ℕ → ℕ → ℕ} (he : Stops X Y e) (h : Descending ψ X Y m n e C (X^m*Y^n)) :
    BoundSize ψ {X,Y} (cardinal e m n) := by
  letI := ψ.toAlgebra
  let index := ((i : Fin m) × Fin (e+1-i.val)) ⊕ ((j : Fin n) × Fin (e+1-m-j.val))
  let f : index → R := Sum.elim (fun p ↦ X^p.1.val*Y^p.2.val)
    (fun p ↦ X^(m+p.2.val)*Y^p.1.val)
  let S := Submodule.span ℂ (Set.range f)
  have mem (l i j : ℕ) (hl : C i j < l) : X^i*Y^j ∈ S := by
    induction l generalizing i j with
    | zero => omega
    | succ l ih =>
      by_cases hz : e < i+j
      · rw [he _ _ hz]
        exact S.zero_mem
      by_cases hi : i < m
      · exact Submodule.subset_span ⟨.inl ⟨⟨i,hi⟩,⟨j,by simp;omega⟩⟩,rfl⟩
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
      by_cases hj : j < n
      · exact Submodule.subset_span ⟨.inr ⟨⟨j,hj⟩,⟨r,by simp;omega⟩⟩,rfl⟩
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
      rw [add_comm m,add_comm n] at hl ⊢
      rw [pow_add,pow_add,mul_mul_mul_comm]
      suffices hh : ∀ u, Descending ψ X Y m n e C u → X^r*Y^s*u ∈ S from hh _ h
      intro u hu
      induction hu with
      | zero => rw [mul_zero];exact S.zero_mem
      | term i j hi =>
        rw [mul_mul_mul_comm,← pow_add,← pow_add]
        exact ih _ _ (lt_of_lt_of_le (hi r s (by omega)) (Nat.le_of_lt_succ hl))
      | add _ _ hu hv => rw [mul_add];exact S.add_mem hu hv
      | mul a _ hu => rw [mul_left_comm];exact S.smul_mem a hu
  have every (i j : ℕ) := mem (C i j+1) i j (by omega)
  apply Infinitesimal.size f (by simp [index,cardinal]) (by simpa using every 0 0)
  rintro u (hu|hu) (p|p) <;> subst u <;> simp only [f,Sum.elim_inl,Sum.elim_inr]
  · rw [← mul_assoc,← pow_succ'];exact every _ _
  · rw [← mul_assoc,← pow_succ'];exact every _ _
  · rw [mul_left_comm,← pow_succ'];exact every _ _
  rw [mul_left_comm,← pow_succ'];exact every _ _

end HilbertModality.Binary.Four
