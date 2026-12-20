import HilbertModality.TernaryUpper

/-! Column length bounds, binary lifts and a linear constraint for four coefficients. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUDChain) "φ" => algebraMap ℂ A.carrier

section
variable {R ι : Type} [CommRing R] {X Y : R} {ψ : ℂ →+* R} {len : ι → ℕ} {col : ι → R}

inductive Known (ψ : ℂ →+* R) (X : R) (len : ι → ℕ) (col : ι → R) : R → Prop
| zero : Known ψ X len col 0
| word (j : ι) (i : ℕ) (h : i < len j) : Known ψ X len col (X^i*col j)
| add {u v} : Known ψ X len col u → Known ψ X len col v → Known ψ X len col (u+v)
| mul (a : ℂ) {u} : Known ψ X len col u → Known ψ X len col (ψ a*u)

theorem Known.start (j : ι) (h : 0 < len j) : Known ψ X len col (col j) := by
  simpa only [pow_zero,one_mul] using Known.word (ψ := ψ) (X := X) (col := col) j 0 h

theorem Known.pure (j : ι) (hj : col j = 1) (h : n < len j) : Known ψ X len col (X^n) := by
  simpa only [hj,mul_one] using Known.word (ψ := ψ) (X := X) (col := col) j n h

theorem Known.inc (h : ∀ j, Known ψ X len col (X^(len j)*col j)) {u : R}
    (hu : Known ψ X len col u) : Known ψ X len col (X*u) := by
  induction hu with
  | zero => rw [mul_zero];exact .zero
  | word j i hi =>
    rw [← mul_assoc,← pow_succ']
    rcases eq_or_lt_of_le (show i+1 ≤ len j from hi) with he|hl
    · rw [he];exact h j
    exact .word _ _ hl
  | add _ _ hu hv => rw [mul_add];exact .add hu hv
  | mul a _ hv => rw [mul_left_comm];exact .mul _ hv

theorem columns [Fintype ι] (ψ : ℂ →+* R) (X Y : R) (len : ι → ℕ) (col : ι → R)
    (hs : ∑ j, len j ≤ n) (h₀ : Known ψ X len col 1)
    (hx : ∀ j, Known ψ X len col (X^(len j)*col j))
    (hy : ∀ j, Known ψ X len col (Y*col j)) : BoundSize ψ {X,Y} n := by
  letI := ψ.toAlgebra
  let f : (Σ j, Fin (len j)) → R := fun p ↦ X^p.2.val*col p.1
  let S := Submodule.span ℂ (Set.range f)
  have mem {u} (h : Known ψ X len col u) : u ∈ S := by
    induction h with
    | zero => exact S.zero_mem
    | word j i hi => exact Submodule.subset_span ⟨⟨j,i,hi⟩,rfl⟩
    | add _ _ hu hv => exact S.add_mem hu hv
    | mul a _ h => exact S.smul_mem a h
  apply Infinitesimal.size f (by simpa using hs) (mem h₀)
  rintro u (hu|hu) ⟨j,i,hi⟩ <;> subst u
  · exact mem (Known.inc hx (.word j i hi))
  change Y*(X^i*col j) ∈ S
  rw [mul_left_comm]
  apply mem
  induction i with
  | zero => rw [pow_zero,one_mul];exact hy _
  | succ i ih => rw [pow_succ',mul_assoc];exact Known.inc hx (ih (by omega))

end

theorem four_rates (a b c d : ℂ) (hh : c = 0 ∨ d = 0)
    (f : ∀ (D : ℂ →+ ℂ), Leibniz D → ∀ p q : ℂ,
      D a = p*a → D b = (p+q)*b → D c = (p+2*q)*c → D d = (p+3*q)*d →
        Lifts A D) : OneDirection A := by
  let Q := rate b-rate a
  let F := if d = 0 then rate a+(2:ℂ) • Q-rate c else rate a+(3:ℂ) • Q-rate d
  apply equation F
  intro D hD h
  refine f D hD (rate a D) (Q D) (recover D a).symm ?_ ?_ ?_
  · rw [show rate a D + Q D = rate b D by simp [Q],recover]
  · rcases hh with hc | hd
    · simp [hc]
    rw [show rate a D + 2*Q D = rate c D from sub_eq_zero.mp (by
      simpa only [F,if_pos hd,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul] using h),recover]
  by_cases hd : d = 0
  · simp [hd]
  rw [show rate a D + 3*Q D = rate d D from sub_eq_zero.mp (by
    simpa only [F,if_neg hd,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul] using h),recover]

theorem binary (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    (hd : finrank ℂ A.carrier = n) (hD : Leibniz D) (u v : A.carrier)
    (hb : BoundSize (twisted A hD) {tau A x u,tau A y v} n) : Lifts A D := by
  refine lifts hD hd (gen_two h hn) ?_ hb
  rintro t (ht|ht)
  · exact ⟨tau A x u,by simp,ht.symm⟩
  exact ⟨tau A y v,by simp,ht.symm⟩

theorem rad (x : A.carrier) (a : ℂ) (i : ℕ) :
    (tau A x (φ a*x))^i = tau A (x^i) (φ (i*a)*x^i) := by
  induction i with
  | zero => apply TrivSqZeroExt.ext <;> simp
  | succ i ih =>
    rw [pow_succ,ih,Quartet.Tail.tau_mul,pow_succ]
    congr 1
    simp only [map_mul,map_add,Nat.cast_succ,map_one]
    ring

theorem product (x y : A.carrier) (a b : ℂ) (i j : ℕ) :
    (tau A x (φ a*x))^i*(tau A y (φ b*y))^j =
      tau A (x^i*y^j) (φ (i*a+j*b)*(x^i*y^j)) := by
  rw [rad,rad,Quartet.Tail.tau_mul]
  congr 1
  rw [map_add]
  ring
end HilbertModality.Binary.Lifting
