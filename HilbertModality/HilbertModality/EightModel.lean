import HilbertModality.EightWords

/-! Two choices for the third list of spanning words. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier

def Table (e : ℕ) (a b c d : ℂ) (A : LocalModel) (v : Fin 2 → A.carrier) : Prop :=
  (v 0)^(e+1) = 0 ∧
  (v 0)^e*(v 1) = 0 ∧
  (v 0)^(e-1)*(v 1)^2 = 0 ∧
  (v 1)^3 = algebraMap ℂ A.carrier a*(v 0)^3*(v 1) +
      algebraMap ℂ A.carrier b*(v 0)^4 +
      algebraMap ℂ A.carrier c*(v 0)^4*(v 1) +
      algebraMap ℂ A.carrier d*(v 0)^5

theorem triple_bound (e : ℕ) (a b c d : ℂ) :
    FiniteDimensional ℂ (Middle.Model (Table e a b c d)) ∧
      finrank ℂ (Middle.Model (Table e a b c d)) ≤ e+1+(e+(e-1)) := by
  let P := Table e a b c d
  let x := coord P 0
  let y := coord P 1
  obtain ⟨hx, hy, hz, hs⟩ :
      x^(e+1) = 0 ∧
      x^e*y = 0 ∧
      x^(e-1)*y^2 = 0 ∧
      y^3 = algebraMap ℂ _ a*x^3*y +
          algebraMap ℂ _ b*x^4 +
          algebraMap ℂ _ c*x^4*y +
          algebraMap ℂ _ d*x^5 := by
    simp only [x, y, eq_iff_evaluate, map_mul, map_add, map_pow, map_zero,
      AlgHom.commutes, evaluate_coord, ← forall_and]
    exact fun _ _ hv ↦ hv
  apply bound (fun i ↦ x^i*y^2) hx hy
  · intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add,mul_assoc,hz,mul_zero]
  intro S h1 h2 h3
  refine ⟨h3,fun i ↦ ?_,fun i ↦ ?_⟩
  · change x^i*y^2*x ∈ S
    rw [mul_right_comm,← pow_succ];exact h3 _
  change x^i*y^2*y ∈ S
  rw [mul_assoc,← pow_succ,hs]
  have sc (t : ℂ) {p} (hp : p ∈ S) : algebraMap ℂ (Middle.Model P) t*p ∈ S := by
    rw [← Algebra.smul_def]
    exact S.smul_mem _ hp
  convert S.add_mem (S.add_mem (S.add_mem (sc a (h2 (i+3))) (sc b (h1 (i+4))))
    (sc c (h2 (i+4)))) (sc d (h1 (i+5))) using 1
  unfold x y
  simp only [pow_add]
  ring

def Simple (e k : ℕ) (A : LocalModel) (v : Fin 2 → A.carrier) : Prop :=
  (v 0)^(e+1) = 0 ∧
  (v 0)^e*(v 1) = 0 ∧
  (v 1)^(e+1) = 0 ∧
  (v 0)*(v 1)^2 = (v 0)^(k+1)

theorem simple_bound (e k : ℕ) :
    FiniteDimensional ℂ (Middle.Model (Simple e k)) ∧
      finrank ℂ (Middle.Model (Simple e k)) ≤ e+1+(e+(e-1)) := by
  let P := Simple e k
  let x := coord P 0
  let y := coord P 1
  obtain ⟨hx, hy, hz, hs⟩ :
      x^(e+1) = 0 ∧
      x^e*y = 0 ∧
      y^(e+1) = 0 ∧
      x*y^2 = x^(k+1) := by
    simp only [x, y, eq_iff_evaluate, map_mul, map_add, map_pow, map_zero,
      AlgHom.commutes, evaluate_coord, ← forall_and]
    exact fun _ _ hv ↦ hv
  apply bound (fun i ↦ y^(i+2)) hx hy
  · intro i hi
    exact pow_eq_zero_of_le (by omega : e+1 ≤ i+2) hz
  intro S h1 h2 h3
  have mixed (j i : ℕ) : x^(i+1)*y^j ∈ S := by
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      rcases j with _|(_|j)
      · simpa only [pow_zero,mul_one] using h1 (i+1)
      · simpa only [zero_add,pow_one] using h2 (i+1)
      rw [pow_succ x i,pow_add y j 2,mul_assoc,mul_left_comm x,hs,mul_left_comm _ (y^j),
        ← pow_add,← add_assoc,mul_comm]
      exact ih j (by omega) (i+k)
  refine ⟨?_,?_,?_⟩
  · rintro (_|i)
    · simpa using h3 0
    exact mixed _ _
  · intro i
    change y^(i+2)*x ∈ S
    rw [mul_comm]
    simpa using mixed (i+2) 0
  · intro i
    change y^(i+2)*y ∈ S
    rw [← pow_succ]
    exact h3 (i+1)

end HilbertModality.Binary.Eight
