import HilbertModality.TenWords
import HilbertModality.TenSplit

/-! Quotients for the two leading types. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier

def Table (e k : ℕ) (c d l m : ℂ) (A : LocalModel) (v : Fin 3 → A.carrier) : Prop :=
  (v 0)^(e+4) = 0 ∧
  (v 0)^(e+3)*(v 1) = 0 ∧
  (v 0)*(v 2) = 0 ∧
  (v 1)^2 = (v 0)^k ∧
  (v 1)*(v 2) = algebraMap ℂ A.carrier d*(v 0)^(e+3)+algebraMap ℂ A.carrier c*(v 0)^(e+2)*(v 1) ∧
  (v 2)^2 = algebraMap ℂ A.carrier m*(v 0)^(e+3)+algebraMap ℂ A.carrier l*(v 0)^(e+2)*(v 1)

theorem sq_bound (e k : ℕ) (c d l m : ℂ) :
    FiniteDimensional ℂ (Middle.Model (Table e k c d l m)) ∧
      finrank ℂ (Middle.Model (Table e k c d l m)) ≤ e+4+(e+4) := by
  let P := Table e k c d l m
  let x := coord P 0
  let y := coord P 1
  let z := coord P 2
  obtain ⟨hx, hr, h1, h2, h3, h4⟩ :
      x^(e+4) = 0 ∧
      x^(e+3)*y = 0 ∧
      x*z = 0 ∧
      y^2 = x^k ∧
      y*z = algebraMap ℂ _ d*x^(e+3) +
          algebraMap ℂ _ c*x^(e+2)*y ∧
      z^2 = algebraMap ℂ _ m*x^(e+3) +
          algebraMap ℂ _ l*x^(e+2)*y := by
    simp only [x, y, z, eq_iff_evaluate, map_mul, map_add, map_pow, map_zero,
      AlgHom.commutes, evaluate_coord, ← forall_and]
    exact fun _ _ hv ↦ hv
  apply bound (e := e+3) (fun i ↦ x^i*y) hx
  · intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add,mul_assoc,hr,mul_zero]
  intro S pp qq hz
  have sc (t : ℂ) {p} (hp : p ∈ S) : algebraMap ℂ (Middle.Model P) t*p ∈ S := by
    rw [← Algebra.smul_def]
    exact S.smul_mem _ hp
  have hyz : y*z ∈ S := by
    rw [h3,mul_assoc _ (x^(e+2))]
    exact S.add_mem (sc _ (pp _)) (sc _ (qq _))
  refine ⟨qq,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · simpa using hz
    change x^(i+1)*z ∈ S
    rw [pow_succ,mul_assoc,h1,mul_zero];exact S.zero_mem
  · intro i
    change x^i*y*x ∈ S
    rw [mul_right_comm,← pow_succ];exact qq _
  · intro i
    change x^i*y*y ∈ S
    rw [mul_assoc,← pow_two,h2,← pow_add];exact pp _
  · rintro (_|i)
    · simpa using hyz
    change x^(i+1)*y*z ∈ S
    rw [mul_right_comm,pow_succ,mul_assoc _ x z,h1,mul_zero,zero_mul];exact S.zero_mem
  · change z*x ∈ S
    rw [mul_comm,h1];exact S.zero_mem
  · change z*y ∈ S
    rwa [mul_comm]
  · change z*z ∈ S
    rw [← pow_two,h4,mul_assoc _ (x^(e+2))]
    exact S.add_mem (sc _ (pp _)) (sc _ (qq _))

def Fork (e : ℕ) (b c l m : ℂ) (A : LocalModel) (v : Fin 3 → A.carrier) : Prop :=
  (v 0)^(e+4) = 0 ∧
  (v 1)^(e+4) = 0 ∧
  (v 0)*(v 1) = 0 ∧
  (v 0)*(v 2) = algebraMap ℂ A.carrier b*(v 1)^(e+3) ∧
  (v 1)*(v 2) = algebraMap ℂ A.carrier c*(v 0)^(e+3) ∧
  (v 2)^2 = algebraMap ℂ A.carrier m*(v 0)^(e+3)+algebraMap ℂ A.carrier l*(v 1)^(e+3)

theorem fork_bound (e : ℕ) (b c l m : ℂ) :
    FiniteDimensional ℂ (Middle.Model (Fork e b c l m)) ∧
      finrank ℂ (Middle.Model (Fork e b c l m)) ≤ e+4+(e+4) := by
  let P := Fork e b c l m
  let x := coord P 0
  let y := coord P 1
  let z := coord P 2
  obtain ⟨hx, hr, h1, h2, h3, h4⟩ :
      x^(e+4) = 0 ∧
      y^(e+4) = 0 ∧
      x*y = 0 ∧
      x*z = algebraMap ℂ _ b*y^(e+3) ∧
      y*z = algebraMap ℂ _ c*x^(e+3) ∧
      z^2 = algebraMap ℂ _ m*x^(e+3) +
          algebraMap ℂ _ l*y^(e+3) := by
    simp only [x, y, z, eq_iff_evaluate, map_mul, map_add, map_pow, map_zero,
      AlgHom.commutes, evaluate_coord, ← forall_and]
    exact fun _ _ hv ↦ hv
  apply bound (e := e+3) (fun i ↦ y^(i+1)) hx
  · intro i hi
    exact pow_eq_zero_of_le (by omega : e+4 ≤ i+1) hr
  intro S pp qq hz
  have sc (t : ℂ) {p} (hp : p ∈ S) : algebraMap ℂ (Middle.Model P) t*p ∈ S := by
    rw [← Algebra.smul_def]
    exact S.smul_mem _ hp
  have cross {u v : Middle.Model P} (h : u*v = 0) (i : ℕ) : u^(i+1)*v = 0 := by
    rw [pow_succ,mul_assoc,h,mul_zero]
  have h0 : y*x = 0 := by rw [mul_comm,h1]
  have hxz : x*z ∈ S := by rw [h2];exact sc _ (qq (e+2))
  have hyz : y*z ∈ S := by rw [h3];exact sc _ (pp _)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · simpa using qq 0
    change x^(i+1)*y ∈ S
    rw [cross h1];exact S.zero_mem
  · rintro (_|(_|i))
    · simpa using hz
    · simpa using hxz
    change x^(i+2)*z ∈ S
    have hh : x*y^(e+3) = 0 := by rw [mul_comm,cross h0]
    rw [pow_succ,mul_assoc,h2,mul_left_comm,cross hh,mul_zero];exact S.zero_mem
  · intro i
    change y^(i+1)*x ∈ S
    rw [cross h0];exact S.zero_mem
  · intro i
    change y^(i+1)*y ∈ S
    rw [← pow_succ];exact qq (i+1)
  · rintro (_|i)
    · simpa using hyz
    change y^(i+2)*z ∈ S
    have hh : y*x^(e+3) = 0 := by rw [mul_comm,cross h1]
    rw [pow_succ,mul_assoc,h3,mul_left_comm,cross hh,mul_zero];exact S.zero_mem
  · change z*x ∈ S
    rwa [mul_comm]
  · change z*y ∈ S
    rwa [mul_comm]
  · change z*z ∈ S
    rw [← pow_two,h4]
    exact S.add_mem (sc _ (pp _)) (sc _ (qq (e+2)))

end HilbertModality.Ternary.Ten
