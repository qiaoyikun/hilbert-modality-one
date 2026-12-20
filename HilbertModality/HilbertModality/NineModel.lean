import HilbertModality.CommonWords
import HilbertModality.TwoWeights

/-! One scalar chain and three extra words, including the auxiliary quadratic w. -/
noncomputable section
namespace HilbertModality.Ternary.Nine
open Module Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier
def Table (e : ℕ) (a b c d l f g j u r p : ℂ) (A : LocalModel) (v : Fin 4 → A.carrier) : Prop :=
  (v 0)^(e+1) = 0 ∧
  (v 3)^2 = 0 ∧
  (v 0)*(v 3) = algebraMap ℂ A.carrier r*(v 0)^e ∧
  (v 1)*(v 3) = algebraMap ℂ A.carrier p*(v 0)^e ∧
  (v 2)*(v 3) = 0 ∧
  (v 0)*(v 1) = algebraMap ℂ A.carrier a*(v 3) ∧
  (v 0)*(v 2) = algebraMap ℂ A.carrier b*(v 3) ∧
  (v 1)^2 = algebraMap ℂ A.carrier c*(v 3) +
      algebraMap ℂ A.carrier f*(v 0)^e +
      algebraMap ℂ A.carrier u*(v 0)^(e-1) ∧
  (v 1)*(v 2) = algebraMap ℂ A.carrier d*(v 3)+algebraMap ℂ A.carrier g*(v 0)^e ∧
  (v 2)^2 = algebraMap ℂ A.carrier l*(v 3)+algebraMap ℂ A.carrier j*(v 0)^e

set_option maxHeartbeats 1000000 in
theorem dimension (e : ℕ) (a b c d l f g j u r p : ℂ) :
    FiniteDimensional ℂ (Middle.Model (Table e a b c d l f g j u r p)) ∧
    finrank ℂ (Middle.Model (Table e a b c d l f g j u r p)) ≤ e+1+3 := by
  let P := Table e a b c d l f g j u r p
  let x := coord P 0
  let y := coord P 1
  let z := coord P 2
  let w := coord P 3
  obtain ⟨hx, hw, hxw, hyw, hzw, hxy, hxz, hy2, hyz, hz2⟩ :
      x^(e+1) = 0 ∧
      w^2 = 0 ∧
      x*w = algebraMap ℂ _ r*x^e ∧
      y*w = algebraMap ℂ _ p*x^e ∧
      z*w = 0 ∧
      x*y = algebraMap ℂ _ a*w ∧
      x*z = algebraMap ℂ _ b*w ∧
      y^2 = algebraMap ℂ _ c*w +
          algebraMap ℂ _ f*x^e +
          algebraMap ℂ _ u*x^(e-1) ∧
      y*z = algebraMap ℂ _ d*w+algebraMap ℂ _ g*x^e ∧
      z^2 = algebraMap ℂ _ l*w+algebraMap ℂ _ j*x^e := by
    simp only [x, y, z, w, eq_iff_evaluate, map_mul, map_add, map_pow, map_zero,
      AlgHom.commutes, evaluate_coord, ← forall_and]
    exact fun _ _ hv ↦ hv
  let V : Fin (e+1) ⊕ Fin 3 → Middle.Model P :=
    Sum.elim (fun i ↦ x^i.val) ![y,z,w]
  let S := Submodule.span ℂ (Set.range V)
  have pp (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hx]
    exact S.zero_mem
  have my : y ∈ S := Submodule.subset_span ⟨.inr 0,rfl⟩
  have mz : z ∈ S := Submodule.subset_span ⟨.inr 1,rfl⟩
  have mw : w ∈ S := Submodule.subset_span ⟨.inr 2,rfl⟩
  have sc (t : ℂ) {q} (hq : q ∈ S) : algebraMap ℂ (Middle.Model P) t*q ∈ S := by
    rw [← Algebra.smul_def]
    exact S.smul_mem _ hq
  have pw (i : ℕ) : x^i*w ∈ S := by
    cases i with
    | zero => simpa using mw
    | succ i =>
      rw [pow_succ,mul_assoc,hxw,mul_left_comm,← pow_add]
      exact sc _ (pp _)
  have mix {q} {t : ℂ} (hq : q ∈ S) (ht : x*q = algebraMap ℂ (Middle.Model P) t*w)
      (i : ℕ) : x^i*q ∈ S := by
    cases i with
    | zero => simpa using hq
    | succ i =>
      rw [pow_succ,mul_assoc,ht,mul_left_comm]
      exact sc _ (pw _)
  have yz : y*z ∈ S := by rw [hyz];exact S.add_mem (sc _ mw) (sc _ (pp _))
  have yw : y*w ∈ S := by rw [hyw];exact sc _ (pp _)
  apply word_bound V (by simpa using pp 0)
  intro k i
  rcases k with k|k
  · fin_cases i
    · change x^k.val*x ∈ S
      rw [← pow_succ];exact pp _
    · exact mix my hxy _
    · exact mix mz hxz _
    · exact pw _
  fin_cases k <;> fin_cases i
  · change y*x ∈ S
    rw [mul_comm,hxy];exact sc _ mw
  · change y*y ∈ S
    rw [← pow_two,hy2];exact S.add_mem (S.add_mem (sc _ mw) (sc _ (pp _))) (sc _ (pp _))
  · exact yz
  · exact yw
  · change z*x ∈ S
    rw [mul_comm,hxz];exact sc _ mw
  · change z*y ∈ S
    rwa [mul_comm]
  · change z*z ∈ S
    rw [← pow_two,hz2];exact S.add_mem (sc _ mw) (sc _ (pp _))
  · change z*w ∈ S
    rw [hzw];exact S.zero_mem
  · change w*x ∈ S
    rw [mul_comm,hxw];exact sc _ (pp _)
  · change w*y ∈ S
    rwa [mul_comm]
  · change w*z ∈ S
    rw [mul_comm,hzw];exact S.zero_mem
  · change w*w ∈ S
    rw [← pow_two,hw];exact S.zero_mem

end HilbertModality.Ternary.Nine
