import HilbertModality.CommonWords
import HilbertModality.TwoWeights

/-! A single spanning list covers all four types. The extra variable w
denotes the surviving transverse cubic. -/
noncomputable section
namespace HilbertModality.Binary.Seven
open Module Ternary Middle
variable {A : LocalModel}
local notation "φ" => algebraMap ℂ A.carrier

def Table (e : ℕ) (a b c d f g j k l : ℂ) (A : LocalModel) (v : Fin 3 → A.carrier) : Prop :=
  (v 0)^(e+1) = 0 ∧
  (v 0)^3*(v 1) = 0 ∧
  (v 0)^2*(v 1) = algebraMap ℂ A.carrier a*(v 2) ∧
  (v 0)*(v 1)^2 = algebraMap ℂ A.carrier b*(v 2) +
      algebraMap ℂ A.carrier c*(v 0)^(e-1) +
      algebraMap ℂ A.carrier d*(v 0)^e ∧
  (v 1)^3 = algebraMap ℂ A.carrier f*(v 2) +
      algebraMap ℂ A.carrier g*(v 0)^(e-1) +
      algebraMap ℂ A.carrier j*(v 0)^e ∧
  (v 2)*(v 0) = algebraMap ℂ A.carrier k*(v 0)^e ∧
  (v 2)*(v 1) = algebraMap ℂ A.carrier l*(v 0)^e ∧
  (v 2)^2 = 0

set_option maxHeartbeats 900000 in
theorem dimension (e : ℕ) (a b c d f g j k l : ℂ) (he : 5 ≤ e) :
    FiniteDimensional ℂ (Middle.Model (Table e a b c d f g j k l)) ∧
    finrank ℂ (Middle.Model (Table e a b c d f g j k l)) ≤ e+1+4 := by
  let P := Table e a b c d f g j k l
  let x := coord P 0
  let y := coord P 1
  let w := coord P 2
  obtain ⟨hz, hm, h1, h2, h3, h4, h5, h6⟩ :
      x^(e+1) = 0 ∧
      x^3*y = 0 ∧
      x^2*y = algebraMap ℂ _ a*w ∧
      x*y^2 = algebraMap ℂ _ b*w +
          algebraMap ℂ _ c*x^(e-1) +
          algebraMap ℂ _ d*x^e ∧
      y^3 = algebraMap ℂ _ f*w +
          algebraMap ℂ _ g*x^(e-1) +
          algebraMap ℂ _ j*x^e ∧
      w*x = algebraMap ℂ _ k*x^e ∧
      w*y = algebraMap ℂ _ l*x^e ∧
      w^2 = 0 := by
    simp only [x, y, w, eq_iff_evaluate, map_mul, map_add, map_pow, map_zero,
      AlgHom.commutes, evaluate_coord, ← forall_and]
    exact fun _ _ hv ↦ hv
  let v : Fin (e+1) ⊕ Fin 4 → Middle.Model P :=
    Sum.elim (fun i ↦ x^i.val) ![y,x*y,y^2,w]
  let S := Submodule.span ℂ (Set.range v)
  have pp (i : ℕ) : x^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (le_of_not_gt hi) hz]
    exact S.zero_mem
  have hy : y ∈ S := Submodule.subset_span ⟨.inr 0,rfl⟩
  have hxy : x*y ∈ S := Submodule.subset_span ⟨.inr 1,rfl⟩
  have hyy : y^2 ∈ S := Submodule.subset_span ⟨.inr 2,rfl⟩
  have hw : w ∈ S := Submodule.subset_span ⟨.inr 3,rfl⟩
  have sc (t : ℂ) {p} (hp : p ∈ S) : algebraMap ℂ (Middle.Model P) t*p ∈ S := by
    rw [← Algebra.smul_def]
    exact S.smul_mem _ hp
  have ha : x^2*y ∈ S := by rw [h1];exact sc _ hw
  have hb : x*y^2 ∈ S := by
    rw [h2];exact S.add_mem (S.add_mem (sc _ hw) (sc _ (pp _))) (sc _ (pp _))
  have hc : y^3 ∈ S := by
    rw [h3];exact S.add_mem (S.add_mem (sc _ hw) (sc _ (pp _))) (sc _ (pp _))
  have hd : w*x ∈ S := by rw [h4];exact sc _ (pp _)
  have hf : w*y ∈ S := by rw [h5];exact sc _ (pp _)
  have hxyw : x^e*y = 0 := by
    rw [← Nat.sub_add_cancel (by omega : 3 ≤ e),pow_add,mul_assoc,hm,mul_zero]
  apply word_bound v (by simpa using pp 0)
  intro r i
  rcases r with r|r
  · fin_cases i
    · change x^r.val*x ∈ S
      rw [← pow_succ];exact pp _
    · change x^r.val*y ∈ S
      rcases r.val with _|(_|(_|n))
      · simpa using hy
      · simpa using hxy
      · exact ha
      · rw [pow_add x n 3,mul_assoc,hm,mul_zero];exact S.zero_mem
    · change x^r.val*w ∈ S
      rcases r.val with _|n
      · simpa using hw
      rw [pow_succ,mul_assoc,mul_comm x w,h4,mul_left_comm,← pow_add]
      exact sc _ (pp _)
  fin_cases r <;> fin_cases i
  · change y*x ∈ S
    rwa [mul_comm]
  · change y*y ∈ S
    rwa [← pow_two]
  · change y*w ∈ S
    rwa [mul_comm]
  · change x*y*x ∈ S
    rw [mul_right_comm,← pow_two];exact ha
  · change x*y*y ∈ S
    rw [mul_assoc,← pow_two];exact hb
  · change x*y*w ∈ S
    rw [mul_right_comm,mul_comm x w,h4,mul_assoc,hxyw,mul_zero];exact S.zero_mem
  · change y^2*x ∈ S
    rw [mul_comm];exact hb
  · change y^2*y ∈ S
    rw [← pow_succ];exact hc
  · change y^2*w ∈ S
    rw [mul_comm,pow_two,← mul_assoc,h5,mul_assoc,hxyw,mul_zero];exact S.zero_mem
  · exact hd
  · exact hf
  · change w*w ∈ S
    rw [← pow_two,h6];exact S.zero_mem

end HilbertModality.Binary.Seven
