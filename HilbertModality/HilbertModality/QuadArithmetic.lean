import HilbertModality.Conclusions
import Mathlib.Tactic.Linarith

/-! Numerical consequences of the quadratic orbit dimension bound. -/
namespace HilbertModality.Quad

theorem degreeTwo {H : HF} (ha : Admissible H) (he : lastDegree H = 2) :
    ∃ n q : ℕ, H = [1,n,q] := by
  have hw := ha.wellFormed
  match H with
  | [] | [_] | [_,_] => simp [lastDegree] at he
  | [a,n,m] =>
    have h : a = 1 := by simpa using (Bool.and_eq_true_iff.mp hw).1
    exact ⟨n, m, by rw [h]⟩
  | _ :: _ :: _ :: _ :: _ =>
    simp only [lastDegree, List.length_cons] at he
    omega

theorem dimension_ineq {n q : ℕ} (hn : 5 ≤ n) (hl : 2 ≤ q)
    (hu : q + 2 ≤ monomialCount n 2) :
    2 + (n*n + q*q - 1) ≤ monomialCount n 2 * q := by
  have hm : (n+1)*n = monomialCount n 2 * 2 := by
    simpa [monomialCount] using Nat.succ_mul_choose_eq n 1
  have hb : 1 + n*n + q*q ≤ monomialCount n 2 * q := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hu
    rw [ha] at hb ⊢
    rw [hb] at hm ⊢
    linarith only [hm,hn,Nat.zero_le (a*b)]
  have hp := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n)
  omega

set_option maxHeartbeats 800000 in
theorem off_lists_ineq {n q : ℕ} (hn : 3 ≤ n) (hl : 2 ≤ q)
    (hu : q + 2 ≤ monomialCount n 2) (hf : ¬ FiniteTemplate [1,n,q])
    (ho : ¬ OneTemplate [1,n,q]) :
    2 + (n*n + q*q - 1) ≤ monomialCount n 2 * q := by
  rcases show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl | rfl | h
  · change q + 2 ≤ 6 at hu
    rcases show q = 2 ∨ q = 3 ∨ q = 4 by omega with rfl | rfl | rfl
    · exact (hf (by unfold FiniteTemplate; decide)).elim
    · exact (ho (by unfold OneTemplate; decide)).elim
    · exact (hf (by unfold FiniteTemplate; decide)).elim
  · change q + 2 ≤ 10 at hu
    rcases show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ho (by unfold OneTemplate; decide)).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact (ho (by unfold OneTemplate; decide)).elim
  · exact dimension_ineq h hl hu

set_option maxHeartbeats 600000 in
theorem finite_quadratic_sufficient {H : HF} (ha : Admissible H)
    (he : lastDegree H = 2) (hf : FiniteTemplate H)
    (h32 : H ≠ [1,3,2]) (h34 : H ≠ [1,3,4]) : FinitelyManyClasses H := by
  by_cases hb : FirstFiniteRows H
  · exact hb.finite
  simp only [FirstFiniteRows,not_or,Bool.not_eq_true] at hb
  obtain ⟨h0,h1,h2,h3⟩ := hb
  obtain ⟨hn,_,hq⟩ := ha.boundary h0 h1 h2
  obtain ⟨n,q,rfl⟩ := degreeTwo ha he
  change 2 ≤ n at hn
  change 2 ≤ q at hq
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl | rfl | hn'
  · have hu : q ≤ 3 := ha.growth 0
    rcases show q = 2 ∨ q = 3 by omega with rfl | rfl
    · exact oneRelation_finite 2 (by decide)
    · exact (Bool.eq_false_iff.mp h1 (by decide)).elim
  · have hu : q + 2 ≤ 6 := ha.quadratic_boundary h1 h3 he (show 3 ≤ 3 by decide)
    rcases show q = 2 ∨ q = 3 ∨ q = 4 by omega with rfl | rfl | rfl
    · exact (h32 rfl).elim
    · exact (finite_one_disjoint _ ⟨hf,by unfold OneTemplate; decide⟩).elim
    · exact (h34 rfl).elim
  · have hne : n ≠ 2 := by omega
    have hne' : n ≠ 3 := by omega
    simp [FiniteTemplate,finiteTests,h1,h2,h3,f4,f5,f6,f7,f8,f9,f10,f11,f12,hne,hne'] at hf

theorem pencil_ineq {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ monomialCount n 2 ∧
    n - 3 + (n*n + 2*2 - 1) ≤ monomialCount n 2 * 2 := by
  have hm : (n+1)*n = monomialCount n 2 * 2 := by
    simpa [monomialCount] using Nat.succ_mul_choose_eq n 1
  rw [add_mul,one_mul] at hm
  have hp := Nat.mul_le_mul hn hn
  omega

end HilbertModality.Quad
