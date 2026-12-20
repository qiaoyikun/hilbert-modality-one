import HilbertModality.TripleReduce
import HilbertModality.QuarticSocle

/-! Two independent diagonal characters and coordinates on a two-dimensional layer. -/
noncomputable section
namespace HilbertModality.Middle
open Module Ternary

theorem one_weight (a : ℂ) {i j : ℕ} (h : i ≠ j) :
    ∃ t u : ℂ, t ≠ 0 ∧ Bit u ∧ t^i*a = t^j*u := by
  rcases lt_or_gt_of_ne h with h|h
  · by_cases ha : a = 0
    · exact ⟨1,0,one_ne_zero,.inl rfl,by simp [ha]⟩
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < j-i)
    refine ⟨t,1,fun hz ↦ ha (ht.symm.trans (by rw [hz,zero_pow (by omega : j-i ≠ 0)])),
      .inr rfl,?_⟩
    rw [← ht,← pow_add,Nat.add_sub_of_le h.le,mul_one]
  obtain ⟨t,ht,hu⟩ := scale_bit a (by omega : 0 < i-j)
  refine ⟨t,_,ht,hu,?_⟩
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]

theorem weights (a b : ℂ) {i j k l : ℕ} (h : i*l ≠ j*k) :
    ∃ s t u v : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ Bit u ∧ Bit v ∧
      t^i*a = s^j*u ∧ t^k*b = s^l*v := by
  obtain ⟨r,u,hr,hu,h1⟩ := one_weight a h
  obtain ⟨q,v,hq,hv,h2⟩ := one_weight b (show k*j ≠ l*i by simpa [mul_comm] using h.symm)
  refine ⟨r^k*q^i,r^l*q^j,u,v,mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hq),
    mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hq),hu,hv,?_,?_⟩
  · rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm l i,
      mul_comm k j,mul_comm j i,mul_right_comm,h1,mul_right_comm]
  · rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm l k,
      mul_comm j k,mul_comm i l,mul_assoc,h2,mul_assoc]

variable {A : LocalModel} {x y z : A.carrier} {d : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

theorem plane (hr : layerRank A d = 2) (hx : x ∈ maximal A^d)
    (hy : y ∈ maximal A^d) (hn : x ∉ maximal A^(d+1))
    (hi : ∀ a : ℂ, y - φ a*x ∉ maximal A^(d+1)) (hz : z ∈ maximal A^d) :
    ∃ a b : ℂ, z - (φ a*y + φ b*x) ∈ maximal A^(d+1) := by
  let U := powerSpace A d
  let K := (powerSpace A (d+1)).comap U.subtype
  let m : U →ₗ[ℂ] U ⧸ K := K.mkQ
  let p : U := ⟨x,hx⟩
  let q : U := ⟨y,hy⟩
  let r : U := ⟨z,hz⟩
  have hh : LinearIndependent ℂ ![m q,m p] := by
    apply linearIndependent_fin2.mpr
    refine ⟨fun h ↦ hn ((Submodule.Quotient.mk_eq_zero K).mp h),?_⟩
    intro a ha
    apply hi a
    have he : q - a • p ∈ K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change m (q - a • p) = 0
      rw [map_sub,map_smul,sub_eq_zero]
      exact ha.symm
    change y - a • x ∈ maximal A^(d+1) at he
    rwa [Algebra.smul_def] at he
  have hv := hh.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin];exact hr.symm)
  have he : Set.range ![m q,m p] = {m q,m p} := by
    ext u
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [he] at hv
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (hv.ge (Submodule.mem_top (x := m r)))
  have hm : r - (a • q + b • p) ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change m (r - _) = 0
    rw [map_sub,map_add,map_smul,map_smul,hab,sub_self]
  change z - (a • y + b • x) ∈ maximal A^(d+1) at hm
  exact ⟨a,b,by simpa only [Algebra.smul_def] using hm⟩

end HilbertModality.Middle
