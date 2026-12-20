import HilbertModality.BinaryFinite

/-! Normalize the last mixed monomial when the last layer has dimension one. -/
noncomputable section
namespace HilbertModality.Binary
open Module
variable {A : LocalModel} {x y : A.carrier} {d k : ℕ}

theorem proportional {i : ℕ} (hr : finrank ℂ (powerSpace A i) = 1)
    (hx : x ∈ maximal A ^ i) (hn : x ≠ 0) (hy : y ∈ maximal A ^ i) :
    ∃ a : ℂ, algebraMap ℂ A.carrier a * x = y := by
  let u : powerSpace A i := ⟨x,hx⟩
  let v : powerSpace A i := ⟨y,hy⟩
  have hu : u ≠ 0 := fun h ↦ hn (congrArg Subtype.val h)
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one hr hu v
  exact ⟨a,by rw [← Algebra.smul_def];exact congrArg Subtype.val ha⟩

theorem Gen.pair (h : Gen A x y) : Gen A (x+y) (x-y) := by
  have hh : Gen A (x+y) x := by
    simpa [add_comm] using (h.shear (-1)).swap
  have ht := (hh.scale (unit_two A)).shear 1
  rwa [show 2*x-1*(x+y) = x-y by ring] at ht

private theorem scale_power {a : ℂ} (ha : a ≠ 0) (hd : 0 < d) :
    ∃ b : ℂ, b ≠ 0 ∧ b^d*a = 1 := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ hd
  refine ⟨b,?_,by rw [hb,inv_mul_cancel₀ ha]⟩
  intro h
  rw [h,zero_pow hd.ne'] at hb
  exact inv_ne_zero ha hb.symm

private theorem weights {a : ℂ} (ha : a ≠ 0) (hk : k ≠ 2) :
    ∃ b : ℂ, b ≠ 0 ∧ b^k*a = b^2 := by
  rcases lt_or_gt_of_ne hk with hl | hl
  · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < 2-k)
    refine ⟨b,?_,?_⟩
    · intro h
      rw [h,zero_pow (by omega : 2-k ≠ 0)] at hb
      exact ha hb.symm
    · rw [← hb,← pow_add,Nat.add_sub_of_le hl.le]
  · obtain ⟨b,hb,hc⟩ := scale_power ha (by omega : 0 < k-2)
    exact ⟨b,hb,by rw [show k = 2+(k-2) by omega,pow_add,mul_assoc,hc,mul_one]⟩

private theorem split_pow (h : x*y = 0) (hd : 0 < d) :
    (x+y)^d = x^d+y^d := by
  induction d,hd using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hxy : x^i*y = 0 := by
      rw [← Nat.sub_add_cancel hi,pow_succ,mul_assoc,h,mul_zero]
    have hyx : y^i*x = 0 := by
      rw [← Nat.sub_add_cancel hi,pow_succ,mul_assoc,mul_comm y x,h,mul_zero]
    rw [pow_succ,ih,add_mul,mul_add,mul_add,hxy,hyx,zero_add,add_zero,pow_succ,pow_succ]

def EndForm (A : LocalModel) (d k : ℕ) : Prop :=
  ∃ x y, Gen A x y ∧ y^2 = x^k ∧ (x^d*y = 0 ∨ x^d*y = x^(d+1))

private theorem split_end (h : Gen A x y) (hz : x*y = 0) (hd : 0 < d)
    (he : y^(d+1) = 0 ∨ y^(d+1) = x^(d+1)) : EndForm A d 2 := by
  refine ⟨_,_,h.pair,by linear_combination -4*hz,?_⟩
  have hxy : x^d*y = 0 := by
    rw [← Nat.sub_add_cancel hd,pow_succ,mul_assoc,hz,mul_zero]
  have hyx : y^d*x = 0 := by
    rw [← Nat.sub_add_cancel hd,pow_succ,mul_assoc,mul_comm y x,hz,mul_zero]
  rw [split_pow hz hd,split_pow hz (Nat.succ_pos _),add_mul,mul_sub,mul_sub,hxy,hyx,
    ← pow_succ,← pow_succ]
  rcases he with he | he
  · right;rw [he];simp [pow_succ]
  · left;rw [he];ring

theorem normalize_end (h : Gen A x y) (hr : finrank ℂ (powerSpace A (d+1)) = 1)
    (hd : 0 < d) (hk : y^2 = x^k) (hn : x^(d+1) ≠ 0) : EndForm A d k := by
  by_cases h2 : k = 2
  · subst k
    have hp := h.pair
    have hz : (x+y)*(x-y) = 0 := by linear_combination -hk
    by_cases hx : (x+y)^(d+1) = 0
    · exact split_end hp.swap (by rw [mul_comm,hz]) hd (.inl hx)
    obtain ⟨a,ha⟩ := proportional hr (Ideal.pow_mem_pow hp.left _) hx (Ideal.pow_mem_pow hp.right _)
    by_cases h0 : a = 0
    · exact split_end hp hz hd (.inl (by rw [← ha,h0,map_zero,zero_mul]))
    obtain ⟨b,hb,hb'⟩ := scale_power h0 (Nat.succ_pos d)
    let φ := algebraMap ℂ A.carrier
    apply split_end (hp.scale ((isUnit_iff_ne_zero.mpr hb).map φ)) _ hd
    · right
      rw [mul_pow,← ha,← map_pow,← mul_assoc,← map_mul,hb',map_one,one_mul]
    · rw [mul_left_comm,hz,mul_zero]
  have hm : x^d*y ∈ maximal A ^ (d+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) h.right
  obtain ⟨a,ha⟩ := proportional hr (Ideal.pow_mem_pow h.left _) hn hm
  by_cases h0 : a = 0
  · exact ⟨x,y,h,hk,.inl (by rw [← ha,h0,map_zero,zero_mul])⟩
  obtain ⟨b,hb,hb'⟩ := weights h0 h2
  let c := algebraMap ℂ A.carrier b
  have hu : IsUnit c := (isUnit_iff_ne_zero.mpr hb).map _
  have hc : c^k * algebraMap ℂ A.carrier a = c^2 := by
    simpa only [map_mul,map_pow] using congrArg (algebraMap ℂ A.carrier) hb'
  refine ⟨_,_,((h.swap.scale (hu.pow 2)).swap.scale (hu.pow k)),?_,.inr ?_⟩
  · rw [mul_pow,mul_pow,hk,← pow_mul,← pow_mul,mul_comm k 2]
  · rw [mul_pow,mul_pow, mul_mul_mul_comm,← ha,← mul_assoc,mul_assoc _ (c^k),hc,
      ← pow_succ]

end HilbertModality.Binary
