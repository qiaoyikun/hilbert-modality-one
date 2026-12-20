import HilbertModality.TwoWeights

/-! The leading binary cubic has a triple factor or a simple factor. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def Rel (A : LocalModel) (a b c d : ℂ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ ∃ x y, Gen A x y ∧
    algebraMap ℂ A.carrier a*x^3 + 3*algebraMap ℂ A.carrier b*x^2*y +
      3*algebraMap ℂ A.carrier c*x*y^2 + algebraMap ℂ A.carrier d*y^3 ∈ maximal A^4

theorem Rel.flip (h : Rel A a b c d) : Rel A d c b a := by
  obtain ⟨hn,x,y,hg,h⟩ := h
  refine ⟨by tauto,_,_,hg.swap,?_⟩
  convert h using 1
  ring

theorem Rel.mix (h : Rel A a b c d) (t : ℂ) :
    Rel A (a+3*t*b+3*t^2*c+t^3*d) (b+2*t*c+t^2*d) (c+t*d) d := by
  obtain ⟨hn,x,y,hg,h⟩ := h
  refine ⟨?_,_,_,hg.shear (φ t),?_⟩
  · by_contra! he
    obtain ⟨h1,h2,h3,rfl⟩ := he
    simp only [mul_zero,add_zero] at h1 h2 h3
    simp [h3] at h2
    simp [h3,h2] at h1
    simp [h3,h2,h1] at hn
  simp only [map_add,map_mul,map_pow,map_ofNat]
  convert h using 1
  ring

theorem Rel.scale (h : Rel A a b c d) {t : ℂ} (ht : t ≠ 0) :
    Rel A (t^3*a) (t^2*b) (t*c) d := by
  obtain ⟨hn,x,y,hg,h⟩ := h
  have ht' := (isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map φ
  refine ⟨by simpa [ht] using hn,_,_,(hg.swap.scale ht').swap,?_⟩
  have hy : φ t * (φ (t⁻¹) * x) = x := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
  rw [← hy] at h
  simp only [map_mul,map_pow]
  convert h using 1
  ring

theorem pivot (h : Gen A x y) (hr : layerRank A 3 = 3) :
    ∃ x y, Gen A x y ∧ (y^3 ∈ maximal A^4 ∨
      ∃ r : A.carrier, x*y^2 + r*x^3 ∈ maximal A^4) := by
  let U := powerSpace A 3
  let K := (powerSpace A 4).comap U.subtype
  have h1 : x^2*y ∈ maximal A^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left 2) h.right
  have h2 : x*y^2 ∈ maximal A^3 := by
    rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul h.left (Ideal.pow_mem_pow h.right _)
  let v : Fin 4 → U := ![⟨x^3,Ideal.pow_mem_pow h.left 3⟩,
    ⟨3*(x^2*y),Ideal.mul_mem_left _ _ h1⟩,⟨3*(x*y^2),Ideal.mul_mem_left _ _ h2⟩,
    ⟨y^3,Ideal.pow_mem_pow h.right 3⟩]
  have hi : ¬LinearIndependent ℂ (fun i ↦ K.mkQ (v i)) := by
    intro hi
    have hle := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,show finrank ℂ (U ⧸ K) = 3 from hr] at hle
    omega
  obtain ⟨t,ht,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hi
  have hh : ∑ i, t i • v i ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ _ = _
    rw [map_sum]
    simp only [map_smul]
    exact ht
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hh
  change t 0 • x^3 + (t 1 • (3*(x^2*y)) + (t 2 • (3*(x*y^2)) + t 3 • y^3)) ∈
    maximal A^4 at hh
  have hrel : Rel A (t 0) (t 1) (t 2) (t 3) := by
    refine ⟨?_,x,y,h,?_⟩
    · by_contra! H
      obtain ⟨h0,h1,h2,h3⟩ := H
      fin_cases i <;> contradiction
    simp only [Algebra.smul_def] at hh
    convert hh using 1
    ring
  obtain ⟨a,c,ha,hc,hh,x,y,hg,hf⟩ :=
    reduce_binary_cubic (Rel A) Rel.flip Rel.scale Rel.mix hrel
  simp only [map_zero,mul_zero,zero_mul,add_zero] at hf
  rcases hc with rfl|rfl
  · have h0 : a = 1 := ha.resolve_left (by simpa using hh)
    simp [h0] at hf
    exact ⟨_,_,hg.swap,.inl hf⟩
  rw [map_one] at hf
  have hu : IsUnit (3 : A.carrier) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℂ) ≠ 0)).map φ
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  refine ⟨x,y,hg,.inr ⟨r*φ a,?_⟩⟩
  convert Ideal.mul_mem_left _ r hf using 1
  linear_combination -x*y^2*hr

end HilbertModality.Binary.Eight
