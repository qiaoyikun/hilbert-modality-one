import HilbertModality.Triple

/-! A single quadratic relation for a ternary algebra with second coefficient five. -/
noncomputable section
namespace HilbertModality.Ternary.Defect
open Module
variable {A : LocalModel} {x y z : A.carrier} {a b c d f g : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

/-- A pivot square with a binary quadratic remainder. -/
def Pivot (A : LocalModel) : Prop :=
  ∃ x y z a b c, Gen A x y z ∧ x^2 +
    algebraMap ℂ A.carrier a*y^2 + algebraMap ℂ A.carrier b*z^2 +
    algebraMap ℂ A.carrier c*y*z ∈ maximal A^3

private theorem diagonal (h : Gen A x y z) (ha : a ≠ 0)
    (hr : φ a*x^2 + φ b*y^2 + φ c*z^2 + φ d*x*y + φ f*x*z + φ g*y*z ∈ maximal A^3) :
    Pivot A := by
  let r := a⁻¹*d/2
  let s := a⁻¹*f/2
  have hr' : 2*φ r = φ (a⁻¹)*φ d := by
    rw [← map_mul,← map_ofNat (algebraMap ℂ A.carrier) 2,← map_mul]
    congr 1
    unfold r
    ring
  have hs' : 2*φ s = φ (a⁻¹)*φ f := by
    rw [← map_mul,← map_ofNat (algebraMap ℂ A.carrier) 2,← map_mul]
    congr 1
    unfold s
    ring
  have hi : φ (a⁻¹) * φ a = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  have hg := (((h.add (φ r)).flip.add (φ s)).flip)
  refine ⟨_,_,_,a⁻¹*b-r^2,a⁻¹*c-s^2,a⁻¹*g-2*r*s,hg,?_⟩
  simp only [map_sub,map_mul,map_pow,map_ofNat]
  convert Ideal.mul_mem_left _ (φ (a⁻¹)) hr using 1
  linear_combination -x^2*hi + x*y*hr' + x*z*hs'

private theorem cross (h : Gen A x y z) (hd : d ≠ 0)
    (hr : φ d*x*y + φ f*x*z + φ g*y*z ∈ maximal A^3) : Pivot A := by
  apply diagonal (h.swap.add (-1)).swap hd (b := 0) (c := 0) (d := d) (f := f+g)
    (g := g)
  simp only [map_zero,map_add]
  convert hr using 1
  ring

theorem pivot (h : Gen A x y z) (hr : layerRank A 2 = 5) : Pivot A := by
  let U := powerSpace A 2
  let K := (powerSpace A 3).comap U.subtype
  have pair {p q : A.carrier} (hp : p ∈ maximal A) (hq : q ∈ maximal A) : p*q ∈ U := by
    change p*q ∈ maximal A^2
    rw [pow_two]
    exact Ideal.mul_mem_mul hp hq
  let v : Fin 6 → U := ![⟨x^2,Ideal.pow_mem_pow h.left 2⟩,
    ⟨y^2,Ideal.pow_mem_pow h.mid 2⟩,⟨z^2,Ideal.pow_mem_pow h.right 2⟩,
    ⟨x*y,pair h.left h.mid⟩,⟨x*z,pair h.left h.right⟩,⟨y*z,pair h.mid h.right⟩]
  have hi : ¬LinearIndependent ℂ (fun i ↦ K.mkQ (v i)) := by
    intro hi
    have hle := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,show finrank ℂ (U ⧸ K) = 5 from hr] at hle
    omega
  obtain ⟨t,ht,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hi
  have hh : ∑ i, t i • v i ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ _ = _
    rw [map_sum]
    simp only [map_smul]
    exact ht
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one] at hh
  have ht' : φ (t 0)*x^2 + φ (t 1)*y^2 + φ (t 2)*z^2 + φ (t 3)*x*y +
      φ (t 4)*x*z + φ (t 5)*y*z ∈ maximal A^3 := by
    change t 0 • x^2 + (t 1 • y^2 + (t 2 • z^2 + (t 3 • (x*y) +
      (t 4 • (x*z) + t 5 • (y*z))))) ∈ maximal A^3 at hh
    simpa only [add_assoc,mul_assoc,Algebra.smul_def] using hh
  by_cases h0 : t 0 ≠ 0
  · exact diagonal h h0 ht'
  by_cases h1 : t 1 ≠ 0
  · apply diagonal h.swap h1 (b := t 0) (c := t 2) (d := t 3) (f := t 5) (g := t 4)
    convert ht' using 1
    ring
  by_cases h2 : t 2 ≠ 0
  · apply diagonal h.flip.swap h2 (b := t 0) (c := t 1) (d := t 4) (f := t 5) (g := t 3)
    convert ht' using 1
    ring
  push_neg at h0 h1 h2
  simp only [h0,h1,h2,map_zero,zero_mul,zero_add] at ht'
  by_cases h3 : t 3 ≠ 0
  · exact cross h h3 ht'
  by_cases h4 : t 4 ≠ 0
  · apply cross h.flip h4 (f := t 3) (g := t 5)
    convert ht' using 1
    ring
  push_neg at h3 h4
  have h5 : t 5 ≠ 0 := by
    intro h5
    fin_cases i <;> contradiction
  apply cross h.swap.flip h5 (f := t 3) (g := t 4)
  convert ht' using 1
  ring

end HilbertModality.Ternary.Defect
