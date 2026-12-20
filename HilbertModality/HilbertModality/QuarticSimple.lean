import HilbertModality.QuarticFactors

/-! Normalize the cubic left after a simple factor is separated. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}
local notation (name := phiUTAs) "φ" => algebraMap ℂ A.carrier

theorem Simple.series (h : Gen A x y) (hr : Simple A x y) (hn : maximal A^(e+1) = ⊥) :
    ∃ a ∈ Binary.series A x, ∃ b ∈ Binary.series A x, ∃ c ∈ Binary.series A x,
      x*y^3 = x^2*(a*x^2+b*x*y+c*y^2) := by
  let P := fun v ↦ ∃ a ∈ Binary.series A x, ∃ b ∈ Binary.series A x, ∃ c ∈ Binary.series A x,
    v = x^2*(a*x^2+b*x*y+c*y^2)
  have add : ∀ a b, P a → P b → P (a+b) := by
    rintro _ _ ⟨a,ha,b,hb,c,hc,rfl⟩ ⟨d,hd,f,hf,g,hg,rfl⟩
    refine ⟨_,add_mem ha hd,_,add_mem hb hf,_,add_mem hc hg,?_⟩
    ring
  have aux (l k : ℕ) (hl : e+1 ≤ l+k) : ∀ t ∈ maximal A^2, P (t*x^(k+2)) := by
    induction l generalizing k with
    | zero =>
      intro t _
      rw [pow_eq_zero_of_le (by omega : e+1 ≤ k+2) (h.vanish hn).1,mul_zero]
      exact ⟨_,zero_mem _,_,zero_mem _,_,zero_mem _,by ring⟩
    | succ l ih =>
      apply Lifting.words h P add
      intro i j hij a
      obtain ⟨b,hb⟩ := A.sub_scalar_mem a
      have hw : (a-φ b)*(x^i*y^j) ∈ maximal A^3 := by
        rw [pow_succ' _ 2]
        exact Ideal.mul_mem_mul hb (hij ▸ mixed h i j)
      obtain ⟨w,hw,he⟩ := hr.factor h hw
      let r := φ b*x^k
      have ht : r ∈ Binary.series A x :=
        mul_mem ((Binary.series A x).algebraMap_mem b) (pow_mem (series_x _ _) k)
      have hv : P (x^2*(r*x^i*y^j)) := by
        have hi : i ≤ 2 := by omega
        interval_cases i
        · rw [show j = 2 by omega]
          exact ⟨_,zero_mem _,_,zero_mem _,r,ht,by ring⟩
        · rw [show j = 1 by omega]
          exact ⟨_,zero_mem _,r,ht,_,zero_mem _,by ring⟩
        rw [show j = 0 by omega]
        exact ⟨r,ht,_,zero_mem _,_,zero_mem _,by ring⟩
      convert add _ _ hv (ih (k+1) (by omega) _ hw) using 1
      unfold r
      simp only [pow_succ]
      linear_combination x^k*x*he
  obtain ⟨t,ht,he⟩ := hr
  rw [he,mul_comm]
  exact aux (e+1) 0 le_rfl _ ht

theorem simpleForm (h : Gen A x y) (hr : Simple A x y) (hn : maximal A^(e+1) = ⊥) :
    ∃ z u v, Gen A x z ∧ u ∈ series A x ∧ v ∈ series A x ∧
      x*z^3 = x*(u*x^2*z+v*x^3) := by
  obtain ⟨a,ha,b,hb,c,hc,he⟩ := hr.series h hn
  simpa only [pow_one] using depressCubic 1 h ha hb hc (by simpa using he)

def SimpleForm (A : LocalModel) (x y : A.carrier) (p q k : ℕ) (a : ℂ) :=
  Gen A x y ∧ x*y^3 = x*(x^p*y+x^q+algebraMap ℂ A.carrier a*x^k)

theorem simpleNormal (h : Gen A x y) (hr : Simple A x y) (hn : maximal A^(e+1) = ⊥) :
    ∃ x y p q k a, SimpleForm A x y p q k a := by
  obtain ⟨z,u,v,h,hu,hv,hz⟩ := simpleForm h hr hn
  simpa only [pow_one,SimpleForm] using normalizeCubic 1 h hn hu hv (by simpa using hz)

end HilbertModality.Binary.Four
