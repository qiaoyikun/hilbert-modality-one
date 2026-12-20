import HilbertModality.BinaryRoots
import HilbertModality.BinaryPair

/-! Scale the two socle products independently when the last degree exceeds three. -/
noncomputable section
namespace HilbertModality.Binary.Cubic
variable {A : LocalModel} {x y : A.carrier} {e : ℕ}

def val : Fin 4 → ℂ := ![0,1,2/3,1/3]

def Normal (A : LocalModel) (e : ℕ) : Prop :=
  ∃ (x y : A.carrier) (i j k : Fin 4), Gen A x y ∧ x^2*y = val i • x^e ∧
    x*y^2 = val j • x^e ∧ y^3 = val k • x^e

private theorem ratio (A : LocalModel) (b c : ℂ) :
    ∃ (w q : A.carrier) (i j : Fin 4), IsUnit w ∧ IsUnit q ∧
      w^2 * algebraMap ℂ A.carrier b = algebraMap ℂ A.carrier (val i) * q ∧
      w^3 * algebraMap ℂ A.carrier c = algebraMap ℂ A.carrier (val j) * q := by
  let φ := algebraMap ℂ A.carrier
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · exact ⟨1,1,0,0,isUnit_one,isUnit_one,by simp [hb,val],by simp [hc,val]⟩
    exact ⟨1,φ c,0,1,isUnit_one,(isUnit_iff_ne_zero.mpr hc).map φ,
      by simp [hb,val],by simp [φ,val]⟩
  have hu := (isUnit_iff_ne_zero.mpr hb).map φ
  by_cases hc : c = 0
  · exact ⟨1,φ b,1,0,isUnit_one,hu,by simp [φ,val],by simp [hc,val]⟩
  let w := φ (b/c)
  have hw : IsUnit w := (isUnit_iff_ne_zero.mpr (div_ne_zero hb hc)).map φ
  have he : w*φ c = φ b := by unfold w;rw [← map_mul,div_mul_cancel₀ b hc]
  refine ⟨w,w^2*φ b,1,1,hw,(hw.pow 2).mul hu,by simp [val,φ],?_⟩
  change w^3*φ c = φ 1 * (w^2*φ b)
  rw [pow_succ w 2,mul_assoc,he,map_one,one_mul]

theorem scale_long (h : Gen A x y) (hn : maximal A^(e+1) = ⊥) (hd : 3 < e)
    (hm : x^2*y = 0) {b c : ℂ} (hb : x*y^2 = b • x^e) (hc : y^3 = c • x^e) :
    Normal A e := by
  obtain ⟨w,q,i,j,hw,hq,hi,hj⟩ := ratio A b c
  obtain ⟨a,ha,ha'⟩ := root hn (by omega : 0 < e-3) hq
  have hp : a^e = a^3*q := by
    calc a^e = a^(3+(e-3)) := by congr 1;omega
         _ = _ := by rw [pow_add,ha']
  refine ⟨_,_,0,i,j,(h.swap.scale ha).swap.scale (ha.mul hw),?_,?_,?_⟩
  · change (a*x)^2*(a*w*y) = (0 : ℂ) • (a*x)^e
    rw [zero_smul]
    linear_combination a^3*w*hm
  · rw [Algebra.smul_def] at hb
    rw [Algebra.smul_def,mul_pow a x,hp]
    linear_combination a^3*w^2*hb + a^3*x^e*hi
  · rw [Algebra.smul_def] at hc
    rw [Algebra.smul_def,mul_pow a x,hp]
    linear_combination a^3*w^3*hc + a^3*x^e*hj

end HilbertModality.Binary.Cubic
