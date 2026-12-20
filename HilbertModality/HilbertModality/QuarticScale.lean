import HilbertModality.QuarticMove
import HilbertModality.BinaryRoots

/-! After the affine change, one dilation and a common scale suffice. -/
noncomputable section
namespace HilbertModality.Binary.Quartic
variable {A : LocalModel} {e : ℕ} {a b c : ℂ}

def val (i : Bool) : ℂ := if i then 1 else 0

private theorem ratio (a b c : ℂ) (h : b = 0 ∨ a = 0 ∧ c = 0) :
    ∃ (w q : ℂ) (i j k : Bool), w ≠ 0 ∧ q ≠ 0 ∧
      w^2*a = val i*q ∧ w^3*b = val j*q ∧ w^4*c = val k*q := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact ⟨1,1,false,false,false,one_ne_zero,one_ne_zero,by simp [val,ha,hc]⟩
      exact ⟨1,c,false,false,true,one_ne_zero,hc,by simp [val,ha]⟩
    by_cases hc : c = 0
    · exact ⟨1,a,true,false,false,one_ne_zero,ha,by simp [val,hc]⟩
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (a/c) (by decide : 0 < 2)
    have hwn : w ≠ 0 := by
      intro hw'
      exact div_ne_zero ha hc (by rw [← hw,hw'];norm_num)
    refine ⟨w,w^2*a,true,false,true,hwn,mul_ne_zero (pow_ne_zero _ hwn) ha,by simp [val],
      by simp [val],?_⟩
    change w^4*c = 1*(w^2*a)
    rw [show w^4 = w^2*w^2 by ring,mul_assoc,hw,div_mul_cancel₀ a hc,one_mul]
  obtain ⟨ha,hc⟩ := h.resolve_left hb
  exact ⟨1,b,false,true,false,one_ne_zero,hb,by simp [ha,hc,val]⟩

private theorem scale (hf : Form A e a b c) (hn : maximal A^(e+1) = ⊥) (hd : 5 ≤ e)
    (hb : b = 0 ∨ a = 0 ∧ c = 0) :
    ∃ i j k, Form A e (val i) (val j) (val k) := by
  obtain ⟨x,y,h,hm,h1,h2,h3⟩ := hf
  obtain ⟨w,q,i,j,k,hw,hq,hi,hj,hk⟩ := ratio a b c hb
  let φ := algebraMap ℂ A.carrier
  obtain ⟨v,hv,hv'⟩ := root hn (by omega : 0 < e-4) ((isUnit_iff_ne_zero.mpr hq).map φ)
  have hp : v^e = v^4*φ q := by
    calc v^e = v^(4+(e-4)) := by congr 1;omega
         _ = _ := by rw [pow_add,hv']
  have h1' := congrArg φ hi
  have h2' := congrArg φ hj
  have h3' := congrArg φ hk
  simp only [map_mul,map_pow] at h1' h2' h3'
  refine ⟨i,j,k,_,_,(h.swap.scale hv).swap.scale (hv.mul ((isUnit_iff_ne_zero.mpr hw).map φ)),
    ?_,?_,?_,?_⟩
  · linear_combination v^4*φ w*hm
  · rw [mul_pow v x e,hp]
    unfold φ at *
    linear_combination v^4*(algebraMap ℂ A.carrier w)^2*h1 + v^4*x^e*h1'
  · rw [mul_pow v x e,hp]
    unfold φ at *
    linear_combination v^4*(algebraMap ℂ A.carrier w)^3*h2 + v^4*x^e*h2'
  · rw [mul_pow v x e,hp]
    unfold φ at *
    linear_combination v^4*(algebraMap ℂ A.carrier w)^4*h3 + v^4*x^e*h3'

theorem normalize (hf : Form A e a b c) (hn : maximal A^(e+1) = ⊥) (hd : 5 ≤ e) :
    ∃ i j k, Form A e (val i) (val j) (val k) := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · exact scale hf hn hd (.inl hb)
    apply scale (hf.move hn hd (-a/(2*b))) hn hd
    right
    constructor
    · field_simp
      ring
    · rfl
  apply scale (hf.move hn hd (-b/c)) hn hd
  exact .inl (by rw [div_mul_cancel₀ _ hc,add_neg_cancel])

end HilbertModality.Binary.Quartic
