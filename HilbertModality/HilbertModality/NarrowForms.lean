import HilbertModality.NarrowReduction

/-! Two coefficients suffice for an arbitrary positive terminal string of ones. -/
noncomputable section
namespace HilbertModality.Narrow
open Module Ternary
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation (name := phiNInitial) "φ" => algebraMap ℂ A.carrier

section
variable {n s : ℕ}

def H (n s : ℕ) : HF := [1,3] ++ block 2 (n+1) ++ block 1 s

theorem degree (n s : ℕ) : lastDegree (H n s) = n+2+s := by simp [H,block,lastDegree];omega

namespace Drop

/-- Common choice of generators for the one- and two-parameter bounds. -/
theorem start (ha : HasHilbert A (H n s)) (hs : 1 ≤ s) :
    ∃ x y z, Gen A x y z ∧ Binary.Direction A x ∧ x*z = 0 ∧
      x^(n+2)*y = 0 ∧ x^(n+2+s) ≠ 0 ∧ Cross A x y z (n+1) (n+2+s) := by
  have hr : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have ht : layerRank A (n+2) = 2 := by
    rw [ha.2.2.2]
    unfold H coeff
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [block]),
      List.getElem?_append_right (by simp)]
    simp [block,List.getElem?_replicate]
  have hp : layerRank A (n+3) = 1 := by
    rw [ha.2.2.2]
    unfold H coeff
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [block])]
    simp [block,List.getElem?_replicate,show 0 < s by omega]
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [degree,show n+2+s=n+s+2 by omega] at hn he
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨_,_,_,h,d,hz⟩ := direction h hn hr
  obtain ⟨x,y,z,h,d,hz,hx⟩ := point h d hz he
  obtain ⟨y,h,hy⟩ := adapted h hn hx (by omega : n+3 ≤ n+s+2) hp
  obtain ⟨c,r,h1⟩ := endpoints h d hz hn hx (by omega) hr ht hy
    (show y*z ∈ maximal A^2 by rw [pow_two];exact Ideal.mul_mem_mul h.mid h.right)
    (by linear_combination y*hz)
  obtain ⟨l,m,h2⟩ := endpoints h d hz hn hx (by omega) hr ht hy
    (Ideal.pow_mem_pow h.right 2) (by linear_combination z*hz)
  rw [show n+s+2=n+1+(s+1) by omega] at hn h1 h2
  obtain ⟨y,h,hy,hf⟩ := opposite h hz hn (by omega) (by omega) hy h1 h2
  rw [show n+2+s=n+1+(s+1) by omega]
  refine ⟨x,y,z,h,d,hz,hy,?_,hf⟩
  rw [show n+1+(s+1) = n+s+2 by omega]
  exact hx

end Drop

theorem initial (ha : HasHilbert A (H n s)) (hs : 1 ≤ s) :
    ∃ x y z, Gen A x y z ∧ Binary.Direction A x ∧ x*z = 0 ∧
      x^(n+2)*y = 0 ∧ Ends A x y z (n+1) (n+2+s) := by
  obtain ⟨x,y,z,h,d,hz,hy,_,hf⟩ := Drop.start ha hs
  exact ⟨x,y,z,h,d,hz,hy,hf.ends⟩

end

variable {n b s : ℕ}

def tip {V : Type} (i : Bool) (R X : V) := if i then R else X

theorem scaled {p r : A.carrier} (h : ∃ c : ℂ, p = φ c*r ∨ p = φ c*x) :
    ∃ (c : ℂ) (i : Bool), p = c • tip i r x := by
  obtain ⟨c,h|h⟩ := h
  · exact ⟨c,true,by rw [Algebra.smul_def];exact h⟩
  exact ⟨c,false,by rw [Algebra.smul_def];exact h⟩

theorem lastScale (h : Gen A x y z) (hz : x*z = 0) (hh : Ends A x y z b e) :
    ∃ (Z : A.carrier) (u i j : Bool) (m : ℂ), Gen A x y Z ∧ x*Z = 0 ∧
      y*Z = value u • tip i (x^b*y) (x^e) ∧ Z^2 = m • tip j (x^b*y) (x^e) := by
  obtain ⟨c,i,hi⟩ := scaled hh.1
  obtain ⟨l,j,hj⟩ := scaled hh.2
  obtain ⟨t,ht,hu⟩ := scale_bit c (show 0 < 1 by decide)
  obtain ⟨u,hu⟩ := hu.code
  rw [pow_one] at hu
  refine ⟨_,u,i,j,t^2*l,((h.flip.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap).flip,
    ?_,?_,?_⟩
  · rw [mul_left_comm,hz,mul_zero]
  · rw [mul_left_comm,hi,← hu,mul_smul,Algebra.smul_def t]
  rw [mul_pow,hj,mul_smul,Algebra.smul_def (t^2),map_pow]

def Shape (A : LocalModel) (b e r j i : ℕ) (u v w : Bool) (p q : ℂ) : Prop :=
  ∃ x y z, Gen A x y z ∧ x*z = 0 ∧ x^(b+1)*y = 0 ∧
    y^2 = x^r*y + x^(j+1) + p • x^(i+1) ∧
    y*z = value u • tip v (x^b*y) (x^e) ∧ z^2 = q • tip w (x^b*y) (x^e)

theorem shapes (ha : HasHilbert A (H n s)) (hs : 1 ≤ s) :
    ∃ r j i u v w p q, Shape A (n+1) (n+2+s) r j i u v w p q := by
  obtain ⟨_,_,_,h,d,hz,hy,hh⟩ := initial ha hs
  have hn := ha.2.2.1
  rw [degree] at hn
  obtain ⟨_,_,r,j,i,p,h,hz,hy,hh,hq⟩ := normalize h d hz hn hy hh
  obtain ⟨_,u,v,w,q,h,hz,h1,h2⟩ := lastScale h hz hh
  exact ⟨r,j,i,u,v,w,p,q,_,_,_,h,hz,hy,hq,h1,h2⟩
end HilbertModality.Narrow
