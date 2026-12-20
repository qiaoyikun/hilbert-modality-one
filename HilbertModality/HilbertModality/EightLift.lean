import HilbertModality.EightPivot

/-! Lift the relation to a cubic with local coefficients. At a simple
factor we can lift that factor, even when the cubic is not monic. -/
noncomputable section
namespace HilbertModality.Binary.Eight
open Module Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

theorem expand (h : Gen A x y) {z : A.carrier} (hz : z ∈ maximal A^4) :
    ∃ i ∈ maximal A, ∃ j ∈ maximal A, ∃ k ∈ maximal A, ∃ l ∈ maximal A,
      z = i*x^3+j*x^2*y+k*x*y^2+l*y^3 := by
  let E := fun z ↦ ∃ i ∈ maximal A, ∃ j ∈ maximal A, ∃ k ∈ maximal A, ∃ l ∈ maximal A,
      z = i*x^3+j*x^2*y+k*x*y^2+l*y^3
  have add (u v) (hu : E u) (hv : E v) : E (u+v) := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hu
    obtain ⟨p,hp,q,hq,r,hr,s,hs,rfl⟩ := hv
    exact ⟨_,Submodule.add_mem _ ha hp,_,Submodule.add_mem _ hb hq,
      _,Submodule.add_mem _ hc hr,_,Submodule.add_mem _ hd hs,by ring⟩
  rw [show maximal A^4 = maximal A * maximal A * maximal A * maximal A by ring] at hz
  refine Submodule.mul_induction_on (C := E) hz ?_ add
  intro u hu v hv
  refine Submodule.mul_induction_on (C := fun w ↦ E (w*v)) hu ?_
    (fun p q hp hq ↦ by dsimp only;rw [add_mul];exact add _ _ hp hq)
  intro w hw t ht
  refine Submodule.mul_induction_on (C := fun r ↦ E (r*t*v)) hw ?_
    (fun p q hp hq ↦ by dsimp only;rw [add_mul,add_mul];exact add _ _ hp hq)
  intro r hr s hs
  obtain ⟨a,b,rfl⟩ := h.write _ hr
  obtain ⟨c,d,rfl⟩ := h.write _ hs
  obtain ⟨p,q,rfl⟩ := h.write _ ht
  exact ⟨_,Ideal.mul_mem_left _ (a*c*p) hv,
    _,Ideal.mul_mem_left _ (a*c*q+(a*d+b*c)*p) hv,
    _,Ideal.mul_mem_left _ ((a*d+b*c)*q+b*d*p) hv,_,Ideal.mul_mem_left _ (b*d*q) hv,by ring⟩

theorem simple_root (hn : maximal A^(e+1) = ⊥) (a b : A.carrier) {c d : A.carrier}
    (hc : IsUnit c) (hd : d ∈ maximal A) :
    ∃ t ∈ maximal A, a*t^3+b*t^2+c*t+d = 0 := by
  suffices hh : ∀ i : ℕ, ∃ t ∈ maximal A, a*t^3+b*t^2+c*t+d ∈ maximal A^(i+1) by
    simpa only [hn,Ideal.mem_bot] using hh e
  intro i
  induction i with
  | zero => exact ⟨0,Submodule.zero_mem _,by simpa using hd⟩
  | succ i ih =>
    obtain ⟨t,ht,he⟩ := ih
    let u := a*t^2+b*t+c
    have hu : IsUnit u := by
      apply unit_of_close (A := A) hc
      rw [show c-u = -(a*t+b)*t by unfold u; ring]
      exact Ideal.mul_mem_left _ _ ht
    obtain ⟨f,hf⟩ := hu.exists_right_inv
    let s := -f*d
    have hs : s ∈ maximal A := Ideal.mul_mem_left _ _ hd
    have ht' : t-s ∈ maximal A^(i+1) := by
      convert Ideal.mul_mem_left _ f he using 1
      unfold s
      unfold u at hf
      linear_combination -t*hf
    refine ⟨s,hs,?_⟩
    rw [pow_succ]
    convert Ideal.mul_mem_left _ (-(a*(s+t)+b)) (Ideal.mul_mem_mul ht' hs) using 1
    have he' : u*s+d = 0 := by unfold s;linear_combination -d*hf
    unfold u at he'
    linear_combination he'

theorem simple (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    {r : A.carrier} (hr : x*y^2 + r*x^3 ∈ maximal A^4) :
    ∃ x y p, Gen A x y ∧ x*y^2 = x^3*p := by
  obtain ⟨i,_,j,_,k,hk,l,hl,he⟩ := expand h hr
  have hc : IsUnit (1-k) := unit_of_close (A := A) isUnit_one (by simpa using hk)
  obtain ⟨t,ht,ht'⟩ := simple_root hn (r-i) (-j) hc ((maximal A).neg_mem hl)
  let X := x-t*y
  let b := 3*(r-i)*t-j
  let c := 1-k+3*(r-i)*t^2-2*j*t
  have hu : IsUnit c := by
    apply unit_of_close (A := A) hc
    rw [show 1-k-c = (2*j-3*(r-i)*t)*t by unfold c;ring]
    exact Ideal.mul_mem_left _ _ ht
  have h1 : (r-i)*X^3+b*X^2*y+c*X*y^2 = 0 := by
    unfold X b c
    linear_combination he - y^3*ht'
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  obtain ⟨f,hf⟩ := (unit_two A).exists_right_inv
  let v := b*u*f
  have hv : 2*v = b*u := by unfold v;linear_combination b*u*hf
  refine ⟨X,_,v^2-(r-i)*u,((h.swap.shear t).swap).shear (-v),?_⟩
  change X*(y- -v*X)^2 = _
  linear_combination u*h1 - X*y^2*hu + X^2*y*hv

end HilbertModality.Binary.Eight
