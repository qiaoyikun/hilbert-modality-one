import HilbertModality.TenTop

/-! The action of a tangent shear on the last two monomials. -/
noncomputable section
namespace HilbertModality.Ternary.Ten
open Module Middle
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

theorem perturb (hn : maximal A^(e+1) = ⊥) (h : Gen A x y z)
    {p : A.carrier} (hp : p ∈ maximal A^2) : Gen A (x+p) y z := by
  let J := Ideal.span ({x+p,y,z} : Set A.carrier)
  have hx : x+p ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  have hz : z ∈ J := Ideal.subset_span (by simp)
  have hl : maximal A ≤ J := by
    rw [← pow_one (maximal A)]
    apply Binary.Scalar.lift_le hn
    rw [pow_one]
    intro v hv
    obtain ⟨r,s,t,rfl⟩ := h.write _ hv
    have hm : x ∈ J ⊔ maximal A^2 :=
      Submodule.mem_sup.mpr ⟨x+p,hx,-p,Submodule.neg_mem _ hp,by abel⟩
    have incl : J ≤ J ⊔ maximal A^2 := le_sup_left
    exact Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hm)
      (Ideal.mul_mem_left _ _ (incl hy))) (Ideal.mul_mem_left _ _ (incl hz))
  refine ⟨Submodule.add_mem _ h.left (Ideal.pow_le_self (by decide : 2 ≠ 0) hp),h.mid,h.right,?_⟩
  intro u hu
  obtain ⟨r,w,hw,rfl⟩ := Ideal.mem_span_insert.mp (hl hu)
  obtain ⟨s,t,rfl⟩ := Ideal.mem_span_pair.mp hw
  exact ⟨r,s,t,add_assoc _ _ _⟩

variable {n : ℕ}

theorem linearize {t : A.carrier} (hx : x ∈ maximal A) (ht : t ∈ maximal A)
    (ht2 : t^2 ∈ maximal A^3) (i : ℕ) :
    (x+t)^(i+1) - (x^(i+1)+(i+1:A.carrier)*x^i*t) ∈ maximal A^(i+2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (x+t)*((x+t)^(i+1)-(x^(i+1)+(i+1:A.carrier)*x^i*t)) ∈ maximal A^(i+3) := by
      rw [pow_succ' _ (i+2)]
      exact Ideal.mul_mem_mul (Submodule.add_mem _ hx ht) ih
    have h2 : x^i*t^2 ∈ maximal A^(i+3) := by
      rw [pow_add];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) ht2
    convert Submodule.add_mem _ h1 (Ideal.mul_mem_left _ (i+1:A.carrier) h2) using 1
    simp only [Nat.cast_succ,pow_succ]
    ring

structure Core (A : LocalModel) (n : ℕ) (x y z : A.carrier) : Prop where
  gen : Gen A x y z
  cut : maximal A^(n+3+1) = ⊥
  xz : x*z = 0
  sq : y^2 ∈ maximal A^3
  yz : y*z ∈ maximal A^(n+3)
  zz : z^2 ∈ maximal A^(n+3)

theorem Core.dir (h : Core A n x y z) : Binary.Direction A x :=
  dir_of_cubic h.cut h.gen h.xz h.sq (Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) h.yz)
    (Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) h.zz)

theorem Core.change (h : Core A n x y z) (u v : A.carrier) :
    (x+(u*y+v*z))^(n+3) = x^(n+3)+(n+3:A.carrier)*u*x^(n+2)*y ∧
    (x+(u*y+v*z))^(n+2)*y = x^(n+2)*y := by
  let t := u*y+v*z
  have ht : t ∈ maximal A := Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.gen.mid)
    (Ideal.mul_mem_left _ _ h.gen.right)
  have hm := Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) h.yz
  have hw := Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) h.zz
  have ht2 : t^2 ∈ maximal A^3 := by
    convert Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ (u^2) h.sq)
      (Ideal.mul_mem_left _ (2*u*v) hm)) (Ideal.mul_mem_left _ (v^2) hw) using 1
    unfold t
    ring
  have ha := linearize h.gen.left ht ht2 (n+2)
  rw [h.cut,Ideal.mem_bot,sub_eq_zero] at ha
  have hb := top_zero h.cut (linearize h.gen.left ht ht2 (n+1)) h.gen.mid
  have hc : t*y ∈ maximal A^3 := by
    rw [show t*y = u*y^2+v*(y*z) by unfold t;ring]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ h.sq) (Ideal.mul_mem_left _ _ hm)
  have hd : x^(n+1)*(t*y) = 0 := by
    have he : x^(n+1)*(t*y) ∈ maximal A^(n+1+3) := by
      rw [pow_add];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) hc
    rw [show n+1+3 = n+3+1 by omega,h.cut] at he
    exact he
  simp only [Nat.cast_add,Nat.cast_ofNat] at ha hb
  constructor
  · unfold t at ha
    simp only [pow_succ] at ha ⊢
    linear_combination ha + (n+3:A.carrier)*v*x^n*x*h.xz
  · change (x+t)^(n+2)*y = _
    linear_combination hb + (n+2:A.carrier)*hd

end HilbertModality.Ternary.Ten
