import HilbertModality.QuarticSimple

/-! Elimination of mixed terms and normalization at two double roots. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y z : A.carrier} {n k e s : ℕ} {j : ℕ} {u v w : A.carrier}
local notation (name := phiUTOrder) "φ" => algebraMap ℂ A.carrier

theorem step {J : Ideal A.carrier} (hx : x ∈ J^n) (hy : y ∈ J^k)
    (hl : s ≤ n+k) : x*y ∈ J^s := by
  apply Ideal.pow_le_pow_right hl
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

theorem first (h : Gen A x y) (hn : maximal A^(e+1) = ⊥) {t : A.carrier}
    (ht : t ∈ maximal A^2) : Gen A (x+t) y := by
  let J := Ideal.span ({x+t,y} : Set A.carrier)
  have hh : x+t ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  have he : maximal A ≤ J := by
    rw [← pow_one (maximal A)]
    apply Scalar.lift_le hn
    rw [pow_one]
    intro u hu
    obtain ⟨a,b,rfl⟩ := h.write _ hu
    have hm : x ∈ J ⊔ maximal A^2 :=
      Submodule.mem_sup.mpr ⟨_,hh,-t,Submodule.neg_mem _ ht,by abel⟩
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ hm)
      (Ideal.mul_mem_left _ _ (Submodule.mem_sup_left hy))
  exact ⟨Submodule.add_mem _ h.left (Ideal.pow_le_self (by decide : 2 ≠ 0) ht),
    h.right,fun _ hu ↦ Ideal.mem_span_pair.mp (he hu)⟩

theorem change {t : A.carrier} (ht : t ∈ maximal A^k) (hx : u ∈ series A x) :
    ∃ v ∈ series A (x+t), u-v ∈ maximal A^k := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact ⟨_,series_x _ _,by simpa using Submodule.neg_mem _ ht⟩
  | algebraMap a =>
    exact ⟨_,(series A (x+t)).algebraMap_mem a,by simp⟩
  | add a b _ _ hu hv =>
    obtain ⟨u,hu,he⟩ := hu
    obtain ⟨v,hv,hf⟩ := hv
    exact ⟨_,add_mem hu hv,by rw [add_sub_add_comm];exact Submodule.add_mem _ he hf⟩
  | mul a b _ _ hu hv =>
    obtain ⟨u,hu,he⟩ := hu
    obtain ⟨v,hv,hf⟩ := hv
    rw [show a*b = (a-u)*b+u*(b-v)+u*v by ring]
    refine ⟨_,mul_mem hu hv,?_⟩
    rw [add_sub_cancel_right]
    exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ he) (Ideal.mul_mem_left _ _ hf)

theorem fifth (hx : x ∈ maximal A) (ht : z ∈ maximal A^(k+2)) (hu : u ∈ series A x) :
    ∃ v ∈ series A (x+z), x^5*u-(x+z)^5*v ∈ maximal A^(k+6) := by
  obtain ⟨v,hv,he⟩ := change ht hu
  have hz := Ideal.pow_le_self (by omega : k+2 ≠ 0) ht
  have ham (i : ℕ) : x^(i+1)-(x+z)^(i+1) ∈ maximal A^(k+2+i) := by
    induction i with
    | zero => simpa using Submodule.neg_mem _ ht
    | succ i ih =>
      rw [show x^(i+1+1)-(x+z)^(i+1+1) =
          (x^(i+1)-(x+z)^(i+1))*x-(x+z)^(i+1)*z by simp only [pow_succ];ring]
      rw [← Nat.add_assoc]
      refine Submodule.sub_mem _ ?_ (step (Ideal.pow_mem_pow (Submodule.add_mem _ hx hz) _) ht
        (by omega))
      rw [pow_succ]
      exact Ideal.mul_mem_mul ih hx
  refine ⟨v,hv,?_⟩
  rw [show x^5*u-(x+z)^5*v = x^5*(u-v)+(x^5-(x+z)^5)*v by ring]
  exact Submodule.add_mem _ (step (Ideal.pow_mem_pow hx _) he (by omega))
    (Ideal.mul_mem_right _ _ (ham 4))

theorem delta (h : Gen A x y)
    (hu : u ∈ maximal A^(k+2)) (hv : v ∈ maximal A^(k+2)) :
    (x+u)^2*(y+v)^2-x^2*y^2-2*x*y^2*u-2*x^2*y*v ∈ maximal A^(k+6) := by
  have hx : x ∈ maximal A^1 := by simpa using h.left
  have hy : y ∈ maximal A^1 := by simpa using h.right
  have hy' : y+v ∈ maximal A := Submodule.add_mem _ h.right (Ideal.pow_le_self (by omega) hv)
  have hh := step (s := k+6) (step hu hu le_rfl) (Ideal.pow_mem_pow hy' 2) (by omega)
  have hi := step (s := k+6) (step hv hv le_rfl) (Ideal.pow_mem_pow h.left 2) (by omega)
  have hj := step (s := k+6) (step hu hv le_rfl) (step hx hy le_rfl) (by omega)
  have hl := step (s := k+6) (step hu hv le_rfl) (step hx hv le_rfl) (by omega)
  convert Submodule.add_mem _ (Submodule.add_mem _ hh hi)
    (Submodule.add_mem _ (Ideal.mul_mem_left _ 4 hj) (Ideal.mul_mem_left _ 2 hl)) using 1
  ring

def Decomp (A : LocalModel) (x y : A.carrier) (k : ℕ) (t : A.carrier) :=
  ∃ u ∈ maximal A^(k+2), ∃ v ∈ maximal A^(k+2), ∃ a b : ℂ,
    t+2*x*y^2*u+2*x^2*y*v-x^5*(algebraMap ℂ A.carrier a*x^k)-
      y^5*(algebraMap ℂ A.carrier b*y^k) ∈ maximal A^(k+6)

theorem decomp_mixed (h : Gen A x y) {i j : ℕ} (he : i+j = k+5) (hi : 0 < i)
    (hj : 1 < j) (w : A.carrier) : Decomp A x y k (w*(x^i*y^j)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hm : x^r*y^s ∈ maximal A^(k+2) := (show r+s = k+2 by omega) ▸ mixed h r s
  obtain ⟨v,hv⟩ := (unit_two A).exists_right_inv
  refine ⟨_,Ideal.mul_mem_left _ (-v*w) hm,_,Submodule.zero_mem _,0,0,?_⟩
  simp only [map_zero,pow_add x,pow_add y]
  convert (maximal A^(k+6)).zero_mem using 1
  linear_combination -w*x^r*x*y^s*y^2*hv

theorem decomp_pure (hx : x ∈ maximal A) (w : A.carrier) :
    Decomp A x y k (w*x^(k+5)) := by
  obtain ⟨a,ha⟩ := A.sub_scalar_mem w
  refine ⟨_,Submodule.zero_mem _,_,Submodule.zero_mem _,a,0,?_⟩
  convert Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (k+5)) ha using 1
  rw [map_zero,pow_add]
  ring

theorem Decomp.flip (h : Decomp A y x k w) : Decomp A x y k w := by
  obtain ⟨u,hu,v,hv,a,b,he⟩ := h
  exact ⟨v,hv,u,hu,b,a,by convert he using 1;ring⟩

theorem decompose (h : Gen A x y) (hz : z ∈ maximal A^(k+5)) : Decomp A x y k z := by
  suffices Decomp A x y k (z*1) by simpa
  refine Lifting.words h (Decomp A x y k) ?_ _ 1 ?_ _ hz
  · rintro _ _ ⟨u,hu,v,hv,a,b,ht⟩ ⟨p,hp,q,hq,c,d,hr⟩
    refine ⟨_,Submodule.add_mem _ hu hp,_,Submodule.add_mem _ hv hq,a+c,b+d,?_⟩
    rw [map_add,map_add]
    convert Submodule.add_mem _ ht hr using 1
    ring
  intro i j he w
  rw [mul_one]
  by_cases hi : i = 0
  · subst i
    rw [zero_add] at he
    rw [pow_zero,one_mul,he]
    exact (decomp_pure h.right w).flip
  by_cases hj : j = 0
  · subst j
    rw [add_zero] at he
    rw [pow_zero,mul_one,he]
    exact decomp_pure h.left w
  by_cases hj' : 1 < j
  · exact decomp_mixed h he (by omega) hj' _
  rw [mul_comm (x^i)]
  exact (decomp_mixed h.swap (by omega : j+i = k+5) (by omega) (by omega) w).flip

def Approx (A : LocalModel) (k : ℕ) :=
  ∃ x y, Gen A x y ∧ ∃ p ∈ series A x, ∃ q ∈ series A y,
    x^2*y^2-x^5*p-y^5*q ∈ maximal A^(k+5)

theorem Approx.next (hn : maximal A^(e+1) = ⊥) (h : Approx A k) : Approx A (k+1) := by
  obtain ⟨x,y,h,p,hp,q,hq,he⟩ := h
  obtain ⟨u,hu,v,hv,a,b,hm⟩ := decompose h he
  obtain ⟨r,hr,hi⟩ := fifth h.left hu
    (add_mem hp (mul_mem ((series A x).algebraMap_mem a) (pow_mem (series_x A x) k)))
  obtain ⟨s,hs,hj⟩ := fifth h.right hv
    (add_mem hq (mul_mem ((series A y).algebraMap_mem b) (pow_mem (series_x A y) k)))
  have hg := first h hn (Ideal.pow_le_pow_right (by omega : 2 ≤ k+2) hu)
  have ht := (first hg.swap hn (Ideal.pow_le_pow_right (by omega : 2 ≤ k+2) hv)).swap
  refine ⟨_,_,ht,r,hr,s,hs,?_⟩
  rw [show k+1+5 = k+6 by omega]
  convert Submodule.add_mem _ (Submodule.add_mem _ (delta h hu hv) hm)
    (Submodule.add_mem _ hi hj) using 1
  ring

theorem pair (h : Gen A x y) (hn : maximal A^(e+1) = ⊥)
    (he : x^2*y^2 ∈ maximal A^5) :
    ∃ x y p q, Gen A x y ∧ 5 ≤ p ∧ 5 ≤ q ∧ x^2*y^2 = x^p+y^q := by
  have hs (k : ℕ) : Approx A k := by
    induction k with
    | zero => exact ⟨x,y,h,_,zero_mem _,_,zero_mem _,by simpa⟩
    | succ k ih => exact ih.next hn
  obtain ⟨x,y,h,r,hr,s,ht,hh⟩ := hs e
  rw [bot_unique ((Ideal.pow_le_pow_right (by omega : e+1 ≤ e+5)).trans hn.le),
    Ideal.mem_bot,sub_eq_zero,sub_eq_iff_eq_add',add_comm] at hh
  obtain ⟨p,U,hp,hu,he⟩ := factor_series h.left (h.vanish hn).1 hr 5
  obtain ⟨q,V,hq,hv,hf⟩ := factor_series h.right (h.swap.vanish hn).1 ht 5
  rw [he,hf] at hh
  obtain ⟨a,b,ha,hb⟩ := matrix hn (p-2) (-2) (-2) (q-2)
    (by nlinarith) hu.unit hv.unit
  simp only [zpow_sub,zpow_neg,zpow_natCast,zpow_ofNat,div_eq_mul_inv] at ha hb
  have he' : a^p = a^2*b^2*hu.unit := by
    rw [← ha]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [mul_left_comm (b^2),mul_inv_cancel_left,mul_inv_cancel,mul_one]
  have hf' : b^q = a^2*b^2*hv.unit := by
    rw [← hb]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [mul_left_comm (b^2),mul_inv_cancel_left,mul_inv_cancel,mul_one]
  refine ⟨_,_,p,q,(h.swap.scale a.isUnit).swap.scale b.isUnit,hp,hq,?_⟩
  simp only [mul_pow,← Units.val_pow_eq_pow_val,he',hf',Units.val_mul,IsUnit.unit_spec]
  simp only [Units.val_pow_eq_pow_val]
  linear_combination a.val^2*b.val^2*hh
end HilbertModality.Binary.Four
