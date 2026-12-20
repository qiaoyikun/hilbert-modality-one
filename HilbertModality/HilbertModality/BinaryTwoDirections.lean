import HilbertModality.BinaryDirection

/-! Choose a nonzero last power and a basis in a prescribed layer of dimension two. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n k e s : ℕ} {a b : ℂ}
local notation (name := phiBPGauge) "φ" => algebraMap ℂ A.carrier

namespace Pivot
open Polynomial

theorem wedge (h : Gen A x y) (hr : layerRank A k = 2) :
    ∃ i ≤ k, y^i*x^(k-i) ∉ Submodule.span ℂ {x^k} ⊔ powerSpace A (k+1) := by
  let U := powerSpace A k
  let K := (powerSpace A (k+1)).comap U.subtype
  let z : U := ⟨x^k,Ideal.pow_mem_pow h.left _⟩
  by_contra! hs
  have hv : maximal A^k ≤ Ideal.span {x^k} ⊔ maximal A^(k+1) := by
    apply powers h.swap
    intro i j hij
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (hs i (by omega))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [show k-i = j by omega,Algebra.smul_def] at he
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mul_mem_left _ (φ c)
      (Ideal.subset_span (Set.mem_singleton (x^k))),v,hv,he⟩
  have hu : finrank ℂ (U ⧸ K) ≤ 1 := by
    apply finrank_le_one (K.mkQ z)
    intro t
    obtain ⟨v,rfl⟩ := K.mkQ_surjective t
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp (hv v.property)
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨c,hc⟩ := A.sub_scalar_mem p
    refine ⟨c,?_⟩
    rw [← map_smul]
    symm
    apply (Submodule.Quotient.eq K).mpr
    change v.val - c • (x^k) ∈ maximal A^(k+1)
    rw [Algebra.smul_def,← he]
    convert Submodule.add_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left k) hc) hw using 1
    ring
  exact (show ¬2 ≤ 1 by decide) (hr ▸ (show layerRank A k ≤ 1 from hu))

def form (x y : A.carrier) (n : ℕ) (f : A.carrier →ₗ[ℂ] ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (n+1), C (f (y^i*x^(n-i)) * n.choose i) * Polynomial.X^i

theorem form_eval (x y : A.carrier) (n : ℕ) (f : A.carrier →ₗ[ℂ] ℂ) (t : ℂ) :
    (form x y n f).eval t = f ((x+φ t*y)^n) := by
  rw [add_comm,add_pow,map_sum,form,Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,mul_pow,← map_pow]
  rw [show φ (t^i)*y^i*x^(n-i)*↑(n.choose i) =
      t^i • ((↑(n.choose i):ℂ) • (y^i*x^(n-i))) by
    simp only [Algebra.smul_def,map_natCast,nsmul_eq_mul];ring]
  simp only [map_smul,smul_eq_mul]
  ring

theorem form_coeff (x y : A.carrier) (f : A.carrier →ₗ[ℂ] ℂ) {i : ℕ} (hi : i ≤ n) :
    (form x y n f).coeff i = f (y^i*x^(n-i)) * n.choose i := by
  simp only [form,Polynomial.finset_sum_coeff,coeff_C_mul,coeff_X_pow]
  simp [Finset.sum_ite_eq,
    show i < n+1 by omega]

theorem pair_coeff {p q : Polynomial ℂ} (hq : ∀ i, i < n → q.coeff i = 0) :
    (p*q).coeff n = p.coeff 0*q.coeff n := by
  rw [Polynomial.coeff_mul,Finset.sum_eq_single_of_mem (0,n) (by simp)]
  intro i hi hn
  have := Finset.mem_antidiagonal.mp hi
  rw [hq _ (by by_contra! h;apply hn;ext <;> simp <;> omega),mul_zero]

theorem determinant (x y : A.carrier) (f g : A.carrier →ₗ[ℂ] ℂ)
    (hf : f (x^(k+1)) ≠ 0) (hg : g (y^(n+1)*x^(k-n)) ≠ 0)
    (hz : ∀ i, i < n+1 → g (y^i*x^(k+1-i)) = 0) (hn : n ≤ k) :
    form x y (k+1) f * form x y k (g.comp (LinearMap.mulLeft ℂ y)) -
    form x y k (f.comp (LinearMap.mulLeft ℂ y)) * form x y (k+1) g ≠ 0 := by
  intro he
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) (sub_eq_zero.mp he)
  dsimp only at h
  rw [pair_coeff,pair_coeff,form_coeff _ _ _ (Nat.zero_le _),form_coeff _ _ _ hn,
    form_coeff _ _ g (show n ≤ k+1 by omega),hz _ (by omega),zero_mul,mul_zero] at h
  · simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
      LinearMap.comp_apply,LinearMap.mulLeft_apply,← mul_assoc,← pow_succ'] at h
    exact mul_ne_zero (mul_ne_zero hf hg) (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne') h
  · intro i hi
    rw [form_coeff _ _ _ (by omega),hz _ (by omega),zero_mul]
  intro i hi
  rw [form_coeff _ _ _ (by omega),LinearMap.comp_apply,LinearMap.mulLeft_apply,
    ← mul_assoc,← pow_succ',← show k+1-(i+1) = k-i by omega,hz _ (by omega),zero_mul]

def Axis (A : LocalModel) (x y : A.carrier) (k : ℕ) : Prop :=
  ∀ a : ℂ, x^(k-1)*y-algebraMap ℂ A.carrier a*x^k ∉ maximal A^(k+1)

theorem alive (h : Gen A x y) (hn : maximal A^(e+1) = ⊥) (hx : x^e ≠ 0)
    (he : k ≤ e) : x^k ∉ maximal A^(k+1) := by
  intro hk
  have := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left (e-k)) hk
  rw [← pow_add x,Nat.sub_add_cancel he,← pow_add,show e-k+(k+1) = e+1 by omega,
    hn,Ideal.mem_bot] at this
  contradiction

theorem choose (h : Gen A x y) (hn : maximal A^(e+1) = ⊥) (hx : x^e ≠ 0)
    (hk : k+1 ≤ e) (hr : layerRank A (k+1) = 2) (he : maximal A^e ≠ ⊥)
    {P : Polynomial ℂ} (hp : P ≠ 0) :
    ∃ t, P.eval t ≠ 0 ∧ (x+φ t*y)^e ≠ 0 ∧ Axis A (x+φ t*y) y (k+1) := by
  classical
  have hf : x^(k+1) ∉ powerSpace A (k+1+1) := alive h hn hx hk
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_le_ker_of_notMem hf
  have hv := wedge h hr
  obtain ⟨h₁,h₂⟩ := Nat.find_spec hv
  have hz : Nat.find hv ≠ 0 := by
    intro ho
    rw [ho,pow_zero,one_mul,Nat.sub_zero] at h₂
    exact h₂ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hz
  obtain ⟨g,hg,hg'⟩ := Submodule.exists_le_ker_of_notMem h₂
  rw [hn',Nat.add_sub_add_right] at hg
  have hlow (i) (hi : i < n+1) : g (y^i*x^(k+1-i)) = 0 := by
    apply hg'
    by_contra hu
    exact Nat.find_min hv (by omega : i < Nat.find hv) ⟨by omega,hu⟩
  obtain ⟨t,ht,ht'⟩ := choosePower h.swap he _
    (mul_ne_zero hp (determinant x y f g hf hg hlow (by omega)))
  rw [eval_mul,eval_sub,eval_mul,eval_mul,form_eval,form_eval,form_eval,form_eval,
    LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply] at ht
  refine ⟨t,left_ne_zero_of_mul ht,ht',?_⟩
  intro a ha
  rw [Nat.add_sub_cancel,mul_comm _ y,← Algebra.smul_def a] at ha
  have hu : f _ = 0 := hf' ha
  have hw : g _ = 0 := hg' (Submodule.mem_sup_right ha)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hu hw
  apply right_ne_zero_of_mul ht
  rw [hu,hw];ring

theorem find (h : Gen A x y) (he : maximal A^e ≠ ⊥) (hn : maximal A^(e+1) = ⊥)
    (hr : layerRank A (n+1) ≤ n+1)
    (hk : 0 < k) (hl : k ≤ e) (hs : layerRank A k = 2) :
    ∃ x y, Gen A x y ∧ Ready A x n ∧ x^e ≠ 0 ∧ Axis A x y k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨x,y,h,_,hx⟩ := select h he hn hr
  obtain ⟨t,⟨j,hj⟩,hf⟩ := relation h hr
  let P : Polynomial ℂ := ∑ i, C (t i * (-1)^i.val) * Polynomial.X^i.val
  have hp : P ≠ 0 := by
    intro he
    have hh := congrArg (fun f : Polynomial ℂ ↦ f.coeff j.val) he
    simp only [P,Polynomial.finset_sum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] at hh
    simp [hj] at hh
  obtain ⟨u,hu,hx,hw⟩ := choose h hn hx hl hs he hp
  refine ⟨_,_,genAdd h _,Ready.of_last (genAdd h _) hn ?_,hx,hw⟩
  let J := Ideal.span {x+φ u*y}*maximal A^n
  have hw : ∑ i, φ (t i)*(x^i.val*y^(n+1-i.val)-φ ((-u)^i.val)*y^(n+1)) ∈ J := by
    exact J.sum_mem fun i _ ↦ J.mul_mem_left _ (reduce h u (by omega))
  have hv : φ (P.eval u)*y^(n+1) ∈ J ⊔ maximal A^(n+2) := by
    convert Submodule.sub_mem _ (Submodule.mem_sup_right hf) (Submodule.mem_sup_left hw) using 1
    simp only [P,Polynomial.eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,map_sum,
      Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -u = -1*u by ring,mul_pow]
    simp only [map_mul]
    ring
  have ht := Ideal.mul_mem_left _ (φ ((P.eval u)⁻¹)) hv
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul] at ht

theorem Axis.shear (h : Gen A x y) (hw : Axis A x y k) (hk : 0 < k) (t : A.carrier) :
    Axis A x (y-t*x) k := by
  obtain ⟨b,hb⟩ := A.sub_scalar_mem t
  intro a ha
  apply hw (a+b)
  have ht : x^k*(t-φ b) ∈ maximal A^(k+1) :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) hb
  rw [map_add]
  convert Submodule.add_mem _ ha ht using 1
  rw [← Nat.sub_add_cancel hk]
  simp only [Nat.add_sub_cancel,pow_succ]
  ring

theorem Axis.before (h : Gen A x y) (hw : Axis A x y k) (hn : 0 < n) (hk : n ≤ k) :
    Axis A x y n := by
  intro a ha
  apply hw a
  have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left (k-n)) ha
  rw [← pow_add,show k-n+(n+1) = k+1 by omega,mul_sub,← mul_assoc,← pow_add,
    show k-n+(n-1) = k-1 by omega,mul_left_comm _ (φ a),← pow_add,
    Nat.sub_add_cancel hk] at hh
  exact hh
end Pivot
end HilbertModality.Binary.Lifting
