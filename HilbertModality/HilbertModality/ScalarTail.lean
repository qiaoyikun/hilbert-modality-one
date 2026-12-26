import HilbertModality.ScalarLayer
import HilbertModality.LawToIdeal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin

/-!
# A single one-dimensional layer

The complex argument uses polarization, the library's principal-power lemma
and the kernel of multiplication by x on the first principal power.
The mixed-product conclusion includes the terminal case d = e.
-/

noncomputable section
namespace HilbertModality.ScalarTail
open Binary.Scalar

variable {A : LocalModel} {d e : ℕ} {x y : A.carrier}

section Polarization
open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R} {n : ℕ} {u v z : R}

/-- Separate a nonzero linear coefficient with a complex linear functional. -/
private theorem linear_term (h : ∀ t : ℂ, z * (t • v + u)^(n+1) = 0) :
    z*v*u^n = 0 := by
  by_contra hn
  obtain ⟨L,hL,_⟩ := Submodule.exists_le_ker_of_notMem
    (show z*v*u^n ∉ (⊥ : Submodule ℂ R) from hn)
  let a : ℕ → ℂ := fun j ↦ L (z * v^j * u^(n+1-j)) * ((n+1).choose j : ℂ)
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (n+2), C (a j) * Polynomial.X ^ j
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero]
    suffices p.eval t = L (z * (t • v + u)^(n+1)) by rw [this, h, map_zero]
    rw [add_pow,Finset.mul_sum,map_sum]
    unfold p
    rw [eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_mul,eval_C,eval_pow,eval_X,smul_pow]
    have he : z * (t ^ j • v ^ j * u ^ (n+1-j) * ↑((n+1).choose j)) =
        (t ^ j * ((n+1).choose j : ℂ)) • (z * v^j * u^(n+1-j)) := by
      simp only [Algebra.smul_def,map_mul,map_natCast]
      ring
    rw [he,map_smul,smul_eq_mul]
    unfold a
    ring
  have ha := congrArg (fun f : Polynomial ℂ ↦ f.coeff 1) hp
  simp only [p,finset_sum_coeff,coeff_C_mul_X_pow,coeff_zero] at ha
  have hz : L (z*v*u^n) * ((n+1 : ℕ) : ℂ) = 0 := by
    simpa [a,Finset.sum_ite_eq,Nat.choose_one_right] using ha
  exact hL ((mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

private theorem polarize (h : ∀ a ∈ I, z * a^n = 0) {w : R} (hw : w ∈ I^n) :
    z*w = 0 := by
  induction n generalizing z w with
  | zero =>
    have hz : z = 0 := by simpa using h 0 I.zero_mem
    rw [hz,zero_mul]
  | succ n ih =>
    rw [pow_succ',← smul_eq_mul] at hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro b hb u hu
      rw [smul_eq_mul,← mul_assoc]
      refine ih (fun a ha ↦ linear_term (fun t ↦ h _ ?_)) hu
      exact I.add_mem ((I.restrictScalars ℂ).smul_mem t hb) ha
    intro a b ha hb
    rw [mul_add,ha,hb,zero_add]

end Polarization

/-- A nonzero power of the maximal ideal contains a nonzero pure power. -/
theorem exists_top (h : maximal A ^ e ≠ ⊥) : ∃ x ∈ maximal A, x^e ≠ 0 := by
  by_contra! hh
  apply h
  apply eq_bot_iff.mpr
  intro w hw
  exact Ideal.mem_bot.mpr (by simpa using polarize (z := 1) (fun a ha ↦ by simp [hh a ha]) hw)

private theorem lower_nonzero (hx : x ∈ maximal A) (he : x^e ≠ 0)
    (hn : maximal A ^ (e+1) = ⊥) (hd : d ≤ e) :
    x^d ∉ maximal A ^ (d+1) := by
  intro h
  have hv := Ideal.mul_mem_mul h (Ideal.pow_mem_pow hx (e-d))
  rw [← pow_add,← pow_add,show d+1+(e-d) = e+1 by omega,
    show d+(e-d) = e by omega,hn] at hv
  exact he (Ideal.mem_bot.mp hv)

/-- Existence of an allowed choice in any positive layer up to the last one. -/
theorem exists_power (hde : d ≤ e) (he : maximal A ^ e ≠ ⊥)
    (hn : maximal A ^ (e+1) = ⊥) : ∃ x ∈ maximal A, x^d ∉ maximal A ^ (d+1) := by
  obtain ⟨x,hx,hp⟩ := exists_top he
  exact ⟨x,hx,lower_nonzero hx hp hn hde⟩

/-- The part of the radical annihilated by the preceding power of x. -/
def transverse (A : LocalModel) (x : A.carrier) (d : ℕ) : Ideal A.carrier :=
  maximal A ⊓ LinearMap.ker (LinearMap.mul A.carrier A.carrier (x^(d-1)))

theorem mem_transverse : y ∈ transverse A x d ↔ y ∈ maximal A ∧ x^(d-1)*y = 0 := Iff.rfl

/-- The chosen generator and its nonzero terminal power. -/
structure Chain (A : LocalModel) (x : A.carrier) (d e : ℕ) : Prop where
  pos : 1 ≤ d
  bound : d ≤ e
  mem : x ∈ maximal A
  nonzero : x^e ≠ 0
  cutoff : maximal A ^ (e+1) = ⊥
  powers : ∀ i, d ≤ i → maximal A ^ i = Ideal.span {x^i}

/-- Every choice whose d-th power survives modulo the next layer works. -/
theorem chain_of_power (hd : 1 ≤ d) (hde : d ≤ e) (hr : layerRank A d = 1)
    (he : maximal A ^ e ≠ ⊥) (hn : maximal A ^ (e+1) = ⊥)
    (hx : x ∈ maximal A) (hp : x^d ∉ maximal A ^ (d+1)) : Chain A x d e := by
  cases d with
  | zero => omega
  | succ q =>
    have hs := principal_powers hx (principal hx hn hr hp)
    refine ⟨hd,hde,hx,?_,hn,hs⟩
    rw [hs _ hde] at he
    exact mt Ideal.span_singleton_eq_bot.mpr he

theorem exists_chain (hd : 1 ≤ d) (hde : d ≤ e) (hr : layerRank A d = 1)
    (he : maximal A ^ e ≠ ⊥) (hn : maximal A ^ (e+1) = ⊥) :
    ∃ x, Chain A x d e := by
  obtain ⟨x,hx,hp⟩ := exists_power hde he hn
  exact ⟨x,chain_of_power hd hde hr he hn hx hp⟩

namespace Chain
variable (h : Chain A x d e)
include h

theorem decompose : maximal A = Ideal.span {x} ⊔ transverse A x d := by
  apply le_antisymm _ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) inf_le_left)
  intro a ha
  have hp := h.powers d le_rfl
  rw [← Nat.sub_add_cancel h.pos] at hp
  obtain ⟨c,hc⟩ := adjust h.mem hp ha
  refine Submodule.mem_sup.mpr ⟨-(c*x),?_,a+c*x,mem_transverse.mpr ⟨?_,hc⟩,by abel⟩
  · exact Submodule.neg_mem _ (Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩)
  exact (maximal A).add_mem ha (Ideal.mul_mem_left _ _ h.mem)

theorem kills {u z : A.carrier} (hu : u ∈ transverse A x d)
    (hz : z ∈ maximal A ^ d) : u*z = 0 := by
  rw [h.powers d le_rfl] at hz
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
  have he : x^d = x^(d-1)*x := by rw [← pow_succ,Nat.sub_add_cancel h.pos]
  rw [he]
  linear_combination x*b*(mem_transverse.mp hu).2

theorem annihilate : transverse A x d * maximal A ^ d = ⊥ :=
  eq_bot_iff.mpr <| Ideal.mul_le.mpr fun _ hu _ hz ↦ Ideal.mem_bot.mpr (h.kills hu hz)

/-- The mixed products already belong to the final nonzero power. -/
theorem mixed_le : transverse A x d * maximal A ^ (d-1) ≤ maximal A ^ e := by
  apply Ideal.mul_le.mpr
  intro u hu z hz
  have ht (v : A.carrier) (hv : v ∈ maximal A) : v*z ∈ maximal A ^ d := by
    have := Ideal.mul_mem_mul hv hz
    rwa [← pow_succ',Nat.sub_add_cancel h.pos] at this
  have hk : x*(u*z) = 0 := by rw [mul_left_comm]; exact h.kills hu (ht x h.mem)
  have hd := h.pos
  cases d with
  | zero => omega
  | succ q => exact in_top h.mem h.bound h.powers h.nonzero (ht u (mem_transverse.mp hu).1) hk

theorem scalar {i : ℕ} (hi : d ≤ i) (hy : y ∈ maximal A ^ i) :
    ∃ c : ℂ, y - c • x^i ∈ maximal A ^ (i+1) := by
  rw [h.powers i hi] at hy
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  refine ⟨c,?_⟩
  rw [Algebra.smul_def,mul_comm (algebraMap ℂ _ _),← mul_sub,pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mem _) hc

theorem mixed {u z : A.carrier} (hu : u ∈ transverse A x d)
    (hz : z ∈ maximal A ^ (d-1)) : ∃ c : ℂ, u*z = c • x^e := by
  obtain ⟨c,hc⟩ := h.scalar h.bound (h.mixed_le (Ideal.mul_mem_mul hu hz))
  rw [h.cutoff,Ideal.mem_bot,sub_eq_zero] at hc
  exact ⟨c,hc⟩

theorem span {i : ℕ} (hi : d ≤ i) (ht : i ≤ e) :
    powerSpace A i = Submodule.span ℂ ((fun j ↦ x^j) '' Set.Icc i e) := by
  apply le_antisymm
  · let W := Submodule.span ℂ ((fun j ↦ x^j) '' Set.Icc i e)
    apply Nat.decreasingInduction' (P := fun k ↦ powerSpace A k ≤ W) (n := e+1) _ (by omega)
    · intro a ha
      change a ∈ maximal A ^ (e+1) at ha
      rw [h.cutoff,Ideal.mem_bot] at ha
      exact ha.symm ▸ W.zero_mem
    intro k hk hki ih a ha
    obtain ⟨c,hc⟩ := h.scalar (hi.trans hki) (y := a) ha
    have hx : x^k ∈ W := Submodule.subset_span ⟨k,⟨hki,by omega⟩,rfl⟩
    simpa using W.add_mem (ih hc) (W.smul_mem c hx)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact Ideal.pow_le_pow_right hj.1 (Ideal.pow_mem_pow h.mem j)

theorem rank_one {i : ℕ} (hi : d ≤ i) (ht : i ≤ e) : layerRank A i = 1 := by
  let V := powerSpace A i
  let W := (powerSpace A (i+1)).comap V.subtype
  let v : V := ⟨x^i,Ideal.pow_mem_pow h.mem i⟩
  have hv : W.mkQ v ≠ 0 := fun hh ↦ lower_nonzero h.mem h.nonzero h.cutoff ht
    ((Submodule.Quotient.mk_eq_zero W).mp hh)
  apply (finrank_eq_one_iff_of_nonzero' (W.mkQ v) hv).mpr
  intro w
  obtain ⟨u,rfl⟩ := W.mkQ_surjective w
  obtain ⟨c,hc⟩ := h.scalar hi (y := u.val) u.property
  refine ⟨c,?_⟩
  rw [← map_smul]
  exact ((Submodule.Quotient.eq W).mpr (show u - c • v ∈ W from hc)).symm

theorem kill_tip (hy : y ∈ transverse A x d ⊔ maximal A ^ 2) :
    x^(e-1)*y = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  have h1 : x^(e-1)*u = 0 := by
    have := h.bound
    rw [show e-1 = e-d+(d-1) by have := h.pos; omega,pow_add,mul_assoc,
      (mem_transverse.mp hu).2,mul_zero]
  have h2 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mem (e-1)) hv
  rw [← pow_add,show e-1+2 = e+1 by have := h.pos;have := h.bound;omega,
    h.cutoff,Ideal.mem_bot] at h2
  rw [mul_add,h1,h2,zero_add]

theorem tangent (hy : y ∈ maximal A) :
    ∃ c : ℂ, y - c • x ∈ transverse A x d ⊔ maximal A ^ 2 := by
  rw [h.decompose] at hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  exact ⟨c,Submodule.mem_sup.mpr
    ⟨v,hv,x*(a-algebraMap ℂ _ c),by rw [sq]; exact Ideal.mul_mem_mul h.mem hc,
      by rw [Algebra.smul_def]; ring⟩⟩

/-- On the tangent space the covector is defined by multiplying by x^(e-1).
Its kernel is the image of the transverse ideal. -/
theorem covector : ∃ L : A.carrier →ₗ[ℂ] ℂ, L x = 1 ∧
    (∀ y ∈ maximal A, x^(e-1)*y = L y • x^e) ∧
    (∀ y ∈ maximal A, y - L y • x ∈ transverse A x d ⊔ maximal A ^ 2) ∧
    ∀ y ∈ maximal A, L y = 0 ↔ y ∈ transverse A x d ⊔ maximal A ^ 2 := by
  have hx : x^e ∉ (⊥ : Submodule ℂ A.carrier) := h.nonzero
  obtain ⟨g,hg,_⟩ := Submodule.exists_le_ker_of_notMem hx
  let L := (g (x^e))⁻¹ • g.comp (LinearMap.mul ℂ A.carrier (x^(e-1)))
  have he : x^(e-1)*x = x^e := by
    have := h.pos.trans h.bound
    rw [← pow_succ,Nat.sub_add_cancel this]
  have hc (y : A.carrier) (c : ℂ) (hy : y - c • x ∈ transverse A x d ⊔ maximal A ^ 2) :
      x^(e-1)*y = c • x^e ∧ L y = c := by
    have hz := h.kill_tip hy
    rw [mul_sub,mul_smul_comm,he,sub_eq_zero] at hz
    refine ⟨hz,?_⟩
    change (g (x^e))⁻¹ * g (x^(e-1)*y) = c
    rw [hz,map_smul,smul_eq_mul,mul_comm c,inv_mul_cancel_left₀ hg]
  have hd (y) (hy : y ∈ maximal A) : y - L y • x ∈ transverse A x d ⊔ maximal A ^ 2 := by
    obtain ⟨c,hc'⟩ := h.tangent hy
    rwa [(hc y c hc').2]
  refine ⟨L,(hc x 1 (by simp)).2,fun y hy ↦ (hc y _ (hd y hy)).1,hd,?_⟩
  intro y hy
  constructor
  · intro hh
    simpa [hh] using hd y hy
  exact fun hh ↦ (hc y 0 (by simpa using hh)).2

omit h in
/-- Replacing one factor at a time leaves the error in E times the preceding power. -/
private theorem product_error {E : Ideal A.carrier} (hx : x ∈ maximal A)
    (L : A.carrier →ₗ[ℂ] ℂ) (hl : ∀ y ∈ maximal A, y - L y • x ∈ E)
    (i : ℕ) (f : Fin i → A.carrier) (hf : ∀ j, f j ∈ maximal A) :
    (∏ j, f j) - (∏ j, L (f j)) • x^i ∈ E * maximal A ^ (i-1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let c := ∏ j : Fin i, L (f j.succ)
    let a := ∏ j : Fin i, f j.succ
    have h₁ : (a - c • x^i) * f 0 ∈ E * maximal A ^ i := by
      have he := Ideal.mul_mem_mul (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)) (hf 0)
      rw [mul_assoc,← pow_succ] at he
      exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (by omega : i ≤ i-1+1)) he
    have h₂ : (f 0 - L (f 0) • x) * (c • x^i) ∈ E * maximal A ^ i :=
      Ideal.mul_mem_mul (hl _ (hf 0))
        (((maximal A ^ i).restrictScalars ℂ).smul_mem c (Ideal.pow_mem_pow hx i))
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Nat.add_sub_cancel]
    change f 0 * a - (L (f 0)*c) • x^(i+1) ∈ _
    convert Submodule.add_mem _ h₁ h₂ using 1
    simp only [pow_succ,Algebra.smul_def,map_mul]
    ring

/-- One functional works simultaneously in every degree of the tail. The
condition d < e is needed for the product identity at degree d. -/
theorem pure (hde : d < e) :
    ∃ L : A.carrier →ₗ[ℂ] ℂ, L x = 1 ∧
      (∀ y ∈ maximal A, x^(e-1)*y = L y • x^e) ∧
      (∀ y ∈ maximal A ^ 2, L y = 0) ∧
      (∀ y ∈ maximal A, L y = 0 ↔ ∃ z ∈ transverse A x d, y-z ∈ maximal A ^ 2) ∧
      ∀ i, d ≤ i → ∀ f : Fin i → A.carrier, (∀ j, f j ∈ maximal A) →
        (∏ j, f j) - (∏ j, L (f j)) • x^i ∈ maximal A ^ (i+1) := by
  obtain ⟨L,hx,hl,ht,hk⟩ := h.covector
  refine ⟨L,hx,hl,?_,?_,?_⟩
  · intro y hy
    have hy' : y ∈ maximal A := by rw [sq] at hy; exact Ideal.mul_le_left hy
    exact (hk y hy').mpr (Submodule.mem_sup_right hy)
  · intro y hy
    rw [hk y hy]
    constructor
    · intro he
      obtain ⟨z,hz,u,hu,rfl⟩ := Submodule.mem_sup.mp he
      exact ⟨z,hz,by simpa using hu⟩
    rintro ⟨z,hz,hh⟩
    exact Submodule.mem_sup.mpr ⟨z,hz,y-z,hh,by abel⟩
  intro i hi f hf
  have he := product_error h.mem L ht i f hf
  have hd := h.pos
  rw [Ideal.sup_mul,← pow_add,show 2+(i-1) = i+1 by omega] at he
  suffices transverse A x d * maximal A ^ (i-1) ≤ maximal A ^ (i+1) by
    rwa [sup_eq_right.mpr this] at he
  rcases hi.eq_or_lt with rfl|hi
  · exact h.mixed_le.trans (Ideal.pow_le_pow_right hde)
  exact (Ideal.mul_mono_right (Ideal.pow_le_pow_right (by omega : d ≤ i-1))).trans
    (h.annihilate.le.trans bot_le)

/-- The covector on the quotient itself, including its kernel at d = e.
Products are computed on arbitrary representatives of the inputs. -/
theorem graded :
    let M := (maximal A).restrictScalars ℂ
    let W := (powerSpace A 2).comap M.subtype
    ∃ ℓ : (M ⧸ W) →ₗ[ℂ] ℂ, ℓ (W.mkQ ⟨x,h.mem⟩) = 1 ∧
      (∀ y : M, x^(e-1)*y.val = ℓ (W.mkQ y) • x^e) ∧
      (∀ y : M, ℓ (W.mkQ y) = 0 ↔ ∃ z ∈ transverse A x d, y.val-z ∈ maximal A ^ 2) ∧
      (d < e → ∀ i, d ≤ i → ∀ f : Fin i → M,
        (∏ j, (f j).val) - (∏ j, ℓ (W.mkQ (f j))) • x^i ∈ maximal A ^ (i+1)) := by
  let M := (maximal A).restrictScalars ℂ
  let W := (powerSpace A 2).comap M.subtype
  obtain ⟨L,hx,hl,_,hk⟩ := h.covector
  have hw : W ≤ LinearMap.ker (L.comp M.subtype) := by
    intro y hy
    exact (hk _ y.property).mpr (Submodule.mem_sup_right hy)
  let ℓ := W.liftQ (L.comp M.subtype) hw
  refine ⟨ℓ,hx,fun y ↦ hl _ y.property,?_,?_⟩
  · intro y
    change L y.val = 0 ↔ _
    rw [hk _ y.property]
    constructor
    · intro he
      obtain ⟨z,hz,u,hu,hy⟩ := Submodule.mem_sup.mp he
      exact ⟨z,hz,by rw [← hy,add_sub_cancel_left]; exact hu⟩
    rintro ⟨z,hz,hh⟩
    exact Submodule.mem_sup.mpr ⟨z,hz,y.val-z,hh,by abel⟩
  intro hde i hi f
  obtain ⟨G,_,hg,_,_,hp⟩ := h.pure hde
  have he (j) : ℓ (W.mkQ (f j)) = G (f j).val :=
    smul_left_injective ℂ h.nonzero
      ((hl _ (f j).property).symm.trans (hg _ (f j).property))
  have hprod : (∏ j, ℓ (W.mkQ (f j))) = ∏ j, G (f j).val :=
    Finset.prod_congr rfl (fun j _ ↦ he j)
  change (∏ j, (f j).val) - (∏ j, ℓ (W.mkQ (f j))) • x^i ∈ maximal A ^ (i+1)
  rw [hprod]
  exact hp i hi (fun j ↦ (f j).val) (fun j ↦ (f j).property)

end Chain

/-- The scalar-tail lemma in terms of a single Hilbert coefficient. -/
theorem scalar_tail {H : HF} (ha : HasHilbert A H) (hd : 1 ≤ d) (hh : coeff H d = 1) :
    ∃ x, Chain A x d (lastDegree H) ∧
      (∀ i, d ≤ i → i ≤ lastDegree H → coeff H i = 1) ∧
      maximal A = Ideal.span {x} ⊔ transverse A x d ∧
      transverse A x d * maximal A ^ d = ⊥ ∧
      ∀ u ∈ transverse A x d, ∀ v ∈ maximal A ^ (d-1),
        ∃ c : ℂ, u*v = c • x^(lastDegree H) := by
  have he : d ≤ lastDegree H := by
    by_contra! hn
    unfold lastDegree at hn
    simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : H.length ≤ d)] at hh
  obtain ⟨x,hx⟩ := exists_chain hd he ((ha.2.2.2 _).trans hh) ha.2.1 ha.2.2.1
  exact ⟨x,hx,fun i hi hu ↦ (ha.2.2.2 _).symm.trans (hx.rank_one hi hu),
    hx.decompose,hx.annihilate,fun _ hu _ hv ↦ hx.mixed hu hv⟩

end HilbertModality.ScalarTail
