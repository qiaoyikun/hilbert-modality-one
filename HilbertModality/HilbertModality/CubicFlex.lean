import HilbertModality.ParametricIdeals

/-! Triple contact for arbitrary plane cubics via the Hessian and the height theorem. -/
noncomputable section
namespace HilbertModality.PlaneCubic
open Module

section
open MvPolynomial
variable {n m : ℕ}

def cut (n k : ℕ) : Poly n →ₐ[ℂ] Poly n :=
  aeval (fun i : Fin n ↦ if i.val < k then 0 else MvPolynomial.X i)

theorem cut_X (k : ℕ) (i : Fin n) :
    cut n k (MvPolynomial.X i) = if i.val < k then 0 else MvPolynomial.X i := aeval_X _ _

theorem cut_step (hk : m < n) : RingHom.ker (cut n m) < RingHom.ker (cut n (m+1)) := by
  have hc : (cut n (m+1)).comp (cut n m) = cut n (m+1) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,cut_X]
    split
    · rw [map_zero,if_pos (by omega)]
    · rw [cut_X]
  constructor
  · intro p hp
    change cut n m p = 0 at hp
    change cut n (m+1) p = 0
    exact (DFunLike.congr_fun hc p).symm.trans (by rw [AlgHom.comp_apply,hp,map_zero])
  intro h
  have h1 : MvPolynomial.X ⟨m,hk⟩ ∈ RingHom.ker (cut n (m+1)) := by
    rw [RingHom.mem_ker,cut_X,if_pos (by simp)]
  have hv : MvPolynomial.X ⟨m,hk⟩ ∈ RingHom.ker (cut n m) := h h1
  rw [RingHom.mem_ker,cut_X,if_neg (by simp)] at hv
  exact X_ne_zero _ hv

theorem origin (n : ℕ) :
    (n : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval (0 : Vec n))).height := by
  letI hkP (k : ℕ) : (RingHom.ker (cut n k)).IsPrime := RingHom.ker_isPrime _
  have h (k : ℕ) (hk : k ≤ n) : (k : ℕ∞) ≤ (RingHom.ker (cut n k)).primeHeight := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_right (ih (by omega)) _).trans
        (Ideal.primeHeight_add_one_le_of_lt (cut_step hk))
  have he : (cut n n).toRingHom = C.comp (MvPolynomial.eval (0 : Vec n)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change cut n n (C a) = _
      simp [cut]
    intro i
    change cut n n (MvPolynomial.X i) = _
    simp [cut_X,i.isLt]
  refine (h n le_rfl).trans ?_
  rw [← Ideal.height_eq_primeHeight]
  apply Ideal.height_mono
  intro p hp
  have hz : (cut n n).toRingHom p = 0 := hp
  rw [he,RingHom.comp_apply] at hz
  change MvPolynomial.eval (0 : Vec n) p = 0
  simpa using congrArg (MvPolynomial.eval (0 : Vec n)) hz

/-- Fewer than n equations through the origin cannot isolate the origin over ℂ. -/
theorem point (p : Fin m → Poly n) (hm : m < n)
    (hz : ∀ i, MvPolynomial.eval (0 : Vec n) (p i) = 0) :
    ∃ v : Vec n, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (p i) = 0 := by
  by_contra! h
  let I := Ideal.span (Set.range p)
  let M := RingHom.ker (MvPolynomial.eval (0 : Vec n))
  have ht : I ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have hv : zeroLocus I ⊆ {0} := by
    intro x hx
    by_contra he
    obtain ⟨i,hi⟩ := h x he
    exact hi (mem_zeroLocus_iff.mp hx (p i) (Ideal.subset_span ⟨i,rfl⟩))
  have hp : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical]
    apply le_trans _ (vanishingIdeal_anti_mono hv)
    exact fun z h ↦ (mem_vanishingIdeal_singleton_iff _ z).mpr h
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨RingHom.ker_isPrime _,ht⟩,?_⟩
    intro J hj _
    exact hp.trans ((Ideal.radical_mono hj.2).trans_eq hj.1.radical)
  have hcard : Cardinal.mk (Set.range p) ≤ m :=
    Cardinal.mk_range_le.trans (by simp)
  have hh : I.spanRank.toENat ≤ (m : ℕ∞) := by
    simpa using Cardinal.toENat.monotone'
      ((Submodule.spanRank_span_le_card (R := Poly n) _).trans hcard)
  exact hm.not_ge (ENat.coe_le_coe.mp ((origin n).trans
    ((I.height_le_spanRank_toENat_of_mem_minimal_primes M hmin).trans hh)))

theorem two {F G : Vec 3 → ℂ} (hF : PolyOn id F) (hG : PolyOn id G)
    (hf : F 0 = 0) (hg : G 0 = 0) : ∃ x, x ≠ 0 ∧ F x = 0 ∧ G x = 0 := by
  obtain ⟨p,hp⟩ := hF
  obtain ⟨q,hq⟩ := hG
  obtain ⟨v,hv,h⟩ := point ![p,q] (by decide) (by
    intro i;fin_cases i
    · exact (hp 0).symm.trans hf
    exact (hq 0).symm.trans hg)
  exact ⟨v,hv,(hp v).trans (h 0),(hq v).trans (h 1)⟩

end

abbrev Tensor (n : ℕ) :=
  Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] ℂ

structure Sym (n : ℕ) where
  T : Tensor n
  first (x y z) : T x y z = T y x z
  last (x y z) : T x y z = T x z y

section
variable {n : ℕ}

theorem expand (w : Vec n) : ∑ j, w j • basisVector j = w := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
    (Pi.basisFun ℂ (Fin n)).sum_repr w

theorem polynomial {Ω ι : Type} {c : Ω → ι → ℂ} {x y z : Ω → Vec n}
    (T : Tensor n) (hx : ∀ i, PolyOn c (fun t ↦ x t i))
    (hy : ∀ i, PolyOn c (fun t ↦ y t i)) (hz : ∀ i, PolyOn c (fun t ↦ z t i)) :
    PolyOn c (fun t ↦ T (x t) (y t) (z t)) := by
  have e (t : Ω) : T (x t) (y t) (z t) =
      ∑ i, x t i * ∑ j, y t j * ∑ k, z t k *
        T (basisVector i) (basisVector j) (basisVector k) := by
    conv_lhs => rw [← expand (x t)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (x t i * ·) ?_
    conv_lhs => rw [← expand (y t)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (y t j * ·) ?_
    conv_lhs => rw [← expand (z t)]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp_rw [e]
  apply PolyOn.sum
  intro i
  refine (hx i).mul ?_
  apply PolyOn.sum
  intro j
  refine (hy j).mul ?_
  apply PolyOn.sum
  intro k
  exact (hz k).mul (.const _ _)

def hessian (S : Sym n) (x : Vec n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ S.T x (basisVector j) (basisVector i)

theorem hessian_apply (S : Sym n) (x y : Vec n) (i : Fin n) :
    (hessian S x).mulVec y i = S.T x y (basisVector i) := by
  conv_rhs => rw [← expand y]
  simp only [hessian, Matrix.mulVec,dotProduct,Matrix.of_apply,map_sum,LinearMap.sum_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end

/-- Choose a nonzero point on both the plane cubic and its Hessian. -/
theorem common (S : Sym 3) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ S.T x x x = 0 ∧ ∀ z, S.T x y z = 0 := by
  have h : PolyOn id (fun x ↦ (hessian S x).det) := by
    apply PolyOn.det
    intro i j
    exact polynomial (x := id) (y := fun _ ↦ basisVector j) (z := fun _ ↦ basisVector i)
      S.T (PolyOn.coord id) (fun _ ↦ .const _ _) (fun _ ↦ .const _ _)
  obtain ⟨x,hx,hF,hG⟩ := two (polynomial (x := id) (y := id) (z := id)
    S.T (PolyOn.coord id) (PolyOn.coord id) (PolyOn.coord id)) h (by simp) (by
      have hz : hessian S 0 = 0 := by ext; simp [hessian]
      rw [hz,Matrix.det_zero]; infer_instance)
  obtain ⟨y,hy,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hG
  refine ⟨x,y,hx,hy,hF,fun z ↦ ?_⟩
  rw [← expand z,map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul,← hessian_apply,he,Pi.zero_apply,smul_zero]

/-- A flag with triple contact, allowing a line component. If the
Hessian kernel only gives the point itself, the point is singular. -/
theorem flex (S : Sym 3) : ∃ x y, LinearIndependent ℂ ![y,x] ∧
    S.T x x x = 0 ∧ S.T x x y = 0 ∧ S.T x y y = 0 := by
  obtain ⟨x,y,hx,hy,hF,h⟩ := common S
  by_cases hi : ∀ a : ℂ, a • x ≠ y
  · exact ⟨x,y,linearIndependent_fin2.mpr ⟨hx,hi⟩,hF,(S.last x x y).trans (h x),h y⟩
  push_neg at hi
  obtain ⟨a,rfl⟩ := hi
  have ha : a ≠ 0 := fun he ↦ hy (by rw [he,zero_smul])
  have hs (z) : S.T x x z = 0 := by
    simpa [LinearMap.smul_apply,ha] using h z
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨z,hz,hzi,hq⟩ := two (PolyOn.coord id i)
    (polynomial (x := fun _ ↦ x) (y := id) (z := id)
      S.T (fun _ ↦ .const _ _) (PolyOn.coord id) (PolyOn.coord id)) rfl (by simp)
  refine ⟨x,z,linearIndependent_fin2.mpr ⟨hx,?_⟩,hF,hs z,hq⟩
  change ∀ b : ℂ, b • x ≠ z
  rintro b rfl
  have hb : b = 0 := (mul_eq_zero.mp (show b * x i = 0 from hzi)).resolve_right hi
  exact hz (by rw [hb,zero_smul])

open Conics

theorem complete {p q : Vec 3} (he : LinearIndependent ℂ ![q,p]) :
    ∃ (r : Vec 3) (g : V ≃ₗ[ℂ] Vec 3), ∀ x y z : ℂ, g (x,y,z) = x • p + y • q + z • r := by
  obtain ⟨r,hr⟩ := (Submodule.span ℂ (Set.range ![q,p])).exists_of_finrank_lt
    (by rw [finrank_span_eq_card he]; simp [Vec])
  have hi : LinearIndependent ℂ ![r,q,p] :=
    linearIndependent_fin_cons.mpr ⟨he,by simpa using hr 1 one_ne_zero⟩
  have h : LinearIndependent ℂ ![p,q,r] := by
    have hrev : ![p,q,r] = ![r,q,p] ∘ Fin.revPerm := by funext i;fin_cases i <;> rfl
    rw [hrev]
    exact hi.comp _ Fin.revPerm.injective
  let b := basisOfLinearIndependentOfCardEqFinrank h (by simp [Vec])
  refine ⟨r,coords.symm.trans b.equivFun.symm,fun x y z ↦ ?_⟩
  have hc : (coords.symm (x,y,z) 0,coords.symm (x,y,z) 1,coords.symm (x,y,z) 2) =
      (x,y,z) := coords.apply_symm_apply _
  simp only [Prod.mk.injEq] at hc
  simp only [LinearEquiv.trans_apply,Basis.equivFun_symm_apply,Fin.sum_univ_succ,b,
    coe_basisOfLinearIndependentOfCardEqFinrank,Matrix.cons_val_zero,Matrix.cons_val_succ,
    hc.1,show coords.symm (x,y,z) (Fin.succ 0) = y from hc.2.1,
    show coords.symm (x,y,z) (Fin.succ (Fin.succ 0)) = z from hc.2.2,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]

def cubic (a b c d e f g : ℂ) (v : V) :=
  let (x,y,z) := v
  a*x^2*z + b*x*y*z + c*x*z^2 + d*y^3 + e*y^2*z + f*y*z^2 + g*z^3

set_option maxHeartbeats 600000 in
theorem shape (S : Sym 3) :
    ∃ (G : V ≃ₗ[ℂ] Vec 3) (a b c d e f g : ℂ),
      ∀ v, S.T (G v) (G v) (G v) = cubic a b c d e f g v := by
  obtain ⟨p,q,h,h1,h2,h3⟩ := flex S
  obtain ⟨r,G,hG⟩ := complete h
  refine ⟨G,3*S.T p p r,6*S.T p q r,3*S.T p r r,S.T q q q,3*S.T q q r,3*S.T q r r,
    S.T r r r,?_⟩
  rintro ⟨x,y,z⟩
  rw [hG]
  simp only [cubic,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,S.last p q p,S.last p r p,S.last p r q,S.first q p p,
    S.first q p q,S.first q p r,S.last q q p,S.last q r p,
    S.last q r q,S.first r p p,S.first r p q,S.first r p r,
    S.first r q p,S.first r q q,S.first r q r,S.last r r p,
    S.last r r q,h1,h2,h3]
  ring
end HilbertModality.PlaneCubic
