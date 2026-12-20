import HilbertModality.CubicRelation

/-! A one-dimensional cubic layer above all ternary quadrics. -/
noncomputable section
namespace HilbertModality.PlaneCubic
open Module

section
variable {H : HF}

def lin (H : HF) : Vec (embDim H) →ₗ[ℂ] Trunc H :=
  (Pi.basisFun ℂ _).constr ℂ (truncVar H)

theorem lin_basis (i : Fin (embDim H)) : lin H (basisVector i) = truncVar H i := by
  rw [lin, show basisVector i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm,
    Basis.constr_basis]

theorem lin_mem (x : Vec (embDim H)) : lin H x ∈ plusIdeal H := by
  rw [← expand x,map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [map_smul,lin_basis,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (truncVar_mem _ _)

theorem linear_move (G : Vec (embDim H) ≃ₗ[ℂ] Vec (embDim H)) :
    ∃ b : Trunc H →ₐ[ℂ] Trunc H, Ideal.map b (plusIdeal H) ≤ plusIdeal H ∧
      ∀ x, b (lin H x) = lin H (G x) := by
  obtain ⟨b,hb,hv⟩ := exists_trunc_hom (plusIdeal H) (plusIdeal_nilpotent H)
    (fun i ↦ lin H (G (basisVector i))) (fun _ ↦ lin_mem _)
  refine ⟨b,hb,fun x ↦ ?_⟩
  rw [← expand x]
  simp only [map_sum,map_smul,lin_basis,hv]

theorem ext {A : Type} [CommRing A] [Algebra ℂ A] {f g : Trunc H →ₐ[ℂ] A}
    (h : ∀ x, f (lin H x) = g (lin H x)) : f = g := by
  have hh : f.comp (proj H) = g.comp (proj H) := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (truncVar H i) = g (truncVar H i)
    rw [← lin_basis,h]
  apply AlgHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) x
  exact DFunLike.congr_fun hh p

end

section
variable {H : HF} {A : LocalModel}

theorem projection (f : Trunc H →ₐ[ℂ] A.carrier) (hs : Function.Surjective f)
    (hm : Ideal.map f (plusIdeal H) ≤ maximal A)
    (G : Vec (embDim H) ≃ₗ[ℂ] Vec (embDim H)) :
    ∃ g : Trunc H →ₐ[ℂ] A.carrier, Function.Surjective g ∧
      Ideal.map g (plusIdeal H) = maximal A ∧ ∀ x, g (lin H x) = f (lin H (G x)) := by
  obtain ⟨b,hb,hv⟩ := linear_move G
  obtain ⟨c,_,hw⟩ := linear_move G.symm
  have hi : b.comp c = AlgHom.id ℂ _ := by
    apply ext
    intro x
    rw [AlgHom.comp_apply,hw,hv,G.apply_symm_apply,AlgHom.id_apply]
  have h : Function.Surjective b := fun x ↦ ⟨c x,DFunLike.congr_fun hi x⟩
  have ht : Function.Surjective (f.comp b) := hs.comp h
  refine ⟨f.comp b,ht,?_,fun x ↦ congrArg f (hv x)⟩
  have le : Ideal.map (f.comp b) (plusIdeal H) ≤ maximal A := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun x hx ↦ Ideal.map_le_iff_le_comap.mp hm (hb (Ideal.mem_map_of_mem b hx))
  rw [← comap_maximal_trunc _ le,Ideal.map_comap_of_surjective _ ht]

theorem read_top (h : HasHilbert A (last 1)) :
    ∃ L : A.carrier →ₗ[ℂ] ℂ, ∀ x ∈ maximal A ^ 3, L x = 0 → x = 0 := by
  have hd : finrank ℂ (powerSpace A 3) = 1 := h.power_rank 3
  let e : powerSpace A 3 ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _
    (hd.trans (finrank_self ℂ).symm)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend e.toLinearMap
  refine ⟨L,fun x hx hv ↦ ?_⟩
  let w : powerSpace A 3 := ⟨x,hx⟩
  have hw : e w = 0 := (DFunLike.congr_fun hL w).symm.trans hv
  exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp hw)

end

section
variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

def tensor (v : Vec n →ₗ[ℂ] R) (l : R →ₗ[ℂ] ℂ) : Tensor n :=
  LinearMap.mk₂ ℂ (fun x y ↦ l.comp ((LinearMap.mul ℂ R (v x * v y)).comp v))
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [smul_mul_assoc])
    (by intros; ext; simp [mul_add,add_mul])
    (by intros; ext; simp [mul_smul_comm,smul_mul_assoc])

theorem tensor_apply (v : Vec n →ₗ[ℂ] R) (l : R →ₗ[ℂ] ℂ) (x y z) :
    tensor v l x y z = l (v x * v y * v z) := rfl

def symmetric (v : Vec n →ₗ[ℂ] R) (l : R →ₗ[ℂ] ℂ) : Sym n where
  T := tensor v l
  first := by intros; rw [tensor_apply,tensor_apply,mul_comm (v _) (v _)]
  last := by intros; rw [tensor_apply,tensor_apply,mul_right_comm]

theorem symmetric_diag (v : Vec n →ₗ[ℂ] R) (l : R →ₗ[ℂ] ℂ) (x) :
    (symmetric v l).T x x x = l (v x ^ 3) := by
  rw [symmetric,tensor_apply,pow_succ,pow_two]

/-- Polarization gives the span of the cubic powers without dividing
any coefficient in a family of cubics. -/
theorem polar (v : Vec n →ₗ[ℂ] R) (x y z : Vec n) :
    v x * v y * v z ∈ Submodule.span ℂ (Set.range fun t ↦ v t ^ 3) := by
  let P := Submodule.span ℂ (Set.range fun t ↦ v t ^ 3)
  have hc (t : Vec n) : v t ^ 3 ∈ P := Submodule.subset_span ⟨t,rfl⟩
  have he : (6:ℂ) • (v x * v y * v z) =
      v (x+y+z)^3-v (x+y)^3-v (y+z)^3-v (x+z)^3+v x^3+v y^3+v z^3 := by
    simp only [map_add,Algebra.smul_def,map_ofNat]
    ring
  have hh : (6:ℂ) • (v x * v y * v z) ∈ P := by
    rw [he]
    exact P.add_mem (P.add_mem (P.add_mem (P.sub_mem (P.sub_mem
      (P.sub_mem (hc _) (hc _)) (hc _)) (hc _)) (hc _)) (hc _)) (hc _)
  exact (P.smul_mem_iff (by norm_num : (6:ℂ) ≠ 0)).mp hh

open MvPolynomial

theorem cubes {H : HF} (hd : lastDegree H = 3) :
    power H 3 = Submodule.span ℂ (Set.range fun x ↦ lin H x ^ 3) := by
  apply le_antisymm _ (Submodule.span_le.mpr ?_)
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := top hd hz
    have hh := (mem_homogeneousSubmodule 3 p).mp hp
    rw [p.as_sum,map_sum]
    apply Submodule.sum_mem
    intro d hd'
    have hc : d.degree = 3 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hh (mem_support_iff.mp hd')
    obtain ⟨i,j,k,he⟩ := triple hc (MvPolynomial.coeff d p)
    rw [he,show C (MvPolynomial.coeff d p) * product i j k =
      MvPolynomial.coeff d p • product i j k from (Algebra.smul_def _ _).symm,map_smul]
    apply Submodule.smul_mem
    rw [product,map_mul,map_mul]
    simpa only [lin_basis] using polar (lin H) (basisVector i) (basisVector j) (basisVector k)
  · rintro _ ⟨x,rfl⟩
    exact Ideal.pow_mem_pow (lin_mem x) _

end

section
variable {R B κ : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]

def minor (v : κ → R) (c : κ → ℂ) (a : κ × κ) := c a.1 • v a.2 - c a.2 • v a.1

/-- All two-by-two minors give generators valid across the entire family,
including every vanishing pattern of individual coefficients. -/
theorem hyperplane (f : R →ₐ[ℂ] B) (L : B →ₗ[ℂ] ℂ) (v : κ → R)
    (hle : LinearMap.ker f.toLinearMap < Submodule.span ℂ (Set.range v))
    (hz : ∀ x ∈ Submodule.span ℂ (Set.range v), L (f x) = 0 → f x = 0) :
    RingHom.ker f = Ideal.span (Set.range (minor v fun i ↦ L (f (v i)))) := by
  let P := Submodule.span ℂ (Set.range v)
  have hv (i) : v i ∈ P := Submodule.subset_span ⟨i,rfl⟩
  let c := fun i ↦ L (f (v i))
  let J := Ideal.span (Set.range (minor v c))
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! h
    apply hle.not_ge
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz _ (hv i) (h i)
  obtain ⟨i,hi⟩ := hn
  apply le_antisymm _ (Ideal.span_le.mpr ?_)
  · let D : R →ₗ[ℂ] R := c i • LinearMap.id - (L.comp f.toLinearMap).smulRight (v i)
    have hD : P ≤ (J.restrictScalars ℂ).comap D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Ideal.subset_span (s := Set.range (minor v c)) ⟨(i,j),rfl⟩
    intro x hx
    have h : c i • x - L (f x) • v i ∈ J.restrictScalars ℂ := hD (hle.le hx)
    rw [show f x = 0 from hx,map_zero,zero_smul,sub_zero] at h
    exact ((J.restrictScalars ℂ).smul_mem_iff hi).mp h
  · rintro _ ⟨⟨j,k⟩,rfl⟩
    refine hz _ (P.sub_mem (P.smul_mem _ (hv k)) (P.smul_mem _ (hv j))) ?_
    simp only [minor,map_sub,map_smul,smul_eq_mul]
    ring
end

abbrev H1 := last 1
def cube (x : Vec 3) : Trunc H1 := lin H1 x ^ 3
def entries (i : Index) (u : ℂ) (x : Vec 3) := rep i u (Conics.coords x)
def rel (i : Index) (u : ℂ) := minor cube (entries i u)

theorem affine (i : Index) (u : ℂ) (a : Vec 3 × Vec 3) :
    rel i u a = rel i 0 a + u • (rel i 1 a - rel i 0 a) := by
  simp only [rel,minor,entries,line i u,add_smul,sub_smul,mul_smul,smul_sub]
  abel

theorem strict {A : LocalModel} (h : HasHilbert A H1) {g : Trunc H1 →ₐ[ℂ] A.carrier}
    (hg : Function.Surjective g) (hm : Ideal.map g (plusIdeal H1) = maximal A) :
    LinearMap.ker g.toLinearMap < Submodule.span ℂ (Set.range cube) := by
  rw [show Submodule.span ℂ (Set.range cube) = power H1 3 from
    (cubes (H := H1) rfl).symm]
  refine lt_of_le_of_ne (late3 h hg hm) ?_
  intro he
  have hk := kernel_rank h hg
  rw [he,p3,r3] at hk
  exact (by decide : H1.sum+10 ≠ 20) hk

set_option maxHeartbeats 600000 in
theorem one : ModalityAtMost [1,3,6,1] 1 := by
  apply Parametric.lines (H := H1) (fun i ↦ rel i 0) (fun i a ↦ rel i 1 a - rel i 0 a)
  intro A h
  obtain ⟨f,hs,_,hm⟩ := h.exists_trunc_projection
  obtain ⟨L,hL⟩ := read_top h
  let v : Vec 3 →ₗ[ℂ] A.carrier := f.toLinearMap.comp (lin H1)
  obtain ⟨i,u,G,hG⟩ := classify (symmetric v L)
  obtain ⟨g,hg,hm',he⟩ := projection f hs hm.le G
  have hs' : ∀ x ∈ Submodule.span ℂ (Set.range cube), L (g x) = 0 → g x = 0 := by
    rw [show Submodule.span ℂ (Set.range cube) = power H1 3 from
      (cubes (H := H1) rfl).symm]
    intro x hx
    apply hL
    have hy : g x ∈ (power H1 3).map g.toLinearMap := ⟨x,hx,rfl⟩
    rw [pow_image hg hm'] at hy
    exact hy
  have hr : (fun x ↦ L (g (cube x))) = entries i u := by
    funext x
    rw [cube,map_pow,he]
    exact (symmetric_diag v L (G x)).symm.trans (hG x)
  have hk := hyperplane g L cube (strict h hg hm') hs'
  rw [hr] at hk
  refine ⟨i,u,?_⟩
  rw [← (funext (affine i u))]
  change Nonempty (A.carrier ≃ₐ[ℂ] (Trunc H1 ⧸ Ideal.span
    (Set.range (minor cube (entries i u)))))
  rw [← hk]
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective hg).symm⟩
end HilbertModality.PlaneCubic
