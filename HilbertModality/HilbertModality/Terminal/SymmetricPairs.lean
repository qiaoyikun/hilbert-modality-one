import HilbertModality.LawComparison
import HilbertModality.OneOutput
import HilbertModality.QuadraticLaws
import HilbertModality.Terminal.Classes
import HilbertModality.Terminal.Congruence
import HilbertModality.Terminal.Duality

section Masks

/-!
# Organizing diagonal quadratic forms by rank

The companion's normal forms use Boolean masks. A permutation takes every mask
to an initial segment, so only the size of the support is needed.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

variable {m : ℕ}

def firstMask (m r : ℕ) : Fin m → Bool := fun i ↦ decide (i.val < r)

theorem permute_mask (w : Fin m → Bool) :
    ∃ (r : Fin (m+1)) (σ : Equiv.Perm (Fin m)), ∀ i, w (σ i) = firstMask m r i := by
  classical
  let P := fun i ↦ w i = true
  let r := Fintype.card {i // P i}
  have hr : r ≤ m := (Fintype.card_subtype_le P).trans_eq (Fintype.card_fin m)
  let Q := fun i : Fin m ↦ i.val < r
  let f : {i // Q i} ≃ Fin r :=
    ⟨fun i ↦ ⟨i.val, i.property⟩, fun j ↦ ⟨j.castLE hr, j.isLt⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : {i // Q i} ≃ {i // P i} := f.trans (Fintype.equivFin _).symm
  refine ⟨⟨r, Nat.lt_succ_of_le hr⟩, e.extendSubtype, fun i ↦ ?_⟩
  change w (e.extendSubtype i) = decide (Q i)
  by_cases hi : Q i
  · rw [decide_eq_true hi]
    exact e.extendSubtype_mem i hi
  rw [decide_eq_false hi, e.extendSubtype_apply_of_not_mem i hi]
  exact Bool.eq_false_iff.mpr (e.toCompl ⟨i, hi⟩).property

theorem permute_form (w : Fin m → Bool) :
    ∃ (r : Fin (m+1)) (g : Vec m ≃ₗ[ℂ] Vec m),
      ∀ v, OneOutput.form w (g v) = OneOutput.form (firstMask m r) v := by
  obtain ⟨r, σ, hσ⟩ := permute_mask w
  refine ⟨r, LinearEquiv.funCongrLeft ℂ ℂ σ.symm, fun v ↦ ?_⟩
  simp only [OneOutput.form, QuadraticMap.weightedSumSquares_apply]
  symm
  apply Fintype.sum_equiv σ
  intro i
  change _ = (if w (σ i) then (1 : ℂ) else 0) • (v (σ.symm (σ i)) * v (σ.symm (σ i)))
  rw [hσ, σ.symm_apply_apply]

/-- The support rank is allowed to be zero. -/
theorem diagonal_by_rank {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : QuadraticForm ℂ V) (h : Module.finrank ℂ V = m) :
    ∃ (r : Fin (m+1)) (g : Vec m ≃ₗ[ℂ] V),
      ∀ v, Q (g v) = OneOutput.form (firstMask m r) v := by
  obtain ⟨w, f, hf⟩ := OneOutput.diagonalize Q h
  obtain ⟨r, g, hg⟩ := permute_form w
  exact ⟨r, g.trans f, fun v ↦ (hf (g v)).trans (hg v)⟩

/-- The diagonal bilinear form with the first r coefficients equal to one. -/
def dotForm (m r : ℕ) : Vec m →ₗ[ℂ] Vec m →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v ↦ ∑ i : Fin m, if i.val < r then u i * v i else 0)
    (by intros; simp only [Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; split <;> simp)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; split <;> simp)
    (by intros; simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; split <;> simp)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; split <;> simp [mul_left_comm])

theorem dotForm_apply (r : ℕ) (u v : Vec m) :
    dotForm m r u v = ∑ i, if i.val < r then u i * v i else 0 := rfl

theorem dotForm_sq (r : ℕ) (u : Vec m) :
    dotForm m r u u = OneOutput.form (firstMask m r) u := by
  rw [dotForm_apply, OneOutput.form, QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [firstMask, ite_smul]

theorem dotForm_symm (r : ℕ) (u v : Vec m) :
    dotForm m r u v = dotForm m r v u := by
  simp only [dotForm_apply, mul_comm]

theorem dotForm_basis (r : ℕ) (u : Vec m) (i : Fin m) :
    dotForm m r u (basisVector i) = if i.val < r then u i else 0 := by
  rw [dotForm_apply, Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hji
    simp [basisVector, Pi.single_apply, hji]
  · simp

end TerminalGeometry

end

end Masks

section Quadrics

/-!
# Quadrics and ranks

A symmetric product of vectors is the product of their linear evaluation
forms on the dual space. The coefficient of a mixed monomial is extracted
by polarizing at the two corresponding coordinate vectors.
-/

noncomputable section
open HilbertModality Module QuadraticMap
namespace TerminalGeometry.SymSq

variable {n r p : ℕ}

def evalProduct (n : ℕ) : Product n (QuadraticForm ℂ (Vec n)) :=
  LinearMap.mk₂ ℂ (fun x y ↦ linMulLin (dual n x) (dual n y))
    (by intros; simp only [map_add, add_linMulLin])
    (by intros; apply QuadraticMap.ext; intro v; simp [mul_assoc])
    (by intros; simp only [map_add, linMulLin_add])
    (by intros; apply QuadraticMap.ext; intro v; simp [mul_left_comm])

def quad (n : ℕ) : Space n →ₗ[ℂ] QuadraticForm ℂ (Vec n) :=
  lift (evalProduct n) fun _ _ ↦ QuadraticMap.ext fun _ ↦ mul_comm _ _

theorem quad_mul (x y v : Vec n) : quad n (mul n x y) v = dual n x v * dual n y v := by
  rw [quad, lift_mul]
  rfl

theorem quad_basis (i j : Fin n) (v : Vec n) : quad n (basis n s(i,j)) v = v i * v j := by
  rw [← mul_basis, quad_mul, dual_basis, dual_basis]

def evaluateAt (v : Vec n) : QuadraticForm ℂ (Vec n) →ₗ[ℂ] ℂ :=
  ⟨⟨fun Q ↦ Q v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem quad_act (g : Vec n ≃ₗ[ℂ] Vec n) (z : Space n) (v : Vec n) :
    quad n (act g z) v = quad n z (transpose g v) := by
  have he : ((evaluateAt v).comp (quad n)).comp (act g).toLinearMap =
      (evaluateAt (transpose g v)).comp (quad n) := by
    apply hom_ext
    intro x y
    change quad n (act g (mul n x y)) v = quad n (mul n x y) (transpose g v)
    rw [act_mul, quad_mul, quad_mul, dual_symm (g x), dual_symm (g y),
      dual_symm x, dual_symm y, dual_transpose, dual_transpose]
  exact DFunLike.congr_fun he z

private theorem mixed_entry (i j : Fin n) (h : i ≠ j) (z : Space n) :
    quad n z (basisVector i + basisVector j) - quad n z (basisVector i) -
      quad n z (basisVector j) = z s(i,j) := by
  let E := fun v : Vec n ↦ (evaluateAt v).comp (quad n)
  have he : E (basisVector i + basisVector j) - E (basisVector i) - E (basisVector j) =
      LinearMap.proj s(i,j) := by
    refine (basis n).ext fun a ↦ Sym2.inductionOn a fun k l ↦ ?_
    change quad n (basis n s(k,l)) (basisVector i + basisVector j) -
      quad n (basis n s(k,l)) (basisVector i) - quad n (basis n s(k,l)) (basisVector j) =
        basis n s(k,l) s(i,j)
    simp only [quad_basis]
    simp only [Pi.add_apply, basisVector, basis, Pi.basisFun_apply,
      Pi.single_apply, Sym2.eq_iff]
    split_ifs <;> first | omega | norm_num
  exact DFunLike.congr_fun he z

private theorem pure_entry (i : Fin n) (z : Space n) :
    quad n z (basisVector i) = z s(i,i) := by
  have he : (evaluateAt (basisVector i)).comp (quad n) = LinearMap.proj s(i,i) := by
    refine (basis n).ext fun a ↦ Sym2.inductionOn a fun k l ↦ ?_
    change quad n (basis n s(k,l)) (basisVector i) = basis n s(k,l) s(i,i)
    simp only [quad_basis]
    simp only [basisVector, basis, Pi.basisFun_apply, Pi.single_apply, Sym2.eq_iff]
    split_ifs <;> first | omega | norm_num
  exact DFunLike.congr_fun he z

theorem quad_injective (n : ℕ) : Function.Injective (quad n) := by
  intro z w h
  funext a
  refine Sym2.inductionOn a fun i j ↦ ?_
  by_cases e : i = j
  · subst j
    rw [← pure_entry i z, h, pure_entry]
  rw [← mixed_entry i j e z, h, mixed_entry i j e]

/-- Sum of the first r squares. -/
def diagonal (n r : ℕ) : Space n :=
  ∑ i : Fin n, if i.val < r then mul n (basisVector i) (basisVector i) else 0

theorem quad_diagonal (r : ℕ) (v : Vec n) :
    quad n (diagonal n r) v = dotForm n r v v := by
  change evaluateAt v (quad n (diagonal n r)) = _
  rw [diagonal, map_sum, map_sum, dotForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rw [mul_basis]
    exact quad_basis i i v
  · simp

theorem diagonal_coord (r : ℕ) (i : Fin n) :
    diagonal n r s(i,i) = if i.val < r then 1 else 0 := by
  rw [← pure_entry i (diagonal n r), quad_diagonal, dotForm_basis]
  simp [basisVector]

theorem diagonal_ne_zero (hr : 0 < r) (hn : 0 < n) : diagonal n r ≠ 0 := by
  intro he
  have h := diagonal_coord r (⟨0, hn⟩ : Fin n)
  simp [he, hr] at h

theorem normal {z : Space n} (hz : z ≠ 0) :
    ∃ (r : Fin n) (g : Vec n ≃ₗ[ℂ] Vec n), act g z = diagonal n (r.val+1) := by
  obtain ⟨r, g, hg⟩ := diagonal_by_rank (quad n z) (show finrank ℂ (Vec n) = n by simp [Vec])
  have he : act (transpose g) z = diagonal n r := by
    apply quad_injective
    apply QuadraticMap.ext
    intro v
    rw [quad_act, transpose_transpose, hg, quad_diagonal, dotForm_sq]
  have hr : 0 < r.val := by
    by_contra! h
    have hh : diagonal n r = 0 := by simp [diagonal, Nat.eq_zero_of_le_zero h]
    exact hz ((act (transpose g)).injective (he.trans (hh.trans (map_zero _).symm)))
  exact ⟨⟨r.val - 1, by omega⟩, transpose g, by simpa [Nat.sub_add_cancel hr] using he⟩

theorem kernel_dot {x : Vec n} :
    x ∈ LinearMap.ker (dotForm n r) ↔ ∀ i : Fin n, i.val < r → x i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx i hi
    have he := DFunLike.congr_fun hx (basisVector i)
    rwa [dotForm_basis, if_pos hi, LinearMap.zero_apply] at he
  intro h
  refine LinearMap.ext fun y ↦ ?_
  rw [dotForm_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    rw [h i hi, zero_mul]
  · rfl

theorem strict_kernel (h : p < r) (hr : r ≤ n) :
    finrank ℂ (LinearMap.ker (dotForm n r)) < finrank ℂ (LinearMap.ker (dotForm n p)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge
  · exact fun _ hx ↦ kernel_dot.mpr fun i hi ↦ kernel_dot.mp hx i (hi.trans h)
  intro he
  let i : Fin n := ⟨p, h.trans_le hr⟩
  have hi : basisVector i ∈ LinearMap.ker (dotForm n p) := by
    apply kernel_dot.mpr
    intro j hj
    have hji : j ≠ i := ne_of_lt (show j < i from hj)
    simp [basisVector, Pi.single_apply, hji]
  have hz := kernel_dot.mp (he hi) i h
  simp [basisVector] at hz

/-- A change of variables cannot lower the rank of a relation by isomorphism. -/
theorem diagonal_rank_le (g : Vec n ≃ₗ[ℂ] Vec n) (hr : r ≤ n)
    (h : act g (diagonal n r) ∈ ℂ ∙ diagonal n p) : r ≤ p := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  let f := transpose g
  let B := (dotForm n r).compl₁₂ f.toLinearMap f.toLinearMap
  have he : B = c • dotForm n p := by
    have hz : LinearMap.BilinMap.toQuadraticMap B =
        LinearMap.BilinMap.toQuadraticMap (c • dotForm n p) := by
      apply QuadraticMap.ext
      intro v
      have hh := congrArg (fun z ↦ quad n z v) hc
      simp only [map_smul, QuadraticMap.smul_apply, quad_diagonal, quad_act] at hh
      exact hh.symm
    have hu : ∀ x y, B x y = B y x := fun x y ↦ dotForm_symm r (f x) (f y)
    have hv : ∀ x y, (c • dotForm n p) x y = (c • dotForm n p) y x := by
      intro x y
      simp only [LinearMap.smul_apply, dotForm_symm p x y]
    exact (associated_left_inverse ℂ hu).symm.trans
      ((congrArg (associatedHom ℂ) hz).trans (associated_left_inverse ℂ hv))
  have hk : (LinearMap.ker (dotForm n p)).map f.toLinearMap ≤ LinearMap.ker (dotForm n r) := by
    rintro _ ⟨x, hx, rfl⟩
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := f.surjective y
    change B x y = 0
    rw [he, LinearMap.smul_apply, LinearMap.mem_ker.mp hx, smul_zero, LinearMap.zero_apply]
  have hl := Submodule.finrank_mono hk
  rw [f.finrank_map_eq] at hl
  exact le_of_not_gt fun hp ↦ (not_le_of_gt (strict_kernel hp hr)) hl

end TerminalGeometry.SymSq

end

end Quadrics

section QuadraticLocus

/-!
# Laws with cube-zero radical

The change-of-basis problem reduces to the action of the symmetric square on
the kernel of the multiplication map. Changes of generators by elements of
the radical square are allowed throughout.
-/

noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

abbrev Projection (n q : ℕ) := Space n →ₗ[ℂ] Vec q
variable {n q : ℕ} {A B : Projection n q}

def entries (A : Projection n q) : Index n q → ℂ := fun x ↦ A (basis n x.1) x.2

/-- Linear maps out of the symmetric square are determined by their values on squares. -/
theorem squares_ext {M : Type} [AddCommGroup M] [Module ℂ M]
    {A B : Space n →ₗ[ℂ] M} (he : ∀ x, A (mul n x x) = B (mul n x x)) : A = B := by
  apply hom_ext
  intro x y
  have h := he (x+y)
  simp only [map_add,LinearMap.add_apply,mul_symm y x,he] at h
  have hd : (2 : ℂ) • A (mul n x y) = (2 : ℂ) • B (mul n x y) := by
    rw [two_smul,two_smul]
    linear_combination (norm := abel) h
  exact (smul_right_injective M (two_ne_zero : (2 : ℂ) ≠ 0)) hd

theorem good (h : Function.Surjective A) : entries A ∈ Quad.good n q := by
  change Submodule.span ℂ (Set.range (A ∘ basis n)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr h]

def law (A : Projection n q) : Law (n+q) := Quad.law (entries A)

theorem law_apply (A : Projection n q) (x y : Vec (n+q)) :
    law A x y = right n q (A (mul n (front n q x) (front n q y))) := by
  have he : pairing (entries A) = (mul n).compr₂ A := by
    apply product_ext
    intro i j
    rw [pairing_basis, LinearMap.compr₂_apply, mul_basis]
    rfl
  rw [law, Quad.law_apply, he]
  rfl

theorem mem (hn : 0 < n) (hq : 0 < q) (h : Function.Surjective A) :
    law A ∈ X [1,n,q] := Quad.law_mem hn hq (good h)

theorem surj_of_mem (h : law A ∈ X [1,n,q]) : Function.Surjective A := by
  have hh : finrank ℂ (powerFromOne (law A) 1) = q := h.2.2.2.2 1 (by change 1 ≤ 2; decide)
  have hs : powerFromOne (law A) 1 ≤ (LinearMap.range A).map (right n q) := by
    rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, _, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (law_apply A x y).symm⟩
  have hl := (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)
  rw [hh] at hl
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by simpa [Vec] using hl)

/-- Every product with the given Hilbert function arises this way. -/
theorem exists_projection {b : Law (n+q)} (hb : b ∈ X [1,n,q]) :
    ∃ A : Projection n q, Function.Surjective A ∧ b ∈ lawOrbit (law A) := by
  let F := fun (A : Projection n q) (v : Vec n) ↦ A (mul n v v)
  have h1 : finrank ℂ (powerFromOne b 1) = q := hb.2.2.2.2 1 (by change 1 ≤ 2; decide)
  obtain ⟨A, f, hf⟩ := square_table_of_cube_zero F hb.2.1 hb.2.2.2.1
    (h1.trans (by simp [Vec])) (by simp [Vec, radicalDim]) (by
      intro Q
      let T := QuadraticMap.associatedHom ℂ Q
      have hT : ∀ x y, T x y = T y x := QuadraticMap.associated_isSymm ℂ Q
      refine ⟨lift T hT, LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun v ↦ ?_⟩
      exact (QuadraticMap.associated_eq_self_apply ℂ Q v).symm.trans
        (lift_mul T hT v v).symm)
  have hs : ∀ x y, law A x y = law A y x :=
    fun x y ↦ by rw [law_apply, law_apply, mul_symm]
  let e := (LinearEquiv.prodComm ℂ (Vec q) (Vec n)).trans (Quad.split n q).symm
  have he (v : Vec q × Vec n) : law A (e v) (e v) = e (F A v.2, 0) := by
    rw [law_apply]
    have hu : front n q (e v) = v.2 := by
      change (Quad.split n q ((Quad.split n q).symm (v.2, v.1))).1 = _
      rw [LinearEquiv.apply_symm_apply]
    rw [hu]
    rfl
  have ho := orbit_of_square_table (fun v : Vec q × Vec n ↦ (F A v.2, 0)) hs hb.2.1
    ⟨e, he⟩ ⟨f, hf⟩
  exact ⟨A, surj_of_mem (lawOrbit_subset_X hb (lawOrbit_symm ho)), ho⟩

/-- Two surjections with the same kernel differ by an output isomorphism. -/
theorem change_output (ha : Function.Surjective A) (hb : Function.Surjective B)
    (he : LinearMap.ker A = LinearMap.ker B) :
    ∃ g : Vec q ≃ₗ[ℂ] Vec q, ∀ v, g (A v) = B v := by
  obtain ⟨f, hf⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  have h (v) : B (f (A v)) = B v := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, ← he, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hf (A v))
  have hs : Function.Surjective (B.comp f) := by
    intro w
    obtain ⟨v, rfl⟩ := hb w
    exact ⟨A v, h v⟩
  exact ⟨LinearEquiv.ofBijective (B.comp f) ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩, h⟩

theorem orbit_of_ker (ha : Function.Surjective A) (hb : Function.Surjective B)
    (g : Vec n ≃ₗ[ℂ] Vec n) (he : ∀ z, A z = 0 ↔ B (act g z) = 0) :
    law B ∈ lawOrbit (law A) := by
  have hk : LinearMap.ker A = LinearMap.ker (B.comp (act g).toLinearMap) :=
    SetLike.ext fun x ↦ he x
  obtain ⟨f, hf⟩ := change_output (B := B.comp (act g).toLinearMap) ha
    (hb.comp (act g).surjective) hk
  let e := ((Quad.split n q).trans (g.prodCongr f)).trans (Quad.split n q).symm
  have hr (v) : e (right n q v) = right n q (f v) := by
    change (Quad.split n q).symm ((g.prodCongr f)
      (Quad.split n q ((Quad.split n q).symm (0, v)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply, map_zero]
    rfl
  have hl (v) : front n q (e v) = g (front n q v) := by
    change (Quad.split n q ((Quad.split n q).symm
      ((g.prodCongr f) (Quad.split n q v)))).1 = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨e, fun x y ↦ ?_⟩
  rw [law_apply, law_apply, hr, hf, LinearMap.comp_apply, LinearEquiv.coe_coe, act_mul, hl, hl]

theorem ker_of_orbit (ha : Function.Surjective A) (h : law B ∈ lawOrbit (law A)) :
    ∃ g : Vec n ≃ₗ[ℂ] Vec n, ∀ z, A z = 0 ↔ B (act g z) = 0 := by
  obtain ⟨e, he⟩ := h
  let L := (front n q).comp (e.toLinearMap.comp (left n q))
  have hh : e.toLinearMap.comp ((right n q).comp A) =
      (right n q).comp (B.comp (symMap L)) := by
    apply hom_ext
    intro x y
    have hv := he (left n q x) (left n q y)
    rw [law_apply, front_left, front_left, law_apply] at hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, symMap_mul]
    exact hv
  have hr (x) : front n q (e (right n q x)) = 0 := by
    obtain ⟨z, rfl⟩ := ha x
    change front n q ((e.toLinearMap.comp ((right n q).comp A)) z) = _
    rw [hh, LinearMap.comp_apply, front_right]
  have hs : Function.Surjective L := by
    intro u
    obtain ⟨x, hx⟩ := e.surjective (left n q u)
    have ht := congrArg (fun v ↦ front n q (e v)) (decompose n q x)
    simp only [map_add, hr, add_zero, hx, front_left] at ht
    exact ⟨front n q x, ht⟩
  let g := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨g, fun z ↦ ?_⟩
  have hz : e (right n q (A z)) = right n q (B (act g z)) := DFunLike.congr_fun hh z
  rw [← map_eq_zero_iff (right n q) (right_injective _ _) (x := A z),
    ← e.map_eq_zero_iff, hz, map_eq_zero_iff _ (right_injective _ _)]

end TerminalGeometry.SymSq

end

end QuadraticLocus

section QuadraticPairing

/-!
# The canonical pairing on the symmetric square

With dual coordinates on the second factor, evaluation at a square
determines the whole pairing. In particular no choice of a scalar
product on the space of quadratic monomials enters the construction.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.SymSq

variable {n : ℕ}

def polarRow (z : Space n) : Dual ℂ (Space n) :=
  lift (QuadraticMap.associatedHom ℂ (quad n z)) (QuadraticMap.associated_isSymm ℂ _)

theorem polarRow_square (z : Space n) (x : Vec n) :
    polarRow z (mul n x x) = quad n z x :=
  (lift_mul _ _ _ _).trans (QuadraticMap.associated_eq_self_apply ℂ _ _)

def pairingMap (n : ℕ) : Space n →ₗ[ℂ] Dual ℂ (Space n) where
  toFun := polarRow
  map_add' z w := by
    apply squares_ext
    intro x
    simp [polarRow_square]
  map_smul' c z := by
    apply squares_ext
    intro x
    simp [polarRow_square]

theorem pairingMap_injective (n : ℕ) : Function.Injective (pairingMap n) := by
  intro z w h
  apply quad_injective
  apply QuadraticMap.ext
  intro x
  rw [← polarRow_square,← polarRow_square]
  exact DFunLike.congr_fun h _

def polar (n : ℕ) : Space n ≃ₗ[ℂ] Dual ℂ (Space n) :=
  LinearEquiv.ofBijective (pairingMap n) ⟨pairingMap_injective n,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (basis n).toDualEquiv.finrank_eq).mp (pairingMap_injective n)⟩

theorem polar_square (z : Space n) (x : Vec n) :
    polar n z (mul n x x) = quad n z x := polarRow_square _ _

theorem polar_symm (z w : Space n) : polar n z w = polar n w z := by
  have he : (polar n).toLinearMap = (polar n).toLinearMap.flip := by
    apply squares_ext
    intro x
    apply squares_ext
    intro y
    simp only [LinearMap.flip_apply,LinearEquiv.coe_coe,polar_square,quad_mul]
    rw [dual_symm x y]
  exact DFunLike.congr_fun (DFunLike.congr_fun he z) w

theorem polar_act (g : Vec n ≃ₗ[ℂ] Vec n) (z w : Space n) :
    polar n (act g z) w = polar n z (act (transpose g) w) := by
  have he : polar n (act g z) = (polar n z).comp (act (transpose g)).toLinearMap := by
    apply squares_ext
    intro u
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul,polar_square,quad_act]
  exact DFunLike.congr_fun he w

def perp (K : Submodule ℂ (Space n)) : Submodule ℂ (Space n) :=
  K.dualAnnihilator.comap (polar n).toLinearMap

theorem mem_perp (K : Submodule ℂ (Space n)) (w : Space n) :
    w ∈ perp K ↔ ∀ z ∈ K, polar n w z = 0 :=
  Submodule.mem_dualAnnihilator _

theorem dim_perp (K : Submodule ℂ (Space n)) :
    finrank ℂ K + finrank ℂ (perp K) = monomialCount n 2 := by
  rw [perp,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,dim]

@[simp] theorem perp_perp (K : Submodule ℂ (Space n)) : perp (perp K) = K := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact (mem_perp _ z).mpr fun w hw ↦ (polar_symm z w).trans ((mem_perp _ _).mp hw _ hz)
  · have := dim_perp K
    have := dim_perp (perp K)
    omega

theorem perp_act_iff {K L : Submodule ℂ (Space n)} (g : Vec n ≃ₗ[ℂ] Vec n)
    (he : ∀ z, z ∈ K ↔ act g z ∈ L) (w : Space n) :
    w ∈ perp L ↔ act (transpose g) w ∈ perp K := by
  rw [mem_perp,mem_perp]
  have h (z) : polar n w (act g z) = polar n (act (transpose g) w) z := by
    rw [polar_symm,polar_act,polar_symm]
  constructor
  · exact fun hw z hz ↦ (h z).symm.trans (hw _ ((he z).mp hz))
  intro hw z hz
  obtain ⟨u,rfl⟩ := (act g).surjective z
  exact (h u).trans (hw _ ((he u).mpr hz))

variable {q r : ℕ}

theorem ker_dim {A : Projection n q} (ha : Function.Surjective A) :
    q + finrank ℂ (LinearMap.ker A) = monomialCount n 2 := by
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha,finrank_top,dim,show finrank ℂ (Vec q) = q by simp [Vec]] at h
  exact h

theorem quotient_projection (K : Submodule ℂ (Space n))
    (hd : q + finrank ℂ K = monomialCount n 2) :
    ∃ A : Projection n q, Function.Surjective A ∧ LinearMap.ker A = K := by
  have he : finrank ℂ (Space n ⧸ K) = finrank ℂ (Vec q) := by
    have ht := K.finrank_quotient_add_finrank
    rw [dim,← hd] at ht
    simpa [Vec] using Nat.add_right_cancel ht
  let g := LinearEquiv.ofFinrankEq _ _ he
  refine ⟨g.toLinearMap.comp K.mkQ,g.surjective.comp K.mkQ_surjective,?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr g.injective),K.ker_mkQ]

theorem perp_projection {A : Projection n q} (ha : Function.Surjective A)
    (hs : q + r = monomialCount n 2) :
    ∃ B : Projection n r, Function.Surjective B ∧ LinearMap.ker B = perp (LinearMap.ker A) := by
  apply quotient_projection
  have := dim_perp (LinearMap.ker A)
  have := ker_dim ha
  omega

end TerminalGeometry.SymSq

end

end QuadraticPairing

section DualClasses

/-!
# Complementary quadratic Hilbert functions

Duality is first a relation on the actual unmarked classes. Uniqueness
uses the inverse transpose on the generators and allows any choice of
basis in the output space.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.SymSq

variable {n q r : ℕ} {a : Classes [1,n,q]} {b c : Classes [1,n,r]}

def DualPair (a : Classes [1,n,q]) (b : Classes [1,n,r]) : Prop :=
  ∃ (A : Projection n q) (B : Projection n r),
    law A ∈ orbit a ∧ law B ∈ orbit b ∧ LinearMap.ker B = perp (LinearMap.ker A)

theorem DualPair.symm (h : DualPair a b) : DualPair b a := by
  obtain ⟨A,B,ha,hb,hk⟩ := h
  exact ⟨B,A,hb,ha,by rw [hk,perp_perp]⟩

theorem surj_of_orbit {A : Projection n q} (ha : law A ∈ orbit a) : Function.Surjective A :=
  surj_of_mem (orbit_subset a ha)

theorem DualPair.unique (h : DualPair a b) (h' : DualPair a c) : b = c := by
  obtain ⟨A,B,ha,hb,hk⟩ := h
  obtain ⟨C,D,hc,hd,hl⟩ := h'
  obtain ⟨g,hg⟩ := ker_of_orbit (surj_of_orbit ha) (lawOrbit_trans (lawOrbit_symm ha) hc)
  have ho : law B ∈ lawOrbit (law D) := by
    apply orbit_of_ker (surj_of_orbit hd) (surj_of_orbit hb) (transpose g)
    intro w
    rw [← LinearMap.mem_ker,← LinearMap.mem_ker,hk,hl]
    exact perp_act_iff g hg w
  have he := (ofLaw_eq_iff (rep c) (rep b)).mpr
    (lawOrbit_trans (lawOrbit_trans hd ho) (lawOrbit_symm hb))
  simpa only [ofLaw_rep] using he.symm

theorem projection_in_orbit (a : Classes [1,n,q]) :
    ∃ A : Projection n q, law A ∈ orbit a := by
  obtain ⟨A,_,ha⟩ := exists_projection (n := n) (q := q) (rep a).property
  exact ⟨A,lawOrbit_symm ha⟩

theorem dual_exists (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (a : Classes [1,n,q]) : ∃ b : Classes [1,n,r], DualPair a b := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  obtain ⟨B,hb,hk⟩ := perp_projection (surj_of_orbit ha) hs
  let z : Locus [1,n,r] := ⟨law B,mem hn hr hb⟩
  exact ⟨ofLaw z,A,B,ha,law_in_orbit z,hk⟩

def dualClass (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (a : Classes [1,n,q]) : Classes [1,n,r] := (dual_exists hn hr hs a).choose

theorem dual_spec (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (a : Classes [1,n,q]) : DualPair a (dualClass hn hr hs a) :=
  (dual_exists hn hr hs a).choose_spec

theorem dual_eq_iff (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    dualClass hn hr hs a = b ↔ DualPair a b :=
  ⟨fun h ↦ h ▸ dual_spec hn hr hs a,(dual_spec hn hr hs a).unique⟩

theorem dual_dual (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (hs : q + r = monomialCount n 2) (hs' : r + q = monomialCount n 2) (a : Classes [1,n,q]) :
    dualClass hn hq hs' (dualClass hn hr hs a) = a :=
  (dual_eq_iff _ _ _).mpr (dual_spec hn hr hs a).symm

def dualEquiv (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Classes [1,n,q] ≃ Classes [1,n,r] :=
  let hs' := (Nat.add_comm r q).trans hs
  ⟨dualClass hn hr hs,dualClass hn hq hs',dual_dual hn hq hr hs hs',dual_dual hn hr hq hs' hs⟩

end TerminalGeometry.SymSq

end

end DualClasses

section TensorEquivalence

/-! Any number of quadrics, including systems with no nonsingular member. -/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.SymSq

variable {n q : ℕ} {A B : Projection n q} {a b : Classes [1,n,q]}

def tensor (A : Projection n q) : Product n (Vec q) := (mul n).compr₂ A

theorem tensor_apply (A : Projection n q) (x y : Vec n) :
    tensor A x y = A (mul n x y) := rfl

theorem tensor_symm (A : Projection n q) (x y : Vec n) :
    tensor A x y = tensor A y x := by rw [tensor_apply,mul_symm,tensor_apply]

theorem orbit_congruence (ha : Function.Surjective A) (hb : Function.Surjective B) :
    law B ∈ lawOrbit (law A) ↔
    ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (g : Vec n ≃ₗ[ℂ] Vec n),
      ∀ x y, w (tensor A x y) = tensor B (g x) (g y) := by
  constructor
  · intro ho
    obtain ⟨g,hg⟩ := ker_of_orbit ha ho
    obtain ⟨w,hw⟩ := change_output (B := B.comp (act g).toLinearMap) ha
      (hb.comp (act g).surjective) (SetLike.ext fun z ↦ hg z)
    refine ⟨w,g,fun x y ↦ ?_⟩
    rw [tensor_apply,hw,LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul,tensor_apply]
  rintro ⟨w,g,he⟩
  have hm : w.toLinearMap.comp A = B.comp (act g).toLinearMap := by
    apply hom_ext
    intro x y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul]
    exact he x y
  apply orbit_of_ker ha hb g
  intro z
  rw [← w.map_eq_zero_iff]
  change w.toLinearMap.comp A z = 0 ↔ _
  rw [hm]
  rfl

def TensorEquiv (A B : Projection n q) : Prop :=
  ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (u v : Vec n ≃ₗ[ℂ] Vec n),
    ∀ x y, w (tensor A x y) = tensor B (u x) (v y)

theorem orbit_tensor (ha : Function.Surjective A) (hb : Function.Surjective B) :
    law B ∈ lawOrbit (law A) ↔ TensorEquiv A B := by
  rw [orbit_congruence ha hb]
  constructor
  · rintro ⟨w,g,he⟩
    exact ⟨w,g,g,he⟩
  rintro ⟨w,u,v,he⟩
  obtain ⟨g,hg⟩ := Congruence.symmetrize (tensor B) (tensor_symm B) u v
    (fun x y ↦ by rw [← he,← he,tensor_symm])
  exact ⟨w,g,fun x y ↦ (he x y).trans (hg x y)⟩

theorem class_tensor (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) :
    a = b ↔ TensorEquiv A B := by
  rw [← orbit_tensor (surj_of_orbit ha) (surj_of_orbit hb)]
  constructor
  · rintro rfl
    exact lawOrbit_trans (lawOrbit_symm ha) hb
  intro ho
  simpa only [ofLaw_rep] using (ofLaw_eq_iff (rep a) (rep b)).mpr
    (lawOrbit_trans (lawOrbit_trans ha ho) (lawOrbit_symm hb))

end TerminalGeometry.SymSq

end

end TensorEquivalence

section SingularClasses

/-! Uniqueness in the two Hilbert function diagrams and their complementary profiles. -/
noncomputable section
open HilbertModality TerminalGeometry.Congruence TerminalGeometry.RegularPencil
namespace TerminalGeometry.SingularPencil

open SymSq
variable {n q : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

def row₀ (A : Projection n 2) := member (tensor A) first
def row₁ (A : Projection n 2) := member (tensor A) second

theorem row₀_symm (A : Projection n 2) (x y : Vec n) :
    row₀ A x y = row₀ A y x := congrArg first (tensor_symm A x y)

theorem row₁_symm (A : Projection n 2) (x y : Vec n) :
    row₁ A x y = row₁ A y x := congrArg second (tensor_symm A x y)

theorem rows (A : Projection n 2) (u v : Vec n) :
    values (row₀ A) (row₁ A) u v = tensor A u v := by
  funext i
  fin_cases i <;> rfl

def Singular (A : Projection n 2) := AllSingular (row₀ A) (row₁ A)

theorem essential_iff :
    Essential (row₀ A) (row₁ A) ↔ Function.Injective (tensor A) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro he x hx
    apply he x
    · exact LinearMap.ext fun y ↦ by simp [row₀,member_apply,hx]
    exact LinearMap.ext fun y ↦ by simp [row₁,member_apply,hx]
  intro hh x h₀ h₁
  apply hh x
  refine LinearMap.ext fun y ↦ ?_
  rw [← rows]
  exact values_zero.mpr ⟨DFunLike.congr_fun h₀ y,DFunLike.congr_fun h₁ y⟩

theorem class_of_normal {U : Type*} [AddCommGroup U] [Module ℂ U] {F : U → U → Pair ℂ}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Normal (row₀ A) (row₁ A) F) (k : Normal (row₀ B) (row₁ B) F) : a = b := by
  obtain ⟨w,g,hg⟩ := h.compare k
  exact (class_tensor ha hb).mpr ⟨w,g,g,fun u v ↦ by rw [← rows,← rows,hg]⟩

theorem unique (hn : n = 3 ∨ n = 4)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Singular A) (k : Singular B)
    (hi : Function.Injective (tensor A)) (hj : Function.Injective (tensor B)) : a = b := by
  have he := essential_iff.mpr hi
  have hf := essential_iff.mpr hj
  rcases hn with rfl|rfl
  · exact class_of_normal ha hb
      (AllSingular.normal_three h (row₀_symm A) (row₁_symm A) (by simp [Vec]) he)
      (AllSingular.normal_three k (row₀_symm B) (row₁_symm B) (by simp [Vec]) hf)
  exact class_of_normal ha hb
    (AllSingular.normal_four h (row₀_symm A) (row₁_symm A) (by simp [Vec]) he)
    (AllSingular.normal_four k (row₀_symm B) (row₁_symm B) (by simp [Vec]) hf)

theorem dual_unique {a' b' : Classes [1,n,q]} (hp : DualPair a a') (hq : DualPair b b')
    (hn : n = 3 ∨ n = 4) (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Singular A) (k : Singular B)
    (hi : Function.Injective (tensor A)) (hj : Function.Injective (tensor B)) : a' = b' := by
  obtain rfl := unique hn ha hb h k hi hj
  exact hp.unique hq

end TerminalGeometry.SingularPencil

end

end SingularClasses
