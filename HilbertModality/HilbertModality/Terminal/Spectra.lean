import HilbertModality.Terminal.Images
import HilbertModality.Terminal.Stabilizers
import HilbertModality.VaryLower

section FormEigenspace

/-!
# Eigenspaces of a nonscalar field on the forms of degree d

An eigenvector solves the preceding linear differential system with
one component. Thus every eigenspace has codimension at least N_{d-1}.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} {r : ℕ}

variable (hd : 2 ≤ lastDegree H) (T : Square (embDim H))

def induced : Module.End ℂ (Forms (embDim H) (lastDegree H)) :=
  (fieldMap _ T).toLinearMap.restrict (fun _ hf ↦ field_form hd T hf)

theorem induced_apply (f : Forms (embDim H) (lastDegree H)) :
    (induced hd T f).val = fieldMap _ T f.val := rfl

theorem eigenspace_bound (ht : ¬ Scalar T) (t : ℂ) :
    finrank ℂ ((induced hd T).eigenspace t) +
      monomialCount (embDim H) (lastDegree H-1) ≤
      finrank ℂ (Forms (embDim H) (lastDegree H)) := by
  let B : Square 1 := fun _ _ ↦ t
  let S := solutions (fieldMap _ T) B (lastDegree H)
  let E := (induced hd T).eigenspace t
  have he (f : E) : (fun _ : Fin 1 ↦ f.val) ∈ S := by
    intro i
    rw [Fin.sum_univ_one]
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp f.property)
  let L : E →ₗ[ℂ] S :=
    { toFun := fun f ↦ ⟨_,he f⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective L := fun x y h ↦
    Subtype.ext (congrFun (congrArg Subtype.val h) 0)
  have hle : finrank ℂ E ≤ finrank ℂ S := by
    rw [← LinearMap.finrank_range_of_inj hi]
    exact Submodule.finrank_le _
  have hu := field_dimension ht B (d := lastDegree H) (by omega)
  rw [one_mul,one_mul] at hu
  rw [(forms_size _ _).2]
  exact (Nat.add_le_add_right hle _).trans hu

end TerminalGeometry.Terminal.Flow

end

end FormEigenspace

section CubicEvaluation

/-!
# Evaluation of dual eigenvectors on products of linear forms
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Cubic

variable {H : HF} {n : ℕ} {t : ℂ}

def letter (n : ℕ) : Vec n →ₗ[ℂ] Poly n where
  toFun := linearForm
  map_add' x y := by simp only [linearForm,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [linearForm,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.smul_sum,smul_smul]

theorem field_on_letter (T : Square n) (x : Vec n) :
    fieldMap n T (linearForm x) = linearForm (letters T x) := by
  rw [field_linear,letters_apply]
  change _ = letter n _
  rw [map_sum]
  simp only [map_smul]
  rfl

variable (hd : lastDegree H = 3)
include hd in
theorem product_mem (x y z : Vec (embDim H)) :
    linearForm x * linearForm y * linearForm z ∈ Terminal.Forms H := by
  unfold Terminal.Forms
  rw [hd]
  exact ((linearForm_homogeneous x).mul (linearForm_homogeneous y)).mul
    (linearForm_homogeneous z)

def product (x y z : Vec (embDim H)) : Flow.Forms (embDim H) (lastDegree H) :=
  ⟨_,product_mem hd x y z⟩

variable {hd' : 2 ≤ lastDegree H} {T : Square (embDim H)}

theorem product_action (x y z : Vec (embDim H)) :
    induced hd' T (product hd x y z) =
      product hd (letters T x) y z + product hd x (letters T y) z +
        product hd x y (letters T z) := by
  apply Subtype.ext
  simp only [induced_apply,product,Submodule.coe_add,Derivation.leibniz,smul_eq_mul,
    field_on_letter]
  ring

def evaluate (f : Module.End.eigenspace (induced hd' T).dualMap t) :
    Solution (letters T) t where
  val x y z := f.val (product hd x y z)
  first x y z := by
    apply congrArg f.val
    exact Subtype.ext (by simp only [product,mul_comm (linearForm x) (linearForm y)])
  last x y z := by
    apply congrArg f.val
    exact Subtype.ext (by simp only [product,mul_assoc,mul_comm (linearForm y) (linearForm z)])
  add x y z w := by
    rw [← map_add]
    apply congrArg f.val
    have ha : linearForm (x+y) = linearForm x + linearForm y := map_add (letter _) x y
    exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,add_mul])
  smul c x y z := by
    rw [← smul_eq_mul,← map_smul]
    apply congrArg f.val
    have ha : linearForm (c • x) = c • linearForm x := map_smul (letter _) c x
    exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,smul_mul_assoc])
  equation x y z := by
    rw [← map_add,← map_add,← product_action (hd' := hd')]
    exact DFunLike.congr_fun (Module.End.mem_eigenspace_iff.mp f.property) _

include hd in
theorem eval_injective {f : Module.End.eigenspace (induced hd' T).dualMap t}
    (hf : ∀ x, (evaluate hd f).val x x x = 0) : f = 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 3) = 0
    have hp : g (linearForm x * linearForm x * linearForm x) = 0 :=
      (DFunLike.congr_fun hg (product hd x x x)).trans (hf x)
    simpa only [pow_succ,pow_zero,one_mul] using hp
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun hg v).symm.trans
    (show g v.val = 0 from hspan (forms_span (H := H) v.property))

include hd in
theorem eigenspace_size {m : ℕ} (h : Bounds (letters T) t m) :
    finrank ℂ ((induced hd' T).eigenspace t) ≤ m := by
  obtain ⟨S,hf,hs,h⟩ := h
  letI := hf.fintype
  let E := Module.End.eigenspace (induced hd' T).dualMap t
  let r : E →ₗ[ℂ] (↥S → ℂ) :=
    { toFun := fun f s ↦ f.val (product hd s.val.1 s.val.2.1 s.val.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    apply eval_injective hd
    apply h
    intro p hp
    exact congrFun hf ⟨p,hp⟩
  rw [← dual_dimension,← LinearMap.finrank_range_of_inj hr]
  apply (LinearMap.range r).finrank_le.trans
  rwa [Module.finrank_pi,← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq]

end TerminalGeometry.Terminal.Cubic

end

end CubicEvaluation

section QuadraticDual

/-!
# Dual quadratic eigenvectors give balanced symmetric forms

Evaluating on products determines the functional since squares span.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {H : HF} {n : ℕ} {t : ℂ}
variable (hd : lastDegree H = 2)

include hd in
theorem product_mem (x y : Vec (embDim H)) :
    linearForm x * linearForm y ∈ Terminal.Forms H := by
  unfold Terminal.Forms
  rw [hd]
  exact (linearForm_homogeneous x).mul (linearForm_homogeneous y)

def product (x y : Vec (embDim H)) : Flow.Forms (embDim H) (lastDegree H) :=
  ⟨_,product_mem hd x y⟩

variable {hd' : 2 ≤ lastDegree H} {T : Square (embDim H)}

theorem product_action (x y : Vec (embDim H)) :
    induced hd' T (product hd x y) =
      product hd (letters T x) y + product hd x (letters T y) := by
  apply Subtype.ext
  simp only [induced_apply,product,Submodule.coe_add,Derivation.leibniz,smul_eq_mul,
    Cubic.field_on_letter]
  ring

def evaluate (f : Dual ℂ (Flow.Forms (embDim H) (lastDegree H))) :
    Bilin (Vec (embDim H)) :=
  LinearMap.mk₂ ℂ (fun x y ↦ f (product hd x y))
    (fun x y z ↦ by
      rw [← map_add]
      apply congrArg f
      have ha : linearForm (x+y) = linearForm x + linearForm y := map_add (Cubic.letter _) x y
      exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,add_mul]))
    (fun c x y ↦ by
      rw [← map_smul]
      apply congrArg f
      have ha : linearForm (c • x) = c • linearForm x := map_smul (Cubic.letter _) c x
      exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,smul_mul_assoc]))
    (fun x y z ↦ by
      rw [← map_add]
      apply congrArg f
      have ha : linearForm (y+z) = linearForm y + linearForm z := map_add (Cubic.letter _) y z
      exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,mul_add]))
    (fun c x y ↦ by
      rw [← map_smul]
      apply congrArg f
      have ha : linearForm (c • y) = c • linearForm y := map_smul (Cubic.letter _) c y
      exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,mul_smul_comm]))

theorem eval_mem (f : Module.End.eigenspace (induced hd' T).dualMap t) :
    evaluate hd f.val ∈ solutions (letters T - (t/2) • 1) false := by
  constructor
  · intro x y
    rw [show sign false = 1 by rfl,one_mul]
    change f.val (product hd y x) = f.val (product hd x y)
    exact congrArg f.val (Subtype.ext (mul_comm _ _))
  intro x y
  have he : evaluate hd f.val (letters T x) y + evaluate hd f.val x (letters T y) =
      t * evaluate hd f.val x y := by
    change f.val (product hd (letters T x) y) + f.val (product hd x (letters T y)) =
      t * f.val (product hd x y)
    rw [← map_add,← product_action (hd' := hd')]
    exact DFunLike.congr_fun (Module.End.mem_eigenspace_iff.mp f.property) _
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    smul_eq_mul]
  linear_combination he

def evalMap (T : Square (embDim H)) (t : ℂ) (h : 2 ≤ lastDegree H) :
    (Module.End.eigenspace (induced h T).dualMap t) →ₗ[ℂ]
      solutions (letters T - (t/2) • 1) false where
  toFun f := ⟨_,eval_mem hd f⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

theorem eval_zero {f : Module.End.eigenspace (induced hd' T).dualMap t}
    (hf : evalMap hd T t hd' f = 0) : f = 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    apply (DFunLike.congr_fun hg (product hd x x)).trans
    exact congrArg (fun b : solutions (letters T - (t/2) • 1) false ↦ b.val x x) hf
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun hg v).symm.trans
    (show g v.val = 0 from hspan (forms_span (H := H) v.property))

theorem eval_injective : Function.Injective (evalMap hd T t hd') := by
  intro f g he
  apply sub_eq_zero.mp
  apply eval_zero hd
  rw [map_sub,he,sub_self]

include hd in
theorem eigenspace_size (T : Square (embDim H)) (t : ℂ) (h : 2 ≤ lastDegree H) :
    finrank ℂ ((induced h T).eigenspace t) ≤ size (letters T - (t/2) • 1) false := by
  rw [← Cubic.dual_dimension]
  exact LinearMap.finrank_le_finrank_of_injective (eval_injective hd)

end TerminalGeometry.Terminal.Quadrics

end

end QuadraticDual

section MatrixRankCost

/-!
# Parameters of a matrix close to a scalar

If T-tI has rank s, record the image plane, s coordinates for each
image of a basis vector, and the scalar t. This uses 2ns-s²+1 entries.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
namespace TerminalGeometry.Terminal.Flow

variable {n : ℕ}

theorem vector_entries (W : Submodule ℂ (Vec n))
    (v : Fin n → Vec n) (hv : ∀ i, v i ∈ W) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ finrank ℂ W * (n - finrank ℂ W) + n * finrank ℂ W ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ i, σ ∘ v i = v i := by
  obtain ⟨Z,hz,hc,hf⟩ := plane_entries W
  obtain ⟨j,e,he⟩ := projections (V := ↥W) (ι := Fin n) W.subtype W.subtype_injective
  let y := fun p : Fin n × Fin (finrank ℂ W) ↦ v p.1 (j p.2)
  refine ⟨Z ∪ Set.range y,hz.union (Set.finite_range _),?_,?_⟩
  · refine (Set.ncard_union_le _ _).trans (Nat.add_le_add hc ?_)
    simpa only [Fintype.card_prod,Fintype.card_fin] using range_size y
  intro σ hσ i
  have h := hf σ (fun z h ↦ hσ z (.inl h)) _ (hv i)
  have hx : e ⟨σ ∘ v i,h⟩ = e ⟨v i,hv i⟩ := by
    funext l
    rw [he,he]
    exact hσ _ (.inr ⟨(i,l),rfl⟩)
  exact congrArg Subtype.val (e.injective hx)

theorem rank_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    let s := finrank ℂ (LinearMap.range (letters T - t • 1))
    trSize k (entries T) ≤ s*(n-s) + n*s + 1 := by
  let A := letters T - t • 1
  obtain ⟨Z,hz,hc,hf⟩ := vector_entries (LinearMap.range A) (fun i ↦ A (basisVector i))
    (fun i ↦ ⟨_,rfl⟩)
  let K := fieldOf k (insert t Z)
  have hs : entries T ⊆ K := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have ht := hσ.1 t (subset_fieldOf k (insert t Z) (Set.mem_insert t Z))
    have he := congrFun (hf σ (fun z h ↦ hσ.1 z (subset_fieldOf k _ (Set.mem_insert_of_mem _ h))) i) j
    simp only [Function.comp_apply,A,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      letters_basis,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,ht] at he
    simp only [basisVector,Pi.single_apply] at he
    change σ (T i j) = T i j
    split at he <;> simpa using he
  exact (trSize_le_of_subset k (hz.insert t) hs).trans ((trSize_le k (hz.insert t)).trans
    ((Set.ncard_insert_le t Z).trans (Nat.add_le_add_right hc 1)))

theorem eigenspace_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    trSize k (entries T) + finrank ℂ ((letters T).eigenspace t)^2 ≤ n^2 + 1 := by
  rw [Module.End.eigenspace_def]
  have he := (letters T - t • 1).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at he
  have hb := rank_cost k T t
  dsimp only at hb
  rw [Nat.sub_eq_of_eq_add' he.symm] at hb
  nlinarith only [hb,congrArg (fun x : ℕ ↦ x^2) he,congrArg
    (fun x ↦ x * finrank ℂ (LinearMap.range (letters T - t • 1))) he]

end TerminalGeometry.Terminal.Flow

end

end MatrixRankCost

section QuadraticCost

/-!
# The two-to-one parameter bound for a quadratic eigenspace
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

def shiftRank (T : Square n) (t : ℂ) : ℕ :=
  finrank ℂ (LinearMap.range (letters T - (t/2) • 1))

theorem twice (n : ℕ) : 2 * monomialCount n 2 = n^2 + n := by
  rw [mul_comm,Rows.quad_twice,mul_add,mul_one,sq]

theorem matrix_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    2 * (trSize k (Flow.entries T) + 2 * size (letters T - (t/2) • 1) false) +
      shiftRank T t + overlap (letters T - (t/2) • 1) ≤ 4 * monomialCount n 2 + 2 := by
  obtain ⟨Z,hz,hr,hb⟩ := ambient (vectorTransport n) (letters T - (t/2) • 1)
  have he := entries_bound k hz hr
  rw [Module.finrank_pi,Fintype.card_fin] at hb
  unfold shiftRank
  have := twice n
  omega

theorem shifted_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    trSize k (Flow.entries T) + (n - shiftRank T t)^2 ≤ n^2 + 1 := by
  have he := (letters T - (t/2) • 1).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at he
  unfold shiftRank
  rw [Nat.sub_eq_of_eq_add' he.symm]
  have hb := eigenspace_cost k T (t/2)
  rw [Module.End.eigenspace_def] at hb
  exact hb

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem cost (k : Subfield ℂ) (T : Square (embDim H)) (t : ℂ) :
    2 * (trSize k (Flow.entries T) + 2 * finrank ℂ ((induced h T).eigenspace t)) +
      shiftRank T t + overlap (letters T - (t/2) • 1) ≤
      4 * monomialCount (embDim H) (lastDegree H) + 2 := by
  have := matrix_cost k T t
  have := eigenspace_size hd T t h
  have := congrArg (monomialCount (embDim H)) hd
  omega

theorem codim (T : Square (embDim H)) (hT : ¬ Scalar T) (t : ℂ) :
    finrank ℂ ((induced h T).eigenspace t) + embDim H ≤
      monomialCount (embDim H) (lastDegree H) := by
  have he := eigenspace_bound h T hT t
  rw [(forms_size _ _).2] at he
  rwa [show monomialCount (embDim H) (lastDegree H-1) = embDim H by
    rw [hd]; simp [monomialCount]] at he

end TerminalGeometry.Terminal.Quadrics

end

end QuadraticCost

section ShiftRankSum

/-!
# Two different centers have complementary rank bounds
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Parameters TerminalGeometry.Coordinates
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem rank_identity (T : Square n) (t : ℂ) :
    shiftRank T t + nullity (letters T - (t/2) • 1) = n := by
  have := (letters T - (t/2) • 1).finrank_range_add_finrank_ker
  rwa [Module.finrank_pi,Fintype.card_fin] at this

theorem distinct_images {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    {s t : ℂ} (hst : s ≠ t) :
    LinearMap.ker (A-s • 1) ≤ LinearMap.range (A-t • 1) := by
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,sub_eq_zero] at hx
  apply ((LinearMap.range (A-t • 1)).smul_mem_iff (sub_ne_zero.mpr hst)).mp
  exact ⟨x,by rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hx,sub_smul]⟩

theorem rank_sum (T : Square n) {s t : ℂ} (hst : s ≠ t) :
    n ≤ shiftRank T s + shiftRank T t := by
  have he : s/2 ≠ t/2 := by
    intro h
    apply hst
    linear_combination 2*h
  apply (rank_identity T s).symm.le.trans
  exact Nat.add_le_add_left (Submodule.finrank_mono (distinct_images _ he)) _

end TerminalGeometry.Terminal.Quadrics

end

end ShiftRankSum
