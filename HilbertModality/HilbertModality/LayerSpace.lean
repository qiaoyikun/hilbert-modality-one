import HilbertModality.QuadraticBounds

/-!
# Varying the last nonzero power of a radical

For a law on V with last nonzero power W, any linear quotient of W
gives a quotient algebra. The quotient law depends polynomially on
the matrix of the quotient, in fixed coordinates.
-/
noncomputable section
namespace HilbertModality.TopLayer

open Module

variable {d b m q p : ℕ} {β : Law d} {γ : Law b}

def Respects (β : Law d) (γ : Law b) (F : Vec d →ₗ[ℂ] Vec b) : Prop :=
  ∀ x y, F (β x y) = γ (F x) (F y)

theorem Respects.powers {F : Vec d →ₗ[ℂ] Vec b} (h : Respects β γ F)
    (hs : Function.Surjective F) (t : ℕ) :
    (powerFromOne β t).map F = powerFromOne γ t := by
  induction t with
  | zero => rw [powerFromOne,powerFromOne,Submodule.map_top, LinearMap.range_eq_top.mpr hs]
  | succ t ih =>
    rw [powerFromOne, powerFromOne, Submodule.map_span, ← ih]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨_,⟨x,y,hy,rfl⟩,rfl⟩
      exact ⟨F x,F y,⟨y,hy,rfl⟩,h _ _⟩
    · rintro ⟨u,_,⟨y,hy,rfl⟩,rfl⟩
      obtain ⟨x,rfl⟩ := hs u
      exact ⟨β x y,⟨x,y,hy,rfl⟩,h _ _⟩

abbrev Mat (m q : ℕ) := Fin m × Fin q → ℂ

def applyMat (c : Mat m q) : Vec m →ₗ[ℂ] Vec q :=
  (Pi.basisFun ℂ (Fin m)).constr ℂ fun i j ↦ c (i,j)

theorem apply_basis (c : Mat m q) (i : Fin m) :
    applyMat c (basisVector i) = fun j ↦ c (i,j) := by
  have h : basisVector i = Pi.basisFun ℂ (Fin m) i := (Pi.basisFun_apply ℂ (Fin m) i).symm
  rw [h, applyMat, Basis.constr_basis]

theorem expand (x : Vec d) : ∑ i, x i • basisVector i = x := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
    (Pi.basisFun ℂ (Fin d)).sum_repr x

theorem apply_eq (c : Mat m q) (x : Vec m) (j : Fin q) :
    applyMat c x j = ∑ i, x i * c (i,j) := by
  conv_lhs => rw [← expand x]
  simp only [map_sum,map_smul,apply_basis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def entries (f : Vec m →ₗ[ℂ] Vec q) : Mat m q := fun ij ↦ f (basisVector ij.1) ij.2

@[simp] theorem entries_apply (f : Vec m →ₗ[ℂ] Vec q) : applyMat (entries f) = f := by
  apply LinearMap.ext
  intro x
  funext j
  rw [apply_eq]
  conv_rhs => rw [← expand x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entries]

theorem apply_poly {Ω ι : Type} {x : Ω → ι → ℂ} {a : Ω → Mat m q} {v : Ω → Vec m}
    (ha : ∀ i, PolyOn x (fun z ↦ a z i)) (hv : ∀ i, PolyOn x (fun z ↦ v z i)) (j : Fin q) :
    PolyOn x (fun z ↦ applyMat (a z) (v z) j) := by
  simp only [apply_eq]
  exact PolyOn.sum (f := fun z i ↦ v z i * a z (i,j)) (fun i ↦ (hv i).mul (ha _))

def full (m q : ℕ) : Set (Mat m q) := {c | Function.Surjective (applyMat c)}

theorem bad (m q : ℕ) : AlgebraicSet (full m q)ᶜ := by
  let u := fun c : Mat m q ↦ fun i : Fin m ↦ fun j : Fin q ↦ c (i,j)
  have hu (i j) : PolyOn id (fun c ↦ u c i j) := PolyOn.coord id (i,j)
  have he (c) : LinearMap.range (applyMat c) = Submodule.span ℂ (Set.range (u c)) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [← expand x,map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [map_smul, apply_basis]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,apply_basis c i⟩)
  convert LawSpace.algebraic_rank_lt (u := u) hu q using 1
  ext c
  change ¬Function.Surjective (applyMat c) ↔ _
  rw [← LinearMap.range_eq_top, he, Set.mem_setOf_eq]
  have hh : finrank ℂ (Vec q) = q := by simp [Vec]
  constructor
  · exact fun h ↦ (Submodule.finrank_lt h).trans_eq hh
  · intro h e
    rw [e,finrank_top,hh] at h
    exact lt_irrefl _ h

theorem full_dim (h : q ≤ m) : affineDim (full m q) = natDim (m*q) := by
  have hs : (full m q).Nonempty := by
    let f : Vec m →ₗ[ℂ] Vec q :=
      LinearMap.pi (fun i ↦ LinearMap.proj (Fin.castLE h i))
    refine ⟨entries f, ?_⟩
    change Function.Surjective (applyMat (entries f))
    rw [entries_apply]
    intro y
    refine ⟨fun i ↦ if h' : i.val < q then y ⟨i.val,h'⟩ else 0, ?_⟩
    funext i
    change (if h' : i.val < q then y ⟨i.val,h'⟩ else 0) = y i
    simp [i.isLt]
  rw [Quad.dim_of_algebraic_compl (bad m q) hs, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

theorem decomposition (P : Submodule ℂ (Vec d)) (hr : finrank ℂ P = m)
    (hd : d = p + m) : ∃ E : Vec d ≃ₗ[ℂ] Vec p × Vec m, ∀ x, (E x).1 = 0 ↔ x ∈ P := by
  obtain ⟨Q,h⟩ := P.exists_isCompl
  have hh := Submodule.finrank_add_eq_of_isCompl h.symm
  rw [hr,show finrank ℂ (Vec d) = d by simp [Vec]] at hh
  have hQ : finrank ℂ Q = p := Nat.add_right_cancel (hh.trans hd)
  let a : Q ≃ₗ[ℂ] Vec p := LinearEquiv.ofFinrankEq _ _ (hQ.trans (by simp [Vec]))
  let b : P ≃ₗ[ℂ] Vec m := LinearEquiv.ofFinrankEq _ _ (by simp [Vec,hr])
  let e := Q.prodEquivOfIsCompl P h.symm
  refine ⟨e.symm.trans (a.prodCongr b), fun x ↦ ?_⟩
  change a (e.symm x).1 = 0 ↔ _
  rw [map_eq_zero_iff a a.injective]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ h.symm

theorem map_rank (F : Vec d →ₗ[ℂ] Vec b) (P : Submodule ℂ (Vec d))
    (h : LinearMap.ker F ≤ P) :
    finrank ℂ (P.map F) + finrank ℂ (LinearMap.ker F) = finrank ℂ P := by
  have e : LinearMap.range (F.comp P.subtype) = P.map F := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have h' := LinearMap.finrank_range_add_finrank_ker (F.comp P.subtype)
  rw [e,LinearMap.ker_comp, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h'
  exact h'

end HilbertModality.TopLayer
