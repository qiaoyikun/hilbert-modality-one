import HilbertModality.QuadDefinitions
import HilbertModality.LawCoordinates

/-!
# Laws from surjective symmetric bilinear maps

Fix a splitting into the cotangent space and the radical square. Products
are independent of the second components and take values in that summand.
-/

noncomputable section
namespace HilbertModality.Quad

def split (n q : ℕ) : Vec (n+q) ≃ₗ[ℂ] Vec n × Vec q :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Vec, Module.finrank_prod])

def left (n q : ℕ) : Vec n →ₗ[ℂ] Vec (n+q) :=
  (split n q).symm.toLinearMap.comp (LinearMap.inl ℂ (Vec n) (Vec q))

def right (n q : ℕ) : Vec q →ₗ[ℂ] Vec (n+q) :=
  (split n q).symm.toLinearMap.comp (LinearMap.inr ℂ (Vec n) (Vec q))

def front (n q : ℕ) : Vec (n+q) →ₗ[ℂ] Vec n :=
  (LinearMap.fst ℂ (Vec n) (Vec q)).comp (split n q).toLinearMap

def back (n q : ℕ) : Vec (n+q) →ₗ[ℂ] Vec q :=
  (LinearMap.snd ℂ (Vec n) (Vec q)).comp (split n q).toLinearMap

@[simp] theorem front_left (n q : ℕ) (x : Vec n) : front n q (left n q x) = x := by
  change (split n q ((split n q).symm (x,0))).1 = x
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem front_right (n q : ℕ) (y : Vec q) : front n q (right n q y) = 0 := by
  change (split n q ((split n q).symm (0,y))).1 = 0
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem back_right (n q : ℕ) (y : Vec q) : back n q (right n q y) = y := by
  change (split n q ((split n q).symm (0,y))).2 = y
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem back_left (n q : ℕ) (x : Vec n) : back n q (left n q x) = 0 := by
  change (split n q ((split n q).symm (x,0))).2 = 0
  rw [LinearEquiv.apply_symm_apply]

theorem decompose (n q : ℕ) (x : Vec (n+q)) :
    left n q (front n q x) + right n q (back n q x) = x := by
  change (split n q).symm ((split n q x).1, 0) + (split n q).symm (0, (split n q x).2) = x
  rw [← map_add, show ((split n q x).1, (0 : Vec q)) + (0,(split n q x).2) = split n q x from
    Prod.ext (add_zero _) (zero_add _), LinearEquiv.symm_apply_apply]

theorem right_injective (n q : ℕ) : Function.Injective (right n q) :=
  (show Function.LeftInverse (back n q) (right n q) from back_right n q).injective

variable {n q : ℕ}

def pairing (c : Index n q → ℂ) : Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] Vec q :=
  (Pi.basisFun ℂ (Fin n)).constr ℂ (fun i ↦
    (Pi.basisFun ℂ (Fin n)).constr ℂ (fun j ↦ dir c s(i,j)))

theorem pairing_basis (c : Index n q → ℂ) (i j : Fin n) :
    pairing c (basisVector i) (basisVector j) = dir c s(i,j) := by
  have h (k : Fin n) : basisVector k = Pi.basisFun ℂ (Fin n) k :=
    (Pi.basisFun_apply ℂ (Fin n) k).symm
  simp only [pairing, h, Basis.constr_basis]

theorem pairing_expand (c : Index n q → ℂ) (x y : Vec n) :
    pairing c x y = ∑ j, y j • ∑ i, x i • dir c s(i,j) := by
  have he (w : Vec n) : ∑ i, w i • basisVector i = w := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin n)).sum_repr w
  conv_lhs => rw [← he x, ← he y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pairing_basis]

theorem pairing_comm (c : Index n q → ℂ) (x y : Vec n) :
    pairing c x y = pairing c y x := by
  simp only [pairing_expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Sym2.eq_swap (a := i) (b := j), smul_comm]

def law (c : Index n q → ℂ) : Law (n+q) :=
  LinearMap.mk₂ ℂ (fun x y ↦ right n q (pairing c (front n q x) (front n q y)))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

theorem law_apply (c : Index n q → ℂ) (x y : Vec (n+q)) :
    law c x y = right n q (pairing c (front n q x) (front n q y)) := rfl

theorem law_basis (c : Index n q → ℂ) (i j : Fin n) :
    law c (left n q (basisVector i)) (left n q (basisVector j)) = right n q (dir c s(i,j)) := by
  rw [law_apply, front_left, front_left, pairing_basis]

theorem law_front (c : Index n q → ℂ) (x y : Vec (n+q)) :
    law c (left n q (front n q x)) (left n q (front n q y)) = law c x y := by
  rw [law_apply, front_left, front_left, law_apply]

theorem square {c : Index n q → ℂ} (hc : c ∈ good n q) :
    powerFromOne (law c) 1 = LinearMap.range (right n q) := by
  apply le_antisymm
  · rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,_,rfl⟩
    exact ⟨_, (law_apply c x y).symm⟩
  · rw [← Submodule.map_top, ← (show Submodule.span ℂ (Set.range (dir c)) = ⊤ from hc),
      Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    refine Sym2.inductionOn w ?_
    intro i j
    rw [powerFromOne]
    exact Submodule.subset_span ⟨_,_,Submodule.mem_top,(law_basis c i j).symm⟩

theorem cube {c : Index n q → ℂ} (hc : c ∈ good n q) : powerFromOne (law c) 2 = ⊥ := by
  rw [powerFromOne, square hc, eq_bot_iff]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,⟨y,rfl⟩,rfl⟩
  simp [law_apply]

theorem law_mem (hn : 0 < n) (hq : 0 < q) {c : Index n q → ℂ} (hc : c ∈ good n q) :
    law c ∈ X [1,n,q] := by
  refine ⟨by simp [wellFormed,hn,hq], ?_, ?_, cube hc, ?_⟩
  · change ∀ x y : Vec (n+q), law c x y = law c y x
    intro x y
    rw [law_apply, law_apply, pairing_comm]
  · change ∀ x y z : Vec (n+q), law c (law c x y) z = law c x (law c y z)
    intro x y z
    simp [law_apply]
  · intro t ht
    change t ≤ 2 at ht
    change Module.finrank ℂ (powerFromOne (law c) t) = _
    have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases h with rfl | rfl | rfl
    · simp [powerFromOne, Vec]
    · rw [square hc, LinearMap.finrank_range_of_inj (right_injective n q)]
      simp [Vec]
    · rw [cube hc]
      simp

theorem pairing_poly (x y : Vec n) (k : Fin q) :
    PolyOn id (fun c : Index n q → ℂ ↦ pairing c x y k) := by
  simp only [pairing_expand, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dir]
  refine PolyOn.sum (f := fun (c : Index n q → ℂ) j ↦ y j * ∑ i, x i * c (s(i,j),k)) (fun j ↦ ?_)
  exact (PolyOn.const id (y j)).mul (PolyOn.sum (f := fun (c : Index n q → ℂ) i ↦ x i * c (s(i,j),k))
    (fun i ↦ (PolyOn.const id (x i)).mul (PolyOn.coord id (s(i,j),k))))

theorem law_poly (n q : ℕ) (i : LawIndex (n+q)) :
    PolyOn id (fun c : Index n q → ℂ ↦ law c (basisVector i.1) (basisVector i.2.1) i.2.2) :=
  PolyOn.linear_apply
    (u := fun c : Index n q → ℂ ↦ pairing c (front n q (basisVector i.1))
      (front n q (basisVector i.2.1))) (pairing_poly _ _) (right n q) _

end HilbertModality.Quad
