import HilbertModality.PolyCoords

/-! Reconstructing radical laws and taking polynomial coordinates of their powers. -/

noncomputable section
namespace HilbertModality

variable {d : ℕ}

/-- A tensor of structure constants determines a bilinear law. -/
def lawOfCoordinates (z : LawIndex d → ℂ) : Law d :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (fun i ↦
    (Pi.basisFun ℂ (Fin d)).constr ℂ (fun j k ↦ z (i,j,k)))

@[simp] theorem lawCoordinates_lawOfCoordinates (z : LawIndex d → ℂ) :
    lawCoordinates (lawOfCoordinates z) = z := by
  funext ⟨i,j,k⟩
  let b := Pi.basisFun ℂ (Fin d)
  have he (i : Fin d) : basisVector i = b i := (Pi.basisFun_apply ℂ (Fin d) i).symm
  simp only [lawCoordinates, lawOfCoordinates, he, b, Basis.constr_basis]

theorem PolyOn.linear_apply {Ω ι : Type} {x : Ω → ι → ℂ} {u : Ω → Vec d}
    (hu : ∀ i, PolyOn x (fun t ↦ u t i)) {n : ℕ} (f : Vec d →ₗ[ℂ] Vec n)
    (k : Fin n) : PolyOn x (fun t ↦ f (u t) k) := by
  have h := PolyOn.sum (x := x) (f := fun t i ↦ u t i * f (basisVector i) k)
    (fun i ↦ (hu i).mul (PolyOn.const x _))
  refine h.congr fun t ↦ ?_
  have he : ∑ j, u t j • basisVector j = u t := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr (u t)
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

namespace LawSpace

/-- Tuples entering a nested product of t+1 vectors. -/
def Inputs (d : ℕ) : ℕ → Type
  | 0 => Vec d
  | t+1 => Vec d × Inputs d t

def product (β : Law d) : (t : ℕ) → Inputs d t → Vec d
  | 0 => fun x ↦ x
  | t+1 => fun x ↦ β x.1 (product β t x.2)

theorem product_mem (β : Law d) (t : ℕ) (a : Inputs d t) :
    product β t a ∈ powerFromOne β t := by
  induction t with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    rw [powerFromOne]
    exact Submodule.subset_span ⟨_, _, ih a.2, rfl⟩

theorem power_eq_span (β : Law d) (t : ℕ) :
    powerFromOne β t = Submodule.span ℂ (Set.range (product β t)) := by
  induction t with
  | zero =>
    apply le_antisymm
    · exact fun x _ ↦ Submodule.subset_span ⟨x,rfl⟩
    · exact le_top
  | succ t ih =>
    apply le_antisymm
    · rw [powerFromOne, ih]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u,v,hv,rfl⟩
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a,rfl⟩ := hy
        exact Submodule.subset_span ⟨(u,a),rfl⟩
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [map_smul]
        exact Submodule.smul_mem _ _ hx
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a,rfl⟩
      exact product_mem β _ a

theorem poly_product {Ω ι : Type} {x : Ω → ι → ℂ} {β : Ω → Law d}
    (hb : ∀ i, PolyOn x (fun z ↦ lawCoordinates (β z) i))
    (t : ℕ) (w : Inputs d t) (i : Fin d) :
    PolyOn x (fun z ↦ product (β z) t w i) := by
  induction t generalizing i with
  | zero => exact PolyOn.const x (w i)
  | succ t ih =>
    exact PolyOn.law_apply (u := fun _ ↦ w.1) (v := fun z ↦ product (β z) t w.2)
      hb (fun _ ↦ PolyOn.const x _) (ih w.2) i

end LawSpace
end HilbertModality
