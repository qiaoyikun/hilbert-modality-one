import HilbertModality.Statements
import HilbertModality.Augmentation
import Mathlib.Algebra.Algebra.Unitization

/-! Unitization of nilpotent laws. -/
noncomputable section
namespace HilbertModality

open IsLocalRing

/-- Every multiplicative linear map from a law with vanishing final power
lands in the nilpotent elements. -/
theorem nilpotent_of_law {d e : ℕ} {β : Law d} (hnil : powerFromOne β e = ⊥)
    {A : Type} [CommRing A] [Algebra ℂ A] (f : Vec d →ₗ[ℂ] A)
    (hmul : ∀ u v, f (β u v) = f u * f v) (u : Vec d) : IsNilpotent (f u) := by
  have hp (t : ℕ) : ∃ v ∈ powerFromOne β t, f v = f u ^ (t + 1) := by
    induction t with
    | zero => exact ⟨u, Submodule.mem_top, (pow_one _).symm⟩
    | succ t ih =>
      obtain ⟨v, hv, he⟩ := ih
      refine ⟨β u v, Submodule.subset_span ⟨u, v, hv, rfl⟩, ?_⟩
      rw [hmul, he, pow_succ' (f u) (t + 1)]
  obtain ⟨v, hv, he⟩ := hp e
  rw [hnil, Submodule.mem_bot] at hv
  exact ⟨e + 1, he.symm.trans (hv ▸ map_zero f)⟩

/-- A finite-dimensional algebra generated additively by scalars and a nilpotent
law is local, with the image of the law as maximal ideal and residue field ℂ. -/
theorem model_of_split_law {d e : ℕ} {β : Law d} (hnil : powerFromOne β e = ⊥)
    {A : Type} [CommRing A] [Algebra ℂ A] [Nontrivial A] [FiniteDimensional ℂ A]
    (f : Vec d →ₗ[ℂ] A) (hi : Function.Injective f)
    (hmul : ∀ u v, f (β u v) = f u * f v)
    (hs : ∀ a : A, ∃ c : ℂ, ∃ u : Vec d, a = algebraMap ℂ A c + f u) :
    ∃ B : LocalModel, ModelsLaw B β := by
  have nil : ∀ a ∈ LinearMap.range f, IsNilpotent a := by
    rintro _ ⟨u, rfl⟩
    exact nilpotent_of_law hnil f hmul u
  have scalar (x : A) : ∃ c : ℂ, x - algebraMap ℂ A c ∈ LinearMap.range f := by
    obtain ⟨c, u, rfl⟩ := hs x
    exact ⟨c, u, (add_sub_cancel_left _ _).symm⟩
  obtain ⟨loc, hm, hres⟩ := Augmentation.local_of_nil (LinearMap.range f : Set A) nil scalar
  let B : LocalModel :=
    { carrier := A
      artinian := IsArtinianRing.of_finite ℂ A
      residue := hres }
  refine ⟨B, f, hi, ?_, hmul⟩
  change LinearMap.range f = Submodule.restrictScalars ℂ (maximalIdeal A ^ 1)
  rw [pow_one]
  exact Submodule.ext fun a ↦ (hm a).symm

-- The underlying vector space already carries pointwise multiplication.
-- A type synonym keeps it separate from the product defined by the law.
private def Radical (d : ℕ) := Vec d

private instance (d : ℕ) : AddCommGroup (Radical d) :=
  inferInstanceAs (AddCommGroup (Vec d))

private instance (d : ℕ) : Module ℂ (Radical d) :=
  inferInstanceAs (Module ℂ (Vec d))

/-- Adjoining a unit to a law on the locus realizes it as a local algebra. -/
theorem model_of_mem_X {H : HF} {β : Law (radicalDim H)} (h : β ∈ X H) :
    ∃ A : LocalModel, ModelsLaw A β := by
  obtain ⟨_, hcomm, hassoc, hnil, _⟩ := h
  let V := Radical (radicalDim H)
  letI : NonUnitalCommRing V :=
    { inferInstanceAs (AddCommGroup V) with
      mul := fun x y ↦ β x y
      mul_assoc := hassoc
      mul_comm := hcomm
      left_distrib := fun x y z ↦ map_add (β x) y z
      right_distrib := fun x y z ↦ by
        change β (x + y) z = β x z + β y z
        rw [map_add, LinearMap.add_apply]
      zero_mul := fun x ↦ by
        change β 0 x = 0
        rw [map_zero, LinearMap.zero_apply]
      mul_zero := fun x ↦ map_zero (β x) }
  letI : IsScalarTower ℂ V V :=
    ⟨fun c x y ↦ by
      change β (c • x) y = c • β x y
      rw [map_smul, LinearMap.smul_apply]⟩
  letI : SMulCommClass ℂ V V :=
    ⟨fun c x y ↦ (map_smul (β x) c y).symm⟩
  have hfd : FiniteDimensional ℂ (Unitization ℂ V) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ × Vec (radicalDim H)))
  let f : Vec (radicalDim H) →ₗ[ℂ] Unitization ℂ V :=
    Unitization.inrHom ℂ V
  refine model_of_split_law hnil f ?_ ?_ ?_
  · exact Unitization.inr_injective (R := ℂ) (A := V)
  · intro u v
    exact Unitization.inr_mul (A := V) ℂ u v
  · intro a
    exact ⟨a.fst, a.snd, (Unitization.inl_fst_add_inr_snd_eq _).symm⟩

end HilbertModality
