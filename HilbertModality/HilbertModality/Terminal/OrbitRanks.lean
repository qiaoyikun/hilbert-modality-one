import HilbertModality.DenseFiber
import HilbertModality.Finiteness
import HilbertModality.KrullAffine
import HilbertModality.LawCoordinates
import HilbertModality.PolyCoords
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

section PolynomialVariation

/-!
# Differentials of polynomials via the dual numbers

Evaluation at x + εh, with ε² = 0, gives the directional derivative
as the coefficient of ε. No analytic differentiability hypothesis is
needed.
-/

noncomputable section
open MvPolynomial TrivSqZeroExt
namespace TerminalGeometry.Tangent

abbrev Polys (ι : Type) := MvPolynomial ι ℂ

variable {ι κ : Type}

def lift (x h : ι → ℂ) : Polys ι →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
  aeval fun i ↦ (x i,h i)

theorem lift_fst (x h : ι → ℂ) (p : Polys ι) : (lift x h p).fst = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [lift,aeval_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,fst_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,fst_mul,hp,map_mul,eval_X,lift,aeval_X]; rfl

def direction (x h : ι → ℂ) (p : Polys ι) : ℂ := (lift x h p).snd

variable (x h : ι → ℂ) (p q : Polys ι)

theorem direction_C (c : ℂ) : direction x h (C c) = 0 := by
  rw [direction,lift,aeval_C]
  rfl

theorem direction_X (i : ι) : direction x h (X i) = h i := by
  rw [direction,lift,aeval_X]
  rfl

theorem direction_zero : direction x h 0 = 0 := by
  rw [direction,map_zero,snd_zero]

theorem direction_add : direction x h (p+q) = direction x h p + direction x h q := by
  rw [direction,map_add,snd_add]
  rfl

theorem direction_mul : direction x h (p*q) =
    eval x p * direction x h q + direction x h p * eval x q := by
  rw [direction,map_mul,snd_mul,lift_fst,lift_fst,MulOpposite.smul_eq_mul_unop]
  rfl

theorem direction_linear :
    ∃ D : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ v, D v = direction x v p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp [direction_C]⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun v ↦ by rw [LinearMap.add_apply,hf,hg,direction_add]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    refine ⟨eval x p • (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ) + x i • f,fun v ↦ ?_⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hf,direction_mul,
      direction_X,eval_X,mul_comm _ (x i)]
    rfl

def differential (F : κ → Polys ι) (x : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) :=
  LinearMap.pi fun i ↦ (direction_linear x (F i)).choose

theorem differential_apply (F : κ → Polys ι) (i : κ) :
    differential F x h i = direction x h (F i) :=
  (direction_linear x (F i)).choose_spec h

theorem mem_ker (F : κ → Polys ι) :
    h ∈ LinearMap.ker (differential F x) ↔ ∀ i, direction x h (F i) = 0 := by
  simp only [LinearMap.mem_ker,funext_iff,differential_apply,Pi.zero_apply]

end TerminalGeometry.Tangent

end

end PolynomialVariation

section PolynomialVelocity

/-! Calculus for the companion project's unbundled polynomial coordinates. -/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Tangent
variable {ι κ : Type} {x h : ι → ℂ}

/-- A polynomial function with prescribed derivative along h at x. -/
def Varies (x h : ι → ℂ) (f : (ι → ℂ) → ℂ) (v : ℂ) : Prop :=
  ∃ p : Polys ι, (∀ t, f t = MvPolynomial.eval t p) ∧ direction x h p = v

namespace Varies

variable {f g : (ι → ℂ) → ℂ} {a b : ℂ}

theorem unique (hf : Varies x h f a) (hg : Varies x h f b) : a = b := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  rw [MvPolynomial.funext (fun t ↦ (hp t).symm.trans (hq t))]

theorem congr (hf : Varies x h f a) (he : ∀ t, f t = g t) : Varies x h g a :=
  (funext he : f = g) ▸ hf

theorem const (a : ℂ) : Varies x h (fun _ ↦ a) 0 :=
  ⟨MvPolynomial.C a,fun _ ↦ (MvPolynomial.eval_C _).symm,direction_C x h a⟩

theorem coord (i : ι) : Varies x h (fun t ↦ t i) (h i) :=
  ⟨MvPolynomial.X i,fun _ ↦ (MvPolynomial.eval_X _).symm,direction_X x h i⟩

theorem add (hf : Varies x h f a) (hg : Varies x h g b) :
    Varies x h (fun t ↦ f t + g t) (a+b) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p+q,fun t ↦ by simp only [map_add,hp,hq],direction_add _ _ _ _⟩

theorem mul (hf : Varies x h f a) (hg : Varies x h g b) :
    Varies x h (fun t ↦ f t * g t) (f x * b + a * g x) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p*q,fun t ↦ by simp only [map_mul,hp,hq],by rw [direction_mul,hp,hq]⟩

theorem sum [Fintype κ] {F : (ι → ℂ) → κ → ℂ} {A : κ → ℂ}
    (hv : ∀ j, Varies x h (fun t ↦ F t j) (A j)) :
    Varies x h (fun t ↦ ∑ j, F t j) (∑ j, A j) := by
  classical
  suffices ∀ s : Finset κ, Varies x h (fun t ↦ ∑ j ∈ s, F t j) (∑ j ∈ s, A j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (h := h) 0)
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (hv j).add ih

theorem linear {d : ℕ} (v : Vec d) (f : Vec d →ₗ[ℂ] ℂ) :
    (∑ i, v i * f (basisVector i)) = f v := by
  have he : ∑ i, v i • basisVector i = v := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr v
  conv_rhs => rw [← he]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem apply_linear {d : ℕ} {u : (ι → ℂ) → Vec d} {v : Vec d}
    {L : (ι → ℂ) → Vec d →ₗ[ℂ] ℂ} {M : Vec d →ₗ[ℂ] ℂ}
    (hu : ∀ i, Varies x h (fun t ↦ u t i) (v i))
    (hL : ∀ i, Varies x h (fun t ↦ L t (basisVector i)) (M (basisVector i))) :
    Varies x h (fun t ↦ L t (u t)) (M (u x) + L x v) := by
  have hv := sum (F := fun t i ↦ u t i * L t (basisVector i))
    (A := fun i ↦ u x i * M (basisVector i) + v i * L x (basisVector i))
    (fun i ↦ (hu i).mul (hL i))
  simpa only [Finset.sum_add_distrib,linear] using hv

theorem law_apply {d : ℕ} {u v : (ι → ℂ) → Vec d} {u' v' : Vec d}
    {β : (ι → ℂ) → Law d} {β' : Law d}
    (hb : ∀ i, Varies x h (fun t ↦ lawCoordinates (β t) i) (lawCoordinates β' i))
    (hu : ∀ i, Varies x h (fun t ↦ u t i) (u' i))
    (hv : ∀ i, Varies x h (fun t ↦ v t i) (v' i))
    (k : Fin d) : Varies x h (fun t ↦ β t (u t) (v t) k)
      (β' (u x) (v x) k + β x (u x) v' k + β x u' (v x) k) := by
  let P : Vec d →ₗ[ℂ] ℂ := LinearMap.proj k
  refine apply_linear (L := fun t ↦ P.comp ((β t).flip (v t)))
    (M := P.comp (β'.flip (v x) + (β x).flip v')) hu ?_
  intro i
  exact apply_linear (L := fun t ↦ P.comp (β t (basisVector i)))
    (M := P.comp (β' (basisVector i))) hv (fun j ↦ hb (i,j,k))

theorem of_polyOn {U : (ι → ℂ) → κ → ℂ} (hg : PolyOn U g)
    (hu : ∀ j, Varies x h (fun t ↦ U t j) 0) : Varies x h g 0 := by
  obtain ⟨p,hp⟩ := hg
  suffices Varies x h (fun t ↦ MvPolynomial.eval (U t) p) 0 from
    this.congr fun t ↦ (hp t).symm
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (const (x := x) (h := h) c)
  | add p q hp hq => simpa only [map_add,add_zero] using hp.add hq
  | mul_X p j hp =>
    simpa only [map_mul,MvPolynomial.eval_X,mul_zero,zero_mul,add_zero] using hp.mul (hu j)

end Varies
end TerminalGeometry.Tangent

end

end PolynomialVelocity

section Orbit

/-!
# Orbit closure of radical products

All closures are Zariski closures in the tensor coordinates of the radical.
We use ideals of polynomial identities to avoid any implicit Euclidean topology.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry

variable {d : ℕ} {β γ δ : Law d}

abbrev LawPoly (d : ℕ) := MvPolynomial (LawIndex d) ℂ

def equations (S : Set (Law d)) : Ideal (LawPoly d) :=
  vanishingIdeal (lawCoordinates '' S)

theorem mem_equations {p : LawPoly d} {S : Set (Law d)} :
    p ∈ equations S ↔ ∀ β ∈ S, eval (lawCoordinates β) p = 0 := by
  simp only [equations, mem_vanishingIdeal_iff, Set.forall_mem_image]

def lawClosure (S : Set (Law d)) : Set (Law d) :=
  lawCoordinates ⁻¹' zeroLocus (equations S)

theorem mem_lawClosure {S : Set (Law d)} :
    β ∈ lawClosure S ↔ ∀ p ∈ equations S, eval (lawCoordinates β) p = 0 :=
  mem_zeroLocus_iff

theorem subset_lawClosure (S : Set (Law d)) : S ⊆ lawClosure S :=
  fun β hβ ↦ mem_lawClosure.mpr fun _ hp ↦ mem_equations.mp hp β hβ

theorem subset_lawClosure_iff {S T : Set (Law d)} :
    S ⊆ lawClosure T ↔ equations T ≤ equations S :=
  ⟨fun h _ hp ↦ mem_equations.mpr fun _ hb ↦ mem_lawClosure.mp (h hb) _ hp,
    fun h _ hb ↦ mem_lawClosure.mpr fun _ hp ↦ mem_equations.mp (h hp) _ hb⟩

theorem equations_anti : Antitone (equations (d := d)) :=
  fun _ _ h _ hp ↦ mem_equations.mpr fun _ hx ↦ mem_equations.mp hp _ (h hx)

@[simp] theorem equations_closure (S : Set (Law d)) :
    equations (lawClosure S) = equations S :=
  le_antisymm (equations_anti (subset_lawClosure S)) (subset_lawClosure_iff.mp Set.Subset.rfl)

theorem lawClosure_mono : Monotone (lawClosure (d := d)) :=
  fun _ _ h ↦ subset_lawClosure_iff.mpr (by rw [equations_closure]; exact equations_anti h)

/-- A polynomial map of the coordinates sends closure points to closure points. -/
theorem map_closure {e : ℕ} {S : Set (Law d)} {T : Set (Law e)}
    (f : Law d → Law e)
    (hf : ∀ i, PolyOn lawCoordinates (fun b ↦ lawCoordinates (f b) i))
    (h : Set.MapsTo f S T) : Set.MapsTo f (lawClosure S) (lawClosure T) := by
  intro b hb
  refine mem_lawClosure.mpr fun p hp ↦ ?_
  obtain ⟨q, hq⟩ := PolyOn.eval (y := fun b ↦ lawCoordinates (f b)) hf p
  exact (hq b).trans (mem_lawClosure.mp hb q (mem_equations.mpr fun a ha ↦
    (hq a).symm.trans (mem_equations.mp hp _ (h ha))))

/-- Transport of a product along a change of radical coordinates. -/
def transport (g : Vec d ≃ₗ[ℂ] Vec d) (b : Law d) : Law d :=
  (g.arrowCongr (g.arrowCongr g)) b

theorem transport_apply (g : Vec d ≃ₗ[ℂ] Vec d) (b : Law d) (x y : Vec d) :
    transport g b x y = g (b (g.symm x) (g.symm y)) := rfl

theorem transport_mem (g : Vec d ≃ₗ[ℂ] Vec d) (b : Law d) : transport g b ∈ lawOrbit b :=
  ⟨g, fun x y ↦ by rw [transport_apply, g.symm_apply_apply, g.symm_apply_apply]⟩

theorem transport_poly (g : Vec d ≃ₗ[ℂ] Vec d) (i : LawIndex d) :
    PolyOn lawCoordinates (fun b ↦ lawCoordinates (transport g b) i) := by
  obtain ⟨i, j, k⟩ := i
  exact PolyOn.linear_apply (u := fun b : Law d ↦ b (g.symm (basisVector i))
    (g.symm (basisVector j))) (PolyOn.law_apply (β := id)
    (u := fun _ ↦ g.symm (basisVector i)) (v := fun _ ↦ g.symm (basisVector j))
    (PolyOn.coord _) (fun _ ↦ PolyOn.const _ _) (fun _ ↦ PolyOn.const _ _)) g.toLinearMap k

theorem orbit_closure_invariant (h : γ ∈ lawClosure (lawOrbit β)) :
    lawOrbit γ ⊆ lawClosure (lawOrbit β) := by
  rintro δ ⟨g, hg⟩
  have he : transport g γ = δ := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply, hg, g.apply_symm_apply, g.apply_symm_apply]
  rw [← he]
  exact map_closure (transport g) (transport_poly g)
    (fun _ hx ↦ lawOrbit_trans hx (transport_mem g _)) h

/-- The first argument is the general law, the second its possible limit. -/
def Degenerates (β γ : Law d) : Prop := γ ∈ lawClosure (lawOrbit β)

theorem degenerates_iff : Degenerates β γ ↔ equations (lawOrbit β) ≤ equations (lawOrbit γ) :=
  ⟨fun h ↦ subset_lawClosure_iff.mp (orbit_closure_invariant h),
    fun h ↦ subset_lawClosure_iff.mpr h (lawOrbit_refl γ)⟩

theorem Degenerates.refl (β : Law d) : Degenerates β β := degenerates_iff.mpr le_rfl

theorem Degenerates.of_orbit (h : γ ∈ lawOrbit β) : Degenerates β γ :=
  subset_lawClosure _ h

theorem Degenerates.trans (h : Degenerates β γ) (k : Degenerates γ δ) : Degenerates β δ :=
  degenerates_iff.mpr ((degenerates_iff.mp h).trans (degenerates_iff.mp k))

/-- Two orbits specializing to one another coincide. The companion's common-component
lemma uses constructibility of polynomial images and applies to all products. -/
theorem Degenerates.antisymm (h : Degenerates β γ) (k : Degenerates γ β) :
    γ ∈ lawOrbit β := by
  have he := le_antisymm (degenerates_iff.mp h) (degenerates_iff.mp k)
  let J := vanishingIdeal ({lawCoordinates β} : Set (LawIndex d → ℂ))
  have hJ : equations (lawOrbit β) ≤ J := by
    intro p hp
    exact mem_vanishingIdeal_iff.mpr (by
      rintro _ rfl
      exact mem_equations.mp hp β (lawOrbit_refl β))
  haveI : J.IsPrime := by unfold J; infer_instance
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le hJ
  have hq : p ∈ (equations (lawOrbit γ)).minimalPrimes := he ▸ hp
  obtain ⟨_, hb, hc⟩ := lawOrbit_inter_of_common_minimalPrime β γ p hp hq
  exact lawOrbit_trans hb (lawOrbit_symm hc)

end TerminalGeometry

end

end Orbit

section OrbitPrime

/-!
# Irreducibility of an orbit

After clearing denominators by the adjugate, the orbit is the polynomial image
of a principal open set of matrices with an extra nonzero scalar coordinate.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace TerminalGeometry

variable {d : ℕ}

theorem equations_ne_top {S : Set (Law d)} (h : S.Nonempty) : equations S ≠ ⊤ := by
  obtain ⟨b, hb⟩ := h
  intro he
  have h1 : (1 : LawPoly d) ∈ equations S := by rw [he]; trivial
  exact one_ne_zero ((map_one _).symm.trans (mem_equations.mp h1 b hb))

/-- The polynomial image of a nonempty principal open is irreducible. -/
theorem prime_of_parametrization {ι : Type} {S : Set (Law d)}
    (hS : S.Nonempty) (f : (ι → ℂ) → Law d) (g : (ι → ℂ) → ℂ)
    (hf : ∀ i, PolyOn id (fun x ↦ lawCoordinates (f x) i)) (hg : PolyOn id g)
    (hs : ∀ x, g x ≠ 0 → f x ∈ S)
    (he : ∀ b ∈ S, ∃ x, g x ≠ 0 ∧ f x = b) : (equations S).IsPrime := by
  refine ⟨equations_ne_top hS, ?_⟩
  intro p q hpq
  obtain ⟨u, hu⟩ := PolyOn.eval (y := fun x ↦ lawCoordinates (f x)) hf p
  obtain ⟨v, hv⟩ := PolyOn.eval (y := fun x ↦ lawCoordinates (f x)) hf q
  change ∀ t, eval (lawCoordinates (f t)) p = eval t u at hu
  change ∀ t, eval (lawCoordinates (f t)) q = eval t v at hv
  obtain ⟨w, hw⟩ := hg
  have hw' : w ≠ 0 := by
    obtain ⟨b, hb⟩ := hS
    obtain ⟨x, hx, _⟩ := he b hb
    exact fun hz ↦ hx (by rw [hw, hz, map_zero])
  have h : u * v * w = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_mul, map_zero]
    by_cases hx : g x = 0
    · exact mul_eq_zero_of_right _ ((hw x).symm.trans hx)
    apply mul_eq_zero_of_left
    have hh := mem_equations.mp hpq _ (hs x hx)
    rwa [map_mul, hu, hv] at hh
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw') with h | h
  · left
    refine mem_equations.mpr fun b hb ↦ ?_
    obtain ⟨x, _, rfl⟩ := he b hb
    rw [hu, h, map_zero]
  · right
    refine mem_equations.mpr fun b hb ↦ ?_
    obtain ⟨x, _, rfl⟩ := he b hb
    rw [hv, h, map_zero]

namespace OrbitParam

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Param (d : ℕ) := (Fin d × Fin d ⊕ Unit) → ℂ

def mat (x : Param d) : Mat d := Matrix.of fun i j ↦ x (.inl (i,j))
def scalar (x : Param d) := x (.inr ())
def scale (x : Param d) := scalar x * (mat x).det ^ 2

def product (b : Law d) (x : Param d) : Law d :=
  let M := Matrix.toLin' (mat x)
  let A := Matrix.toLin' (mat x).adjugate
  scalar x • (((b.comp A).compl₂ A).compr₂ M)

theorem product_apply (b : Law d) (x : Param d) (u v : Vec d) :
    product b x u v = scalar x • Matrix.toLin' (mat x)
      (b (Matrix.toLin' (mat x).adjugate u) (Matrix.toLin' (mat x).adjugate v)) := rfl

theorem adj_apply (M : Mat d) (u : Vec d) :
    Matrix.toLin' M.adjugate (Matrix.toLin' M u) = M.det • u := by
  rw [← Matrix.toLin'_mul_apply, Matrix.adjugate_mul, map_smul, Matrix.toLin'_one]
  rfl

theorem product_matrix (b : Law d) (x : Param d) (u v : Vec d) :
    product b x (Matrix.toLin' (mat x) u) (Matrix.toLin' (mat x) v) =
      scale x • Matrix.toLin' (mat x) (b u v) := by
  rw [product_apply, adj_apply, adj_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, scale, sq]

theorem mem (b : Law d) (x : Param d) (hx : scale x ≠ 0) : product b x ∈ lawOrbit b := by
  let L := Matrix.toLin' (mat x)
  have hd : (mat x).det ≠ 0 := fun h ↦ hx (by simp [scale, h])
  have hi : Function.Injective L := by
    intro u v h
    apply smul_right_injective (Vec d) hd
    exact (adj_apply (mat x) u).symm.trans ((congrArg (Matrix.toLin' (mat x).adjugate) h).trans
      (adj_apply (mat x) v))
  let F := (scale x)⁻¹ • L
  have hinj : Function.Injective F := (smul_right_injective _ (inv_ne_zero hx)).comp hi
  refine ⟨LinearEquiv.ofBijective F ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, ?_⟩
  intro u v
  change (scale x)⁻¹ • L (b u v) = product b x ((scale x)⁻¹ • L u) ((scale x)⁻¹ • L v)
  unfold L
  rw [map_smul (product b x), LinearMap.smul_apply, map_smul, product_matrix, inv_smul_smul₀ hx]

theorem onto (b c : Law d) (h : c ∈ lawOrbit b) :
    ∃ x, scale x ≠ 0 ∧ product b x = c := by
  obtain ⟨g, hg⟩ := h
  let M := LinearMap.toMatrix' g.toLinearMap
  let x : Param d := Sum.elim (fun ij ↦ M ij.1 ij.2) (fun _ ↦ (M.det ^ 2)⁻¹)
  have hd : M.det ≠ 0 := by
    rw [show M = LinearMap.toMatrix' g.toLinearMap from rfl, LinearMap.det_toMatrix']
    exact g.isUnit_det'.ne_zero
  have hs : scale x = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hd)
  have hm : Matrix.toLin' (mat x) = g.toLinearMap := Matrix.toLin'_toMatrix' _
  refine ⟨x, hs.symm ▸ one_ne_zero, LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := g.surjective u
  obtain ⟨v, rfl⟩ := g.surjective v
  simpa only [hm, hs, one_smul, LinearEquiv.coe_coe, hg] using product_matrix b x u v

theorem mat_poly (i j : Fin d) : PolyOn id (fun x : Param d ↦ mat x i j) :=
  PolyOn.coord (id : Param d → Param d) (.inl (i,j))

theorem scale_poly : PolyOn id (scale (d := d)) :=
  (PolyOn.coord (id : Param d → Param d) (.inr ())).mul ((PolyOn.det (M := mat) mat_poly).pow 2)

theorem mul_poly (M : Param d → Mat d) (v : Param d → Vec d)
    (hm : ∀ i j, PolyOn id (fun x ↦ M x i j)) (hv : ∀ i, PolyOn id (fun x ↦ v x i))
    (i : Fin d) : PolyOn id (fun x ↦ Matrix.toLin' (M x) (v x) i) :=
  PolyOn.sum (f := fun x j ↦ M x i j * v x j) fun j ↦ (hm i j).mul (hv j)

theorem product_poly (b : Law d) (i : LawIndex d) :
    PolyOn id (fun x ↦ lawCoordinates (product b x) i) := by
  obtain ⟨i, j, k⟩ := i
  let a (i : Fin d) (x : Param d) := Matrix.toLin' (mat x).adjugate (basisVector i)
  have ha (i l : Fin d) : PolyOn id (fun x ↦ a i x l) :=
    mul_poly (fun x ↦ (mat x).adjugate) (fun _ ↦ basisVector i)
      (PolyOn.adjugate (M := mat) mat_poly) (fun _ ↦ PolyOn.const id _) l
  exact (PolyOn.coord (id : Param d → Param d) (.inr ())).mul
    (mul_poly mat (fun x ↦ b (a i x) (a j x)) mat_poly
      (PolyOn.law_apply (β := fun _ ↦ b) (u := a i) (v := a j)
        (fun _ ↦ PolyOn.const id _) (ha i) (ha j)) k)

end OrbitParam

open OrbitParam in
theorem orbit_prime (b : Law d) : (equations (lawOrbit b)).IsPrime :=
  prime_of_parametrization ⟨b, lawOrbit_refl b⟩ (product b) scale (product_poly b)
    scale_poly (mem b) (onto b)

end TerminalGeometry

end

end OrbitPrime

section OrbitVariation

/-!
# Differentiating change of basis

Differentiate the transport identity before solving it for the varied
product. This avoids differentiating the entries of the adjugate.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.OrbitParam
open Tangent

abbrev Slots (d : ℕ) := Fin d × Fin d ⊕ Unit
abbrev Endom (d : ℕ) := Vec d →ₗ[ℂ] Vec d

variable {d : ℕ}

def matrixMap (x : Param d) : Endom d := Matrix.toLin' (mat x)

def coefficients (b : Law d) (i : LawIndex d) : Polys (Slots d) :=
  (product_poly b i).choose

theorem coefficients_spec (b : Law d) (x : Param d) (i : LawIndex d) :
    lawCoordinates (product b x) i = MvPolynomial.eval x (coefficients b i) :=
  (product_poly b i).choose_spec x

def multiplier (d : ℕ) : Polys (Slots d) := (scale_poly (d := d)).choose

theorem multiplier_spec (x : Param d) : scale x = MvPolynomial.eval x (multiplier d) :=
  scale_poly.choose_spec x

def scaleRate (x : Param d) : Param d →ₗ[ℂ] ℂ :=
  (direction_linear x (multiplier d)).choose

theorem scale_varies (x h : Param d) : Varies x h scale (scaleRate x h) :=
  ⟨multiplier d,multiplier_spec,((direction_linear _ _).choose_spec h).symm⟩

def vertical (d : ℕ) (c : ℂ) : Param d := Sum.elim (fun _ ↦ 0) (fun _ ↦ c)

theorem vertical_zero (c : ℂ) : matrixMap (vertical d c) = 0 := by
  have he : mat (vertical d c) = 0 := Matrix.ext fun _ _ ↦ rfl
  rw [matrixMap,he,map_zero]

theorem scale_vertical (x : Param d) (c : ℂ) :
    scaleRate x (vertical d c) = c * (mat x).det ^ 2 := by
  let U := fun t : Param d ↦ fun i : Fin d × Fin d ↦ t (.inl i)
  have hp : PolyOn U (fun t ↦ (mat t).det ^ 2) :=
    (PolyOn.det (M := mat) fun i j ↦ PolyOn.coord U (i,j)).pow 2
  have hs : Varies x (vertical d c) scalar c := Varies.coord (ι := Slots d) (.inr ())
  have hm : Varies x (vertical d c) (fun t ↦ (mat t).det ^ 2) 0 :=
    Varies.of_polyOn hp (fun j ↦ Varies.coord (ι := Slots d) (.inl j))
  have he := (scale_varies x (vertical d c)).unique (hs.mul hm)
  simpa only [mul_zero,zero_add] using he

theorem mat_varies (x h : Param d) (u : Vec d) (i : Fin d) :
    Varies x h (fun t ↦ matrixMap t u i) (matrixMap h u i) := by
  have hv (j : Fin d) : Varies x h (fun t ↦ mat t i j * u j) (mat h i j * u j) := by
    have hg : Varies x h (fun t ↦ mat t i j) (mat h i j) := Varies.coord (ι := Slots d) (.inl (i,j))
    simpa only [mul_zero,zero_add] using hg.mul (Varies.const (u j))
  exact Varies.sum (F := fun t j ↦ mat t i j * u j) (A := fun j ↦ mat h i j * u j) hv

def lawRate (b : Law d) (x h : Param d) : Law d :=
  lawOfCoordinates (differential (coefficients b) x h)

theorem law_varies (b : Law d) (x h : Param d) (i : LawIndex d) :
    Varies x h (fun t ↦ lawCoordinates (product b t) i) (lawCoordinates (lawRate b x h) i) := by
  rw [lawRate,lawCoordinates_lawOfCoordinates,differential_apply]
  exact ⟨_,fun t ↦ coefficients_spec b t i,rfl⟩

theorem rate_identity (b : Law d) (x h : Param d) (u v : Vec d) :
    lawRate b x h (matrixMap x u) (matrixMap x v) +
      product b x (matrixMap x u) (matrixMap h v) +
      product b x (matrixMap h u) (matrixMap x v) =
      scale x • matrixMap h (b u v) + scaleRate x h • matrixMap x (b u v) := by
  funext k
  have hl := Varies.law_apply (β := product b) (β' := lawRate b x h)
    (u := fun t ↦ matrixMap t u) (v := fun t ↦ matrixMap t v)
    (law_varies b x h) (mat_varies x h u) (mat_varies x h v) k
  have hr := (scale_varies x h).mul (mat_varies x h (b u v) k)
  exact (hl.congr (g := fun t ↦ scale t * matrixMap t (b u v) k)
    (fun t ↦ congrFun (product_matrix b t u v) k)).unique hr

end TerminalGeometry.OrbitParam

end

end OrbitVariation

section OrbitFrame

/-!
# Endomorphisms in the tangent space of the parameter domain

At every point with nonzero multiplier the matrix part of a velocity
is arbitrary. Changing only the scalar coordinate changes the derivative
of the multiplier by an arbitrary scalar.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.OrbitParam

variable {d : ℕ} {x : Param d}

def matrixRate (d : ℕ) : Param d →ₗ[ℂ] Endom d where
  toFun := matrixMap
  map_add' a b := by
    have he : mat (a+b) = mat a + mat b := Matrix.ext fun _ _ ↦ rfl
    rw [matrixMap,he,map_add]
    rfl
  map_smul' c a := by
    have he : mat (c • a) = c • mat a := Matrix.ext fun _ _ ↦ rfl
    rw [matrixMap,he,map_smul]
    rfl

theorem determinant_ne (hx : scale x ≠ 0) : (mat x).det ≠ 0 :=
  fun h ↦ hx (by simp [scale,h])

theorem frame_bijective (hx : scale x ≠ 0) : Function.Bijective (matrixMap x) := by
  have hi : Function.Injective (matrixMap x) := by
    intro u v h
    apply smul_right_injective (Vec d) (determinant_ne hx)
    exact (adj_apply (mat x) u).symm.trans
      ((congrArg (Matrix.toLin' (mat x).adjugate) h).trans (adj_apply (mat x) v))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def frame (hx : scale x ≠ 0) : Vec d ≃ₗ[ℂ] Vec d :=
  LinearEquiv.ofBijective (matrixMap x) (frame_bijective hx)

def relative (hx : scale x ≠ 0) : Param d →ₗ[ℂ] Endom d :=
  (frame hx).symm.toLinearMap.compRight.comp (matrixRate d)

theorem frame_relative (hx : scale x ≠ 0) (h : Param d) (u : Vec d) :
    matrixMap x (relative hx h u) = matrixMap h u :=
  (frame hx).apply_symm_apply _

theorem relative_vertical (hx : scale x ≠ 0) (c : ℂ) :
    relative hx (vertical d c) = 0 := by
  apply LinearMap.ext
  intro v
  apply (frame_bijective hx).1
  rw [frame_relative,vertical_zero,LinearMap.zero_apply,map_zero]

theorem relative_surjective (hx : scale x ≠ 0) : Function.Surjective (relative hx) := by
  intro T
  let M := LinearMap.toMatrix' ((matrixMap x).comp T)
  let h : Param d := Sum.elim (fun p ↦ M p.1 p.2) (fun _ ↦ 0)
  have hm : matrixMap h = (matrixMap x).comp T := Matrix.toLin'_toMatrix' _
  refine ⟨h,LinearMap.ext fun u ↦ (frame_bijective hx).1 ?_⟩
  rw [frame_relative,hm,LinearMap.comp_apply]

def adjusted (hx : scale x ≠ 0) : Param d →ₗ[ℂ] Endom d :=
  scale x • relative hx - (scaleRate x).smulRight LinearMap.id

theorem adjusted_apply (hx : scale x ≠ 0) (h : Param d) :
    adjusted hx h = scale x • relative hx h - scaleRate x h • LinearMap.id := rfl

theorem adjusted_surjective (hx : scale x ≠ 0) : Function.Surjective (adjusted hx) := by
  intro T
  obtain ⟨h,hh⟩ := relative_surjective hx ((scale x)⁻¹ • T)
  let c := scaleRate x h / (mat x).det ^ 2
  have hc : scaleRate x (vertical d c) = scaleRate x h :=
    (scale_vertical x c).trans (div_mul_cancel₀ _ (pow_ne_zero 2 (determinant_ne hx)))
  exact ⟨h - vertical d c,by
    rw [adjusted_apply,map_sub,map_sub,relative_vertical,hc,sub_self,sub_zero,
      zero_smul,sub_zero,hh,smul_inv_smul₀ hx]⟩

end TerminalGeometry.OrbitParam

end

end OrbitFrame

section InfinitesimalOrbit

/-!
# The infinitesimal action on a bilinear law

For any bilinear law, the differential of the polynomial parametrization
has the same rank as the linear Leibniz equations on endomorphisms.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry
open OrbitParam

variable {d : ℕ}

def leibniz (b : Law d) : Endom d →ₗ[ℂ] Law d where
  toFun T := b.compr₂ T - b.comp T - b.compl₂ T
  map_add' A B := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change (A+B) (b u v) - b ((A+B) u) v - b u ((A+B) v) =
      A (b u v) - b (A u) v - b u (A v) + (B (b u v) - b (B u) v - b u (B v))
    simp only [LinearMap.add_apply,map_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change c • A (b u v) - b (c • A u) v - b u (c • A v) =
      c • (A (b u v) - b (A u) v - b u (A v))
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_sub,smul_sub]

theorem leibniz_apply (b : Law d) (T : Endom d) (u v : Vec d) :
    leibniz b T u v = T (b u v) - b (T u) v - b u (T v) := rfl

abbrev lawDerivations (b : Law d) := LinearMap.ker (leibniz b)

theorem mem_lawDerivations (b : Law d) (T : Endom d) :
    T ∈ lawDerivations b ↔ ∀ u v, T (b u v) = b (T u) v + b u (T v) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h u v
    have he : leibniz b T u v = 0 := by rw [h]; rfl
    rwa [leibniz_apply,sub_sub,sub_eq_zero] at he
  intro h
  exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
    rw [leibniz_apply,h,sub_sub,sub_self]
    rfl

namespace OrbitParam
open Tangent

variable {x : Param d}

theorem lawRate_apply (b : Law d) (hx : scale x ≠ 0) (h : Param d) (u v : Vec d) :
    lawRate b x h (matrixMap x u) (matrixMap x v) =
      matrixMap x (leibniz b (adjusted hx h) u v) := by
  have he := rate_identity b x h u v
  rw [← frame_relative hx h v,← frame_relative hx h u,← frame_relative hx h (b u v)] at he
  have hmul (r s : Vec d) :
      product b x (matrixMap x r) (matrixMap x s) = scale x • matrixMap x (b r s) :=
    product_matrix b x r s
  rw [hmul,hmul,← eq_sub_iff_add_eq,← eq_sub_iff_add_eq] at he
  rw [he,leibniz_apply,adjusted_apply]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
  abel

theorem rate_zero (b : Law d) (hx : scale x ≠ 0) (h : Param d) :
    lawRate b x h = 0 ↔ leibniz b (adjusted hx h) = 0 := by
  constructor
  · intro hz
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ (frame_bijective hx).1 ?_
    rw [← lawRate_apply b hx,hz]
    exact (map_zero _).symm
  intro hz
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨u,rfl⟩ := (frame_bijective hx).2 u
  obtain ⟨v,rfl⟩ := (frame_bijective hx).2 v
  rw [lawRate_apply b hx,hz]
  exact map_zero _

theorem rate_kernel (b : Law d) (hx : scale x ≠ 0) :
    LinearMap.ker (differential (coefficients b) x) =
      LinearMap.ker ((leibniz b).comp (adjusted hx)) := by
  ext h
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,← rate_zero]
  have he : lawCoordinates (lawRate b x h) = differential (coefficients b) x h :=
    lawCoordinates_lawOfCoordinates _
  rw [← he]
  exact ⟨fun hz ↦ lawCoordinates_injective (hz.trans (show lawCoordinates (0 : Law d) = 0 from rfl).symm),
    fun hz ↦ by rw [hz]; rfl⟩

theorem rate_rank (b : Law d) (hx : scale x ≠ 0) :
    finrank ℂ (LinearMap.range (differential (coefficients b) x)) =
      finrank ℂ (LinearMap.range (leibniz b)) := by
  have hh := (differential (coefficients b) x).finrank_range_add_finrank_ker
  have he := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := Param d)
    (V₂ := Law d) ((leibniz b).comp (adjusted hx))
  rw [rate_kernel b hx] at hh
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (adjusted_surjective hx))] at he
  exact Nat.add_right_cancel (hh.trans he.symm)

end OrbitParam
end TerminalGeometry

end

end InfinitesimalOrbit

section AlgebraicVariation

/-!
# Differentiating algebraic dependence in characteristic zero

A polynomial relation of least positive degree has nonzero derivative
at the given element. Away from the vanishing of that derivative, a
direction killing the coefficients also kills the algebraic element.
-/

noncomputable section
open Polynomial
namespace TerminalGeometry.Tangent

variable {ι κ R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem simple_relation [FaithfulSMul R A] [NoZeroSMulDivisors ℕ R]
    {a : A} (ha : IsAlgebraic R a) :
    ∃ p : R[X], aeval a p = 0 ∧ aeval a (derivative p) ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ p : R[X], p.natDegree = n ∧ p ≠ 0 ∧ aeval a p = 0 := by
    obtain ⟨p,hp,he⟩ := ha
    exact ⟨_,p,rfl,hp,he⟩
  obtain ⟨p,hdeg,hp,he⟩ := Nat.find_spec hex
  have hn : p.natDegree ≠ 0 := by
    intro h
    obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp h
    rw [Polynomial.aeval_C] at he
    have hr := (FaithfulSMul.algebraMap_injective R A) (he.trans (map_zero _).symm)
    exact hp (by rw [hr,map_zero])
  refine ⟨p,he,fun hh ↦ ?_⟩
  have hd := natDegree_derivative_lt hn
  rw [hdeg] at hd
  exact Nat.find_min hex hd ⟨_,rfl,fun h ↦ hn (natDegree_eq_zero_of_derivative_eq_zero h),hh⟩

variable (φ : A →+* Polys ι) (x h : ι → ℂ)

theorem direction_aeval (a : A)
    (hc : ∀ c : R, direction x h (φ (algebraMap R A c)) = 0) (p : R[X]) :
    direction x h (φ (aeval a p)) =
      MvPolynomial.eval x (φ (aeval a (derivative p))) * direction x h (φ a) := by
  induction p using Polynomial.induction_on with
  | C c => rw [derivative_C,Polynomial.aeval_C,hc,map_zero,map_zero,map_zero,zero_mul]
  | add p q hp hq =>
    rw [map_add,map_add,direction_add,hp,hq,map_add,map_add,map_add,map_add,add_mul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_mul,map_mul,
      direction_mul,ih]
    simp only [map_add,map_mul,Polynomial.aeval_X]
    ring

theorem uniform_algebraic [Finite κ] [FaithfulSMul R A] [NoZeroSMulDivisors ℕ R]
    (hi : Function.Injective φ) {f : κ → A} (ha : ∀ i, IsAlgebraic R (f i)) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 → ∀ h : ι → ℂ,
      (∀ c : R, direction x h (φ (algebraMap R A c)) = 0) →
      ∀ i, direction x h (φ (f i)) = 0 := by
  classical
  letI := Fintype.ofFinite κ
  choose p hp hd using fun i ↦ simple_relation (ha i)
  let q i := φ (aeval (f i) (derivative (p i)))
  refine ⟨∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ hh ↦
    hd i (hi (hh.trans (map_zero φ).symm))),?_⟩
  intro x hx h hc i
  rw [map_prod] at hx
  have hn := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
  apply (mul_eq_zero.mp _).resolve_left hn
  dsimp only [q]
  rw [← direction_aeval φ x h _ hc,hp,map_zero,direction_zero]

theorem direction_adjoin {S : Set A} {a : A} (ha : a ∈ Algebra.adjoin R S)
    (hc : ∀ c : R, direction x h (φ (algebraMap R A c)) = 0)
    (hs : ∀ t ∈ S, direction x h (φ t) = 0) :
    direction x h (φ a) = 0 := by
  induction ha using Algebra.adjoin_induction with
  | mem t ht => exact hs t ht
  | algebraMap c => exact hc c
  | add u v _ _ hu hv => rw [map_add,direction_add,hu,hv,zero_add]
  | mul u v _ _ hu hv => rw [map_mul,direction_mul,hu,hv,mul_zero,zero_mul,zero_add]

end TerminalGeometry.Tangent

end

end AlgebraicVariation

section GenericRank

/-!
# Generic rank of a polynomial map

Choose a transcendence basis of the coordinate algebra, then a
transcendence basis of the parameter ring over it. The former gives
an upper bound on the differential rank. The latter bounds its nullity.
-/

noncomputable section
open HilbertModality Algebra Module
namespace TerminalGeometry.Tangent

variable {ι κ τ R A : Type}

theorem uniform_basis [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A] [CharZero A]
    [Algebra R A] [Finite κ] (φ : A →+* Polys ι) (hi : Function.Injective φ)
    {b : τ → A} (hb : IsTranscendenceBasis R b) (f : κ → A) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 → ∀ h : ι → ℂ,
      (∀ c : R, direction x h (φ (algebraMap R A c)) = 0) →
      (∀ j, direction x h (φ (b j)) = 0) →
      ∀ i, direction x h (φ (f i)) = 0 := by
  obtain ⟨q,hq,h⟩ := uniform_algebraic (R := adjoin R (Set.range b)) φ hi
    (fun i ↦ hb.isAlgebraic.1 (f i))
  refine ⟨q,hq,fun x hx v hc hb' ↦ h x hx v ?_⟩
  intro c
  exact direction_adjoin φ x v c.property hc (by rintro _ ⟨j,rfl⟩; exact hb' j)

abbrev coords (F : κ → Polys ι) : Subalgebra ℂ (Polys ι) :=
  adjoin ℂ (Set.range F)

variable (F : κ → Polys ι)

theorem coords_finite [Finite κ] : Algebra.FiniteType ℂ (coords F) := by
  rw [coords,adjoin_range_eq_range_aeval]
  exact Algebra.FiniteType.of_surjective inferInstance _
    (AlgHom.rangeRestrict_surjective (MvPolynomial.aeval F))

theorem kills_coords (x h : ι → ℂ) (hv : h ∈ LinearMap.ker (differential F x)) :
    ∀ c : coords F, direction x h c.val = 0 := by
  intro c
  refine direction_adjoin (RingHom.id _) x h c.property (fun c ↦ direction_C x h c) ?_
  rintro _ ⟨j,rfl⟩
  exact (mem_ker x h F).mp hv j

variable [Fintype ι] [Finite κ]

theorem bound_rank [Fintype τ] {b : τ → coords F}
    (hb : IsTranscendenceBasis ℂ b) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      finrank ℂ (LinearMap.range (differential F x)) ≤ Fintype.card τ := by
  let f : κ → coords F := fun j ↦ ⟨F j,subset_adjoin (Set.mem_range_self j)⟩
  obtain ⟨q,hq,h⟩ := uniform_basis (coords F).val.toRingHom Subtype.val_injective hb f
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  let B := fun i ↦ (b i).val
  have hk : LinearMap.ker (differential B x) ≤ LinearMap.ker (differential F x) := by
    intro v hv
    exact (mem_ker x v F).mpr (h x hx v (fun c ↦ direction_C x v c) ((mem_ker x v B).mp hv))
  have := Submodule.finrank_mono hk
  have := (differential F x).finrank_range_add_finrank_ker
  have := (differential B x).finrank_range_add_finrank_ker
  have := Submodule.finrank_le (LinearMap.range (differential B x))
  rw [finrank_pi] at this
  omega

omit [Finite κ] in
theorem bound_nullity [Fintype τ] {b : τ → Polys ι}
    (hb : IsTranscendenceBasis (coords F) b) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      finrank ℂ (LinearMap.ker (differential F x)) ≤ Fintype.card τ := by
  obtain ⟨q,hq,h⟩ := uniform_basis (RingHom.id _) Function.injective_id hb
    (MvPolynomial.X (R := ℂ))
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  let L := (differential b x).domRestrict (LinearMap.ker (differential F x))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hh := h x hx v.val (kills_coords F x v.val v.property)
      ((mem_ker x v.val b).mp (LinearMap.mem_ker.mpr hv))
    exact Subtype.ext (funext fun i ↦ (direction_X x v.val i).symm.trans (hh i))
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The rank is the dimension of the coordinate algebra on a nonempty
principal open subset of the parameter space. -/
theorem generic_rank :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      ringKrullDim (coords F) =
        natDim (finrank ℂ (LinearMap.range (differential F x))) := by
  classical
  letI := coords_finite F
  obtain ⟨n,hd,hn⟩ := krull_trdeg (coords F)
  obtain ⟨τ,b,hb⟩ := exists_isTranscendenceBasis' ℂ (coords F)
  obtain ⟨σ,c,hc⟩ := exists_isTranscendenceBasis' (coords F) (Polys ι)
  have he : Cardinal.mk τ + Cardinal.mk σ = ↑(Fintype.card ι) := by
    rw [hb.cardinalMk_eq_trdeg,hc.cardinalMk_eq_trdeg,trdeg_add_eq ℂ (coords F)]
    exact (MvPolynomial.trdeg_of_isDomain.trans (Cardinal.lift_id _)).trans
      (Cardinal.mk_fintype ι)
  have ht : Finite τ := Cardinal.mk_lt_aleph0_iff.mp
    (Cardinal.lt_aleph0.mpr ⟨n,hb.cardinalMk_eq_trdeg.trans hn⟩)
  have hu : Finite σ := Cardinal.mk_lt_aleph0_iff.mp
    (lt_of_le_of_lt (le_add_self.trans_eq he) (Cardinal.lt_aleph0.mpr ⟨_,rfl⟩))
  letI := Fintype.ofFinite τ
  letI := Fintype.ofFinite σ
  have hτ : Fintype.card τ = n := by
    have hh := hb.cardinalMk_eq_trdeg.trans hn
    rw [Cardinal.mk_fintype] at hh
    exact_mod_cast hh
  have hσ : Fintype.card τ + Fintype.card σ = Fintype.card ι := by
    rw [Cardinal.mk_fintype,Cardinal.mk_fintype] at he
    exact_mod_cast he
  obtain ⟨p,hp,h₁⟩ := bound_rank F hb
  obtain ⟨q,hq,h₂⟩ := bound_nullity F hc
  refine ⟨p*q,mul_ne_zero hp hq,fun x hx ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  have := h₁ x hx.1
  have := h₂ x hx.2
  have := (differential F x).finrank_range_add_finrank_ker
  rw [finrank_pi] at this
  exact hd.trans (congrArg natDim (by omega))

end TerminalGeometry.Tangent

end

end GenericRank

section ImageRank

/-! The dimension of an image on a nonempty principal open set is
the rank of the differential at some point in that open set. -/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Tangent
open MvPolynomial

variable {ι κ : Type} (F : κ → Polys ι) (g : Polys ι)

/-- The value of a polynomial map in affine coordinates. -/
def value (F : κ → Polys ι) (x : ι → ℂ) := fun i ↦ MvPolynomial.eval x (F i)

theorem value_eval (x : ι → ℂ) (p : Polys κ) :
    MvPolynomial.eval (value F x) p = MvPolynomial.eval x (MvPolynomial.aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,MvPolynomial.eval_C]
    exact (MvPolynomial.eval_C _).symm
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add]
  | mul_X p i hp => rw [map_mul,hp,MvPolynomial.eval_X,map_mul,map_mul,MvPolynomial.aeval_X]; rfl

theorem image_ideal (hg : g ≠ 0) :
    vanishingIdeal (value F '' {x | MvPolynomial.eval x g ≠ 0}) =
      RingHom.ker (MvPolynomial.aeval F) := by
  ext p
  rw [mem_vanishingIdeal_iff,Set.forall_mem_image,RingHom.mem_ker]
  constructor
  · intro hp
    apply (mul_eq_zero.mp _).resolve_right hg
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero]
    by_cases hx : MvPolynomial.eval x g = 0
    · rw [hx,mul_zero]
    rw [← value_eval,hp hx,zero_mul]
  exact fun xh x _ ↦ by rw [value_eval,xh,map_zero]

theorem image_dim (hg : g ≠ 0) :
    affineDim (value F '' {x | MvPolynomial.eval x g ≠ 0}) =
      ringKrullDim (coords F) := by
  rw [affineDim,image_ideal F g hg,coords,Algebra.adjoin_range_eq_range_aeval]
  exact ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange _).toRingEquiv

theorem image_rank [Fintype ι] [Finite κ] (hg : g ≠ 0) :
    ∃ x, MvPolynomial.eval x g ≠ 0 ∧
      affineDim (value F '' {x | MvPolynomial.eval x g ≠ 0}) =
        natDim (finrank ℂ (LinearMap.range (differential F x))) := by
  obtain ⟨q,hq,h⟩ := generic_rank F
  obtain ⟨x,hx⟩ : ∃ x, MvPolynomial.eval x (q*g) ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero hq hg (MvPolynomial.funext fun x ↦ (hn x).trans (map_zero _).symm)
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨x,hx.2,(image_dim F g hg).trans (h x hx.1)⟩

end TerminalGeometry.Tangent

end

end ImageRank
