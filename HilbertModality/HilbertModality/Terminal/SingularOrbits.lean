import HilbertModality.Terminal.LawSpace
import HilbertModality.Terminal.SegreRealization
import HilbertModality.Terminal.SingularModels

section FourSingularModel

/-! The essential singular pencil of four variables in the radical basis u,v,w,z,p,q. -/
noncomputable section
open HilbertModality TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def product : Product 4 (Vec 2) :=
  LinearMap.mk₂ ℂ (fun a b ↦ ![a 0*b 1+a 1*b 0+a 3*b 3,a 0*b 2+a 2*b 0])
    (by intros; funext i; fin_cases i <;> simp <;> ring)
    (by intros; funext i; fin_cases i <;> simp <;> ring)
    (by intros; funext i; fin_cases i <;> simp <;> ring)
    (by intros; funext i; fin_cases i <;> simp <;> ring)

theorem product_symm (a b : Vec 4) : product a b = product b a := by
  funext i
  fin_cases i <;> simp [product] <;> ring

def model : Projection 4 2 := lift product product_symm

theorem tensor_model (a b : Vec 4) :
    tensor model a b = ![a 0*b 1+a 1*b 0+a 3*b 3,a 0*b 2+a 2*b 0] :=
  lift_mul product product_symm a b

theorem onto : Function.Surjective model := by
  intro u
  refine ⟨mul 4 ![1,0,0,0] ![0,u 0,u 1,0],?_⟩
  rw [← tensor_apply,tensor_model]
  funext i
  fin_cases i <;> simp

theorem essential : Function.Injective (tensor model) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have he (b : Vec 4) (i : Fin 2) : tensor model a b i = 0 := by rw [ha]; rfl
  have h₀ := he ![0,1,0,0] 0
  have h₁ := he ![1,0,0,0] 0
  have h₂ := he ![1,0,0,0] 1
  have h₃ := he ![0,0,0,1] 0
  simp [tensor_model] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem singular : Singular model := by
  have hl : Link (row₀ model) (row₁ model) ![0,0,1,0] ![0,1,0,0] := by
    constructor
    · apply LinearMap.ext
      intro a
      simp [row₀,Congruence.member_apply,tensor_model,RegularPencil.first]
    · apply LinearMap.ext
      intro a
      simp [row₁,Congruence.member_apply,tensor_model,RegularPencil.second]
    · apply LinearMap.ext
      intro a
      simp [row₀,row₁,Congruence.member_apply,tensor_model,RegularPencil.first,RegularPencil.second]
    · intro h
      have hh := DFunLike.congr_fun h ![1,0,0,0]
      simp [row₁,Congruence.member_apply,tensor_model,RegularPencil.second] at hh
  exact fun _ _ h ↦ hl.singular h

end TerminalGeometry.SingularPencil.FourVariables

end

end FourSingularModel

section MixedDeterminant

/-! The polar matrix restricted to any ternary subspace factors through three rows. -/
noncomputable section
open Matrix HilbertModality HilbertModality.Conics TerminalGeometry.Pencils TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def mixed (x : Fin 3 → Vec 4) (c d : ℂ) : Mat :=
  Matrix.of fun i j ↦ ![x j 0,c*x j 1+d*x j 2,x j 3] i

def core (c : ℂ) : Mat := !![0,2,0;2,0,0;0,0,2*c]

theorem mixed_entry (x : Fin 3 → Vec 4) (c d : ℂ) (i j : Fin 3) :
    ((mixed x c d)ᵀ * core c * mixed x c d) i j =
      2 * (c * (x i 0*x j 1 + x i 1*x j 0 + x i 3*x j 3) +
        d * (x i 0*x j 2 + x i 2*x j 0)) := by
  simp [mixed,core,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem mixed_linear (x : Fin 3 → Vec 4) (c d : ℂ) :
    (mixed x c d).det = c*(mixed x 1 0).det + d*(mixed x 0 1).det := by
  simp [Matrix.det_fin_three,mixed]
  ring

theorem mixed_det (x : Fin 3 → Vec 4) (c d : ℂ) :
    ((mixed x c d)ᵀ * core c * mixed x c d).det =
      (c*(mixed x 1 0).det+d*(mixed x 0 1).det)^2 * (-8*c) := by
  have h : (core c).det = -8*c := by
    simp [Matrix.det_fin_three,core]
    ring
  rw [det_mul,det_mul,det_transpose,h,mixed_linear x c d]
  ring

end TerminalGeometry.SingularPencil.FourVariables

end

end MixedDeterminant

section TernaryRestriction

/-! The ternary determinant cubic has a repeated factor for every rectangular change. -/
noncomputable section
open Matrix HilbertModality HilbertModality.Conics TerminalGeometry.Pencils TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def ternary (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) :=
  outputFamily (law (pull model f g))

def combine (g : Module.End ℂ (Vec 2)) (a b : ℂ) : Module.Dual ℂ (Vec 2) :=
  (a • RegularPencil.first + b • RegularPencil.second : Module.Dual ℂ (Vec 2)).comp g

theorem combine_apply (g : Module.End ℂ (Vec 2)) (a b : ℂ) (x : Vec 2) :
    combine g a b x = a * g x 0 + b * g x 1 := rfl

theorem pull_form (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) (a b : ℂ) (w : V) :
    form a b w (ternary f g) =
      combine g a b (tensor model (f (coords.symm w)) (f (coords.symm w))) := by
  unfold form ternary outputFamily
  dsimp only
  rw [law_tensor,Quad.front_left,Quad.back_right,tensor_pull]
  rfl

theorem pull_polar (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) (a b : ℂ) (v w : V) :
    Pencils.polar a b v w (ternary f g) =
      2 * combine g a b (tensor model (f (coords.symm v)) (f (coords.symm w))) := by
  simp only [Pencils.polar,pull_form,map_add,LinearMap.add_apply]
  rw [tensor_symm model (f (coords.symm w)) (f (coords.symm v))]
  ring

def samples (f : Vec 3 →ₗ[ℂ] Vec 4) (i : Fin 3) :=
  f (coords.symm (![Pencils.X,Pencils.Y,Pencils.Z] i))

theorem gram_pull (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) (a b : ℂ) :
    let c := combine g a b ![1,0]
    let d := combine g a b ![0,1]
    gram a b (ternary f g) = (mixed (samples f) c d)ᵀ * core c * mixed (samples f) c d := by
  dsimp only
  apply Matrix.ext
  intro i j
  rw [mixed_entry,gram,Matrix.of_apply,pull_polar,expand_pair,tensor_model]
  simp only [samples,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem repeated (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) :
    ∃ p q r s : ℂ, ∀ a b, detAt a b (ternary f g) = (a*p+b*q)^2*(a*r+b*s) := by
  let P := (mixed (samples f) 1 0).det
  let Q := (mixed (samples f) 0 1).det
  refine ⟨g ![1,0] 0*P+g ![0,1] 0*Q,g ![1,0] 1*P+g ![0,1] 1*Q,
    -8*g ![1,0] 0,-8*g ![1,0] 1,fun a b ↦ ?_⟩
  rw [detAt,gram_pull,mixed_det,combine_apply,combine_apply]
  unfold P Q
  ring

end TerminalGeometry.SingularPencil.FourVariables

end

end TernaryRestriction

section Compressed

/-!
# Compression to the symmetric square

Insert fixed lifts of the generators and read off coordinates in the
square of the radical. A surjective compression preserves the class.
The two changes of coordinates are complementary blocks of mutually
inverse matrices, so the second being invertible forces the first to
be invertible as well.
-/

noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q : ℕ}

def compressed (n q : ℕ) (z : Law (n+q)) : Projection n q :=
  let f := (z.compl₁₂ (left n q) (left n q)).compr₂ (back n q)
  lift ((2:ℂ)⁻¹ • (f+f.flip)) fun a b ↦ by
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,add_comm]

theorem compressed_sq (z : Law (n+q)) (x) :
    compressed n q z (mul n x x) = back n q (z (left n q x) (left n q x)) := by
  simp only [compressed,lift_mul,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.flip_apply,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply]
  rw [← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem compressed_poly (n q : ℕ) (x : Space n) (i : Fin q) :
    PolyOn lawCoordinates (fun z ↦ compressed n q z x i) := by
  let C : Law (n+q) →ₗ[ℂ] Projection n q :=
    { toFun := compressed n q
      map_add' := by
        intro a b
        apply squares_ext
        intro y
        simp [compressed_sq]
      map_smul' := by
        intro a b
        apply squares_ext
        intro y
        simp [compressed_sq] }
  exact law_linear ((LinearMap.proj i).comp ((LinearMap.applyₗ x).comp C))

theorem compressed_law (A : Projection n q) : compressed n q (law A) = A := by
  apply squares_ext
  intro y
  rw [compressed_sq,law_apply,front_left,back_right]

/-- Both diagonal blocks are invertible once compression has full rank.
They are complementary blocks of mutually inverse matrices. -/
theorem compressed_ker_iff {A : Projection n q} {z} (hz : z ∈ lawOrbit (law A))
    (hs : Function.Surjective (compressed n q z)) :
    ∃ g : Vec n ≃ₗ[ℂ] Vec n, ∀ x, compressed n q z x = 0 ↔ A (act g x) = 0 := by
  obtain ⟨g,hg⟩ := hz
  let G := (front n q).comp (g.symm.toLinearMap.comp (left n q))
  let H := (back n q).comp (g.toLinearMap.comp (right n q))
  have he : compressed n q z = H.comp (A.comp (symMap G)) := by
    apply squares_ext
    intro x
    have hu (u) : z u u = g (law A (g.symm u) (g.symm u)) := by
      rw [hg,g.apply_symm_apply]
    simp only [compressed_sq,hu,law_apply,LinearMap.comp_apply,symMap_mul]
    rfl
  have hi : Function.Injective H := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨A (symMap G x),by rw [he];rfl⟩
  have hj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    let v := g.symm (left n q x)
    have hv := decompose n q v
    rw [show front n q v = 0 from hx,map_zero,zero_add] at hv
    have hw : g (right n q (back n q v)) = left n q x := by
      rw [hv];exact g.apply_symm_apply _
    have hb : back n q v = 0 := by
      apply hi
      rw [map_zero]
      change back n q (g (right n q (back n q v))) = 0
      rw [hw,back_left]
    rw [hb,map_zero,map_zero] at hw
    rw [← front_left n q x,← hw,map_zero]
  refine ⟨LinearEquiv.ofBijective G ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩,fun x ↦ ?_⟩
  rw [he,LinearMap.comp_apply,map_eq_zero_iff H hi]
  rfl

theorem compressed_section {z : Law (n+q)} (hz : z ∈ X [1,n,q])
    (hs : Function.Surjective (compressed n q z)) : law (compressed n q z) ∈ lawOrbit z := by
  obtain ⟨A,ha,ho⟩ := exists_projection hz
  obtain ⟨g,hg⟩ := compressed_ker_iff ho hs
  exact lawOrbit_symm (lawOrbit_trans (orbit_of_ker hs ha g hg) ho)

end TerminalGeometry.SymSq

end

end Compressed

section DualChart

/-!
# A polynomial chart for complementary quadratic relations

Each row of the dual output map is a relation of the original product.
Move those relations by the polynomial projection to the moving kernel.
The resulting map gives the annihilator on the open where the two
projections remain surjective.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.SymSq

variable {n q r d : ℕ}

theorem poly_laws (F : Law d → Projection n q)
    (hf : ∀ w i, PolyOn lawCoordinates (fun z ↦ F z w i)) (j : LawIndex (n+q)) :
    PolyOn lawCoordinates (fun z ↦ lawCoordinates (law (F z)) j) := by
  obtain ⟨p,hp⟩ := Quad.law_poly n q j
  exact (PolyOn.eval (y := fun z ↦ entries (F z)) (fun i ↦ hf _ _) p).congr
    fun z ↦ (hp _).symm

theorem dual_chart {A : Projection n q} {B : Projection n r}
    (ha : Function.Surjective A) (hb : Function.Surjective B)
    (hk : LinearMap.ker B = perp (LinearMap.ker A)) :
    ∃ F : Law (n+q) → Projection n r,
      (∀ w i, PolyOn lawCoordinates (fun z ↦ F z w i)) ∧ F (law A) = B ∧
      ∀ z, Function.Surjective (compressed n q z) → Function.Surjective (F z) →
        LinearMap.ker (F z) = perp (LinearMap.ker (compressed n q z)) := by
  let v := fun i : Fin r ↦ (polar n).symm ((LinearMap.proj i).comp B)
  have hv (i : Fin r) (w) : polar n (v i) w = B w i := by
    unfold v
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hvk (i : Fin r) : v i ∈ LinearMap.ker A := by
    rw [← perp_perp (LinearMap.ker A),← hk,mem_perp]
    intro w hw
    rw [hv,LinearMap.mem_ker.mp hw]
    rfl
  obtain ⟨Q,hQ,h0,hker⟩ := move_surjective_kernel (compressed n q)
    (compressed_poly n q) (law A) (by rw [compressed_law];exact ha)
  rw [compressed_law] at h0
  let F := fun z ↦ LinearMap.pi (fun i ↦ polar n (Q z (v i)))
  refine ⟨F,?_,?_,?_⟩
  · intro w i
    exact hQ (v i) ((LinearMap.applyₗ w).comp (polar n).toLinearMap)
  · refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    change polar n (Q (law A) (v i)) w = _
    rw [h0 _ (hvk i),hv]
  intro z hs ht
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro w hw
    apply LinearMap.mem_ker.mpr
    funext i
    change polar n (Q z (v i)) w = 0
    rw [polar_symm]
    apply (mem_perp _ _).mp hw
    rcases hker z with hz|⟨_,hz⟩
    · rw [hz];exact Submodule.zero_mem _
    exact hz _
  have hx := dim_perp (LinearMap.ker A)
  rw [← hk] at hx
  have := dim_perp (LinearMap.ker (compressed n q z))
  have := ker_dim ha
  have := ker_dim hb
  have := ker_dim hs
  have := ker_dim ht
  omega

end TerminalGeometry.SymSq

end

end DualChart

section DualTopology

/-!
# Homeomorphism of unmarked spaces of complementary quadratic quotients

Continuity is proved before specialization. This transfers the closures
of arbitrary unions of orbits, including those without a dense class.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.SymSq

variable {n q r : ℕ}

theorem dual_polynomial (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Moduli.LocallyPolynomial (dualClass hn hr hs) := by
  apply Moduli.locallyPolynomial_of_representatives
  intro a
  obtain ⟨A,B,hA,hB,hk⟩ := dual_spec hn hr hs a
  obtain ⟨F,hF,h0,hker⟩ := dual_chart (surj_of_orbit hA) (surj_of_orbit hB) hk
  obtain ⟨p,hp,h₁⟩ := surjective_test (b := law A) (compressed n q) (compressed_poly n q)
    (by rw [compressed_law];exact surj_of_orbit hA)
  obtain ⟨u,hu,h₂⟩ := surjective_test (b := law A) F hF (by rw [h0];exact surj_of_orbit hB)
  refine ⟨⟨p*u,fun z ↦ law (F z),poly_laws F hF,?_⟩,law A,hA,?_⟩
  · intro c z ho ht
    change MvPolynomial.eval (lawCoordinates z) (p*u) ≠ 0 at ht
    rw [map_mul,mul_ne_zero_iff] at ht
    have hT := h₂ z ht.2
    let y : Locus [1,n,r] := ⟨law (F z),mem hn hr hT⟩
    have he : dualClass hn hr hs c = ofLaw y := by
      refine (dual_eq_iff _ _ _).mpr
        ⟨compressed n q z,F z,?_,law_in_orbit y,hker z (h₁ z ht.1) hT⟩
      exact lawOrbit_trans ho (compressed_section (orbit_subset c ho) (h₁ z ht.1))
    exact (eq_ofLaw_iff _ y).mp he
  · change MvPolynomial.eval (lawCoordinates (law A)) (p*u) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hu

theorem dual_continuous (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Continuous (dualClass hn hr hs) := (dual_polynomial hn hr hs).continuous

def dualHomeomorph (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Classes [1,n,q] ≃ₜ Classes [1,n,r] :=
  ⟨dualEquiv hn hq hr hs,dual_continuous hn hr hs,
    dual_continuous hn hq ((Nat.add_comm r q).trans hs)⟩

theorem dual_closure (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (S : Set (Classes [1,n,q])) :
    dualClass hn hr hs '' closure S = closure (dualClass hn hr hs '' S) :=
  (dualHomeomorph hn hq hr hs).image_closure S

def dualOrderIso (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Classes [1,n,q] ≃o Classes [1,n,r] where
  toEquiv := dualEquiv hn hq hr hs
  map_rel_iff' := by
    intro a b
    let e := dualHomeomorph hn hq hr hs
    change e a ≤ e b ↔ a ≤ b
    rw [← Moduli.specializes_iff,← Moduli.specializes_iff]
    exact ⟨fun h ↦ by simpa only [Homeomorph.symm_apply_apply] using h.map e.symm.continuous,
      fun h ↦ h.map e.continuous⟩

end TerminalGeometry.SymSq

end

end DualTopology

section FourSingularClass

/-! The resulting isomorphism classes on both sides of quadratic duality. -/
noncomputable section
open HilbertModality TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def point : Classes [1,4,2] := ofLaw ⟨law model,mem (by decide) (by decide) onto⟩

theorem representative : law model ∈ orbit point :=
  law_in_orbit (H := [1,4,2]) ⟨law model,mem (by decide) (by decide) onto⟩

def polar : Classes [1,4,2] ≃o Classes [1,4,8] :=
  dualOrderIso (by decide) (by decide) (by decide) (by decide)

theorem polar_pair (a : Classes [1,4,2]) : DualPair a (polar a) :=
  dual_spec (by decide) (by decide) (by decide) _

theorem point_iff (a : Classes [1,4,2]) :
    a = point ↔ ∃ A : Projection 4 2,
      law A ∈ orbit a ∧ Singular A ∧ Function.Injective (tensor A) := by
  constructor
  · rintro rfl
    exact ⟨model,representative,singular,essential⟩
  rintro ⟨A,ha,h,hi⟩
  exact unique (Or.inr rfl) ha representative h singular hi essential

theorem polar_iff (b : Classes [1,4,8]) :
    b = polar point ↔ ∃ (a : Classes [1,4,2]) (A : Projection 4 2),
      DualPair a b ∧ law A ∈ orbit a ∧ Singular A ∧ Function.Injective (tensor A) := by
  constructor
  · rintro rfl
    exact ⟨point,model,polar_pair _,representative,singular,essential⟩
  rintro ⟨a,A,ha,hA,h,hi⟩
  exact dual_unique ha (polar_pair point) (Or.inr rfl) hA representative h singular hi essential

end TerminalGeometry.SingularPencil.FourVariables

end

end FourSingularClass

section SplitGenerators

/-! Changing the number of inputs by a split surjection. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

theorem split_over {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (h : finrank ℂ W ≤ finrank ℂ V) :
    ∃ (f : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V), ∀ x, f (s x) = x := by
  let Z := Vec (finrank ℂ V - finrank ℂ W)
  have he : finrank ℂ V = finrank ℂ (W × Z) := by
    rw [finrank_prod,show finrank ℂ Z = finrank ℂ V - finrank ℂ W by simp [Z,Vec]]
    omega
  let g := LinearEquiv.ofFinrankEq (R := ℂ) (M := V) (M' := W × Z) he
  refine ⟨(LinearMap.fst ℂ W Z).comp g.toLinearMap,
    g.symm.toLinearMap.comp (LinearMap.inl ℂ W Z),fun x ↦ ?_⟩
  change (g (g.symm (x,0))).1 = _
  rw [g.apply_symm_apply]

theorem surj_of_pull {f : Vec m →ₗ[ℂ] Vec n}
    (h : Function.Surjective (pull A f LinearMap.id)) : Function.Surjective A := by
  rw [← LinearMap.dualMap_injective_iff,injective_iff_map_eq_zero]
  intro l hl
  apply (LinearMap.dualMap_injective_iff.mpr h)
  rw [map_zero]
  change l.comp (pull A f LinearMap.id) = 0
  apply hom_ext
  intro x y
  rw [LinearMap.comp_apply,← tensor_apply,tensor_pull,LinearMap.id_apply]
  exact DFunLike.congr_fun hl _

structure Mutual (A : Projection n q) (B : Projection m p) : Prop where
  forward : Restricts A B
  backward : Restricts B A

theorem Mutual.symm (h : Mutual A B) : Mutual B A := ⟨h.backward,h.forward⟩

theorem Mutual.trans (h : Mutual A B) (k : Mutual B C) : Mutual A C :=
  ⟨h.forward.trans k.forward,k.backward.trans h.backward⟩

theorem pull_back (A : Projection n q) {f : Vec m →ₗ[ℂ] Vec n} {u : Vec n →ₗ[ℂ] Vec m}
    (h : ∀ x, f (u x) = x) : pull (pull A f LinearMap.id) u LinearMap.id = A := by
  rw [pull_comp,show f.comp u = LinearMap.id from LinearMap.ext h]
  exact pull_id A

theorem split_mutual (A : Projection n q) {f : Vec m →ₗ[ℂ] Vec n} {u : Vec n →ₗ[ℂ] Vec m}
    (h : ∀ x, f (u x) = x) : Mutual A (pull A f LinearMap.id) := by
  refine ⟨Restricts.of_pull _ _ _,?_⟩
  simpa only [pull_back A h] using Restricts.of_pull (pull A f LinearMap.id) u LinearMap.id

theorem split_surj {f : Vec m →ₗ[ℂ] Vec n} {u : Vec n →ₗ[ℂ] Vec m}
    (ha : Function.Surjective A) (h : ∀ x, f (u x) = x) :
    Function.Surjective (pull A f LinearMap.id) :=
  surj_of_pull (f := u) (by rwa [pull_back A h])

end TerminalGeometry.SymSq

end

end SplitGenerators

section AdjoinGenerators

/-! Adding zero rows and columns embeds the actual specialization order. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

theorem rank_pull {f : Vec m →ₗ[ℂ] Vec n} (hf : Function.Surjective f) :
    finrank ℂ (LinearMap.range (tensor (pull A f LinearMap.id))) =
    finrank ℂ (LinearMap.range (tensor A)) := by
  let F := (tensor A).comp f
  have hk : LinearMap.ker (tensor (pull A f LinearMap.id)) = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨z,rfl⟩ := hf y
      have hz := DFunLike.congr_fun h z
      rw [tensor_pull] at hz
      exact hz
    intro h
    refine LinearMap.ext fun y ↦ ?_
    rw [tensor_pull]
    exact DFunLike.congr_fun h (f y)
  have he := (tensor (pull A f LinearMap.id)).finrank_range_add_finrank_ker
  rw [hk,← F.finrank_range_add_finrank_ker] at he
  have hr : LinearMap.range F = LinearMap.range (tensor A) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)
  rw [hr] at he
  exact Nat.add_right_cancel he

def Adds (a : Classes [1,n,q]) (b : Classes [1,m,q]) :=
  ∃ (A : Projection n q) (B : Projection m q), law A ∈ orbit a ∧ law B ∈ orbit b ∧ Mutual A B

theorem Adds.any {c : Classes [1,m,q]} {B : Projection m q} (h : Adds a c)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit c) : Mutual A B := by
  obtain ⟨P,Q,hP,hQ,hpq⟩ := h
  exact ⟨((le_restricts ha hP).mp le_rfl).trans
    (hpq.forward.trans ((le_restricts hQ hb).mp le_rfl)),
    ((le_restricts hb hQ).mp le_rfl).trans
      (hpq.backward.trans ((le_restricts hP ha).mp le_rfl))⟩

theorem Adds.compare {u v : Classes [1,m,q]} (h : Adds a u) (k : Adds b v) :
    u ≤ v ↔ a ≤ b := by
  obtain ⟨A,U,ha,hu,h₁⟩ := h
  obtain ⟨B,V,hb,hv,h₂⟩ := k
  rw [le_restricts hv hu,le_restricts hb ha]
  exact ⟨fun t ↦ h₂.forward.trans (t.trans h₁.backward),
    fun t ↦ h₂.backward.trans (t.trans h₁.forward)⟩

theorem extend_exists (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) (a : Classes [1,n,q]) :
    ∃ b : Classes [1,m,q], Adds a b ∧ activeDim b = activeDim a := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  obtain ⟨f,u,h⟩ := split_over (show finrank ℂ (Vec n) ≤ finrank ℂ (Vec m)
    by simpa [Vec] using hm)
  let z : Locus [1,m,q] := ⟨law (pull A f LinearMap.id),
    mem (hn.trans_le hm) hq (split_surj (surj_of_orbit ha) h)⟩
  have hb : law (pull A f LinearMap.id) ∈ orbit (ofLaw z) := law_in_orbit z
  refine ⟨ofLaw z,⟨A,_,ha,hb,split_mutual A h⟩,?_⟩
  rw [active_rank hb,active_rank ha]
  exact rank_pull (show Function.Surjective f from fun x ↦ ⟨_,h x⟩)

def adjoin (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) :
    Classes [1,n,q] ↪o Classes [1,m,q] :=
  OrderEmbedding.ofMapLEIff (fun a ↦ (extend_exists hn hq hm a).choose) fun a b ↦
    (extend_exists hn hq hm a).choose_spec.1.compare (extend_exists hn hq hm b).choose_spec.1

theorem adjoin_spec (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) (a : Classes [1,n,q]) :
    Adds a (adjoin hn hq hm a) ∧ activeDim (adjoin hn hq hm a) = activeDim a :=
  (extend_exists hn hq hm a).choose_spec

end TerminalGeometry.SymSq

end

end AdjoinGenerators

section AdjoinImage

/-! The image consists exactly of systems of bounded active dimension. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

theorem split_map {V : Type} [AddCommGroup V] [Module ℂ V] (T : Vec m →ₗ[ℂ] V)
    (hr : finrank ℂ (LinearMap.range T) ≤ n) :
    ∃ (f : Vec m →ₗ[ℂ] Vec n) (u : Vec n →ₗ[ℂ] Vec m), ∀ x, T (u (f x)) = T x := by
  obtain ⟨p,i,hi⟩ := split_over (show finrank ℂ (LinearMap.range T) ≤ finrank ℂ (Vec n)
    by rw [show finrank ℂ (Vec n) = n by simp [Vec]]; exact hr)
  obtain ⟨s,hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  refine ⟨i.comp T.rangeRestrict,s.comp p,fun x ↦ ?_⟩
  change T (s (p (i (T.rangeRestrict x)))) = T x
  rw [hi]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict x))

theorem reduce_inputs (A : Projection m q)
    (hr : finrank ℂ (LinearMap.range (tensor A)) ≤ n) :
    ∃ (f : Vec m →ₗ[ℂ] Vec n) (u : Vec n →ₗ[ℂ] Vec m),
      pull (pull A u LinearMap.id) f LinearMap.id = A := by
  obtain ⟨f,u,ht⟩ := split_map (tensor A) hr
  refine ⟨f,u,?_⟩
  apply hom_ext
  intro x y
  change tensor (pull (pull A u LinearMap.id) f LinearMap.id) x y = tensor A x y
  rw [tensor_pull,tensor_pull,LinearMap.id_apply,LinearMap.id_apply,ht,tensor_symm A x,ht,
    tensor_symm]

variable (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m)

theorem Adds.eq {c : Classes [1,m,q]} (h : Adds a c) : adjoin hn hq hm a = c :=
  le_antisymm (((adjoin_spec hn hq hm a).1.compare h).mpr le_rfl)
    ((h.compare (adjoin_spec hn hq hm a).1).mpr le_rfl)

theorem adjoin_range (c : Classes [1,m,q]) :
    c ∈ Set.range (adjoin hn hq hm) ↔ activeDim c ≤ n := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [(adjoin_spec hn hq hm a).2]
    exact active_le _
  intro hc
  obtain ⟨P,hP⟩ := projection_in_orbit c
  rw [active_rank hP] at hc
  obtain ⟨f,u,hu⟩ := reduce_inputs P hc
  let A := pull P u LinearMap.id
  have ha : Function.Surjective A := surj_of_pull (f := f) (by rw [hu]; exact surj_of_orbit hP)
  let z : Locus [1,n,q] := ⟨law A,mem hn hq ha⟩
  have h : Mutual A P := ⟨by simpa only [show pull A f LinearMap.id = P from hu] using Restricts.of_pull A f LinearMap.id,
    Restricts.of_pull P u LinearMap.id⟩
  exact ⟨ofLaw z,Adds.eq hn hq hm ⟨A,P,law_in_orbit z,hP,h⟩⟩

theorem adjoin_lower : IsLowerSet (Set.range (adjoin hn hq hm)) := by
  intro a b h ha
  exact (adjoin_range hn hq hm b).mpr ((active_mono h).trans ((adjoin_range hn hq hm a).mp ha))

theorem adjoin_arrow (a b : Classes [1,n,q]) :
    Arrow (adjoin hn hq hm a) (adjoin hn hq hm b) ↔ Arrow a b := by
  let f := adjoin hn hq hm
  constructor
  · rintro ⟨h,he⟩
    exact ⟨f.lt_iff_lt.mp h,fun _ hu hv ↦ he (f.lt_iff_lt.mpr hu) (f.lt_iff_lt.mpr hv)⟩
  rintro ⟨h,he⟩
  refine ⟨f.lt_iff_lt.mpr h,?_⟩
  intro c hu hv
  obtain ⟨d,rfl⟩ := adjoin_lower hn hq hm hv.le (Set.mem_range_self a)
  exact he (f.lt_iff_lt.mp hu) (f.lt_iff_lt.mp hv)

end TerminalGeometry.SymSq

end

end AdjoinImage

section CommonRadical

/-! Which pencils have a common radical, and how to compare them to the essential one. -/
noncomputable section
open HilbertModality HilbertModality.Conics TerminalGeometry.Pencils TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def extend : Classes [1,3,2] ↪o Classes [1,4,2] :=
  adjoin (by decide) (by decide) (by decide)

def old (i : Fin 8) : Classes [1,4,2] :=
  extend (outputDiagram (Fixed.pencils.enum i))

theorem old_le (i j : Fin 8) :
    old i ≤ old j ↔ Fixed.pencils.enum i ≤ Fixed.pencils.enum j := by
  rw [old,old,OrderEmbedding.le_iff_le,OrderIso.le_iff_le]

theorem old_iff (a : Classes [1,4,2]) :
    (∃ i : Fin 8, a = old i) ↔ activeDim a ≤ 3 := by
  rw [← adjoin_range (n := 3) (by decide) (by decide) (by decide)]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨c,rfl⟩
  obtain ⟨i,rfl⟩ := outputDiagram.surjective c
  exact ⟨i.idx,rfl⟩

theorem essential_not_le (i : Fin 8) : ¬ point ≤ old i := by
  have h := (old_iff (old i)).mp ⟨i,rfl⟩
  intro he
  have ha := (active_mono he).trans h
  rw [(active_full representative).mpr essential] at ha
  omega

theorem old_test {i : Fin 8} {P : Projection 3 2}
    (hp : law P ∈ orbit (outputDiagram (Fixed.pencils.enum i))) :
    old i ≤ point ↔ Restricts model P := by
  obtain ⟨A,ha⟩ := projection_in_orbit (old i)
  have h := ((adjoin_spec (m := 4) (by decide) (by decide) (by decide)
    (outputDiagram (Fixed.pencils.enum i))).1.any hp ha)
  rw [le_restricts representative ha]
  exact ⟨fun t ↦ t.trans h.backward,fun t ↦ t.trans h.forward⟩

theorem singular_cases (a : Classes [1,4,2]) :
    a ∈ locus 4 ↔ a = point ∨ ∃ i, a = old i := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  rw [in_locus ha,old_iff]
  constructor
  · intro h
    by_cases hi : activeDim a = 4
    · exact Or.inl ((point_iff a).mpr ⟨A,ha,h,(active_full ha).mp hi⟩)
    have := active_le a
    right
    omega
  rintro (rfl | h)
  · exact singular_of_le representative ha le_rfl singular
  exact singular_of_inactive (fun hi ↦ by
    have := (active_full ha).mpr hi
    omega)

end TerminalGeometry.SingularPencil.FourVariables

end

end CommonRadical

section SingularSection

/-! A restriction giving the second ternary orbit, with the outputs interchanged. -/
noncomputable section
open HilbertModality HilbertModality.Conics TerminalGeometry.Pencils TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def sectionMap : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun x := ![x 0,x 0/2,x 1/2,x 2]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
  map_smul' := by intros; funext i; fin_cases i <;> simp [mul_div_assoc]

def swap : Vec 2 →ₗ[ℂ] Vec 2 where
  toFun x := ![x 1,x 0]
  map_add' := by intros; funext i; fin_cases i <;> simp
  map_smul' := by intros; funext i; fin_cases i <;> simp

theorem section_square (x : Vec 3) :
    two (tensor (pull model sectionMap swap) x x) = shape 1 (coords x) := by
  rw [tensor_pull,tensor_model]
  change (x 0*(x 1/2) + (x 1/2)*x 0,
    x 0*(x 0/2) + (x 0/2)*x 0 + x 2*x 2) = (x 0*x 1,x 0^2+x 2^2)
  congr 1 <;> ring

theorem second_below : old 1 ≤ point := by
  obtain ⟨A,_,hA,ho⟩ := output_witness 1
  have he : pull model sectionMap swap = A := by
    apply squares_ext
    intro x
    apply two.injective
    rw [← tensor_apply,section_square,← hA,LinearEquiv.symm_apply_apply]
  rw [old_test ho,← he]
  exact Restricts.of_pull _ _ _

end TerminalGeometry.SingularPencil.FourVariables

end

end SingularSection

section SingularBoundary

/-! The extra point lies over exactly seven of the eight ternary points. -/
noncomputable section
open HilbertModality HilbertModality.Conics TerminalGeometry.Pencils TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

theorem disc_repeated {R : Conics.Pair} {p q r s : ℂ}
    (h : ∀ a b, detAt a b R = (a*p+b*q)^2*(a*r+b*s)) :
    disc R = 0 := by
  have ha : a3 R = 2*p^2*r := by rw [a3,h]; ring
  have hb : b3 R = 2*(p^2*s+2*p*q*r) := by simp only [b3,h]; ring
  have hc : c3 R = 2*(2*p*q*s+q^2*r) := by simp only [c3,h]; ring
  have hd : d3 R = 2*q^2*s := by rw [d3,h]; ring
  rw [disc,ha,hb,hc,hd]
  ring

theorem disc_zero {A : Projection 3 2} (h : Restricts model A) :
    disc (outputFamily (law A)) = 0 := by
  refine zero_of_restriction h (disc_poly.poly outputFamily_poly) ?_
  intro f g
  obtain ⟨p,q,r,s,he⟩ := repeated f g
  exact disc_repeated he

theorem first_excluded : ¬old 0 ≤ point := by
  obtain ⟨A,_,hA,ho⟩ := output_witness 0
  have he : outputFamily (law A) = shape 0 := by
    funext w
    dsimp only [outputFamily]
    rw [law_apply A,Quad.front_left,Quad.back_right,hA w]
  intro h
  have hz := disc_zero ((old_test ho).mp h)
  rw [he] at hz
  exact disc_test.nonzero 0 (by decide) hz

theorem below_iff (i : Fin 8) : old i ≤ point ↔ i ≠ 0 := by
  constructor
  · rintro h rfl
    exact first_excluded h
  intro hi
  have hx : ∀ j : Fin 8, j ≠ 0 → j = 1 ∨ j ∈ Fixed.pencils.below 1 := by decide
  exact le_trans ((old_le i 1).mpr (hx i hi)) second_below

end TerminalGeometry.SingularPencil.FourVariables

end

end SingularBoundary

section NineSingular

/-! Two maximal singular classes, with exactly the same proper specializations. -/
noncomputable section
open HilbertModality TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def nine : SmallOrder 9 where
  name := !["D", "O1", "O2", "O3", "O4", "O5", "O7", "O6", "O8"]
  below := ![[2,3,4,5,6,7,8], [2,3,4,5,6,7,8], [3,4,5,6,7,8], [5,7,8],
    [5,6,7,8], [7,8], [8], [8], []]
  children := ![[2], [2], [3,4], [5], [5,6], [7], [8], [8], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def label : Fin 9 → Classes [1,4,2] := Fin.cons point old

theorem label_le (i j : Fin 9) :
    label i ≤ label j ↔ nine.enum i ≤ nine.enum j := by
  change label i ≤ label j ↔ i = j ∨ i ∈ nine.below j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact iff_of_true le_rfl (.inl rfl)
    | succ j =>
      have h : ∀ k : Fin 8, ¬(0 = k.succ ∨ 0 ∈ nine.below k.succ) := by decide
      simp only [label,Fin.cons_succ,Fin.cons_zero]
      exact iff_of_false (essential_not_le j) (h j)
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      have h : ∀ k : Fin 8, k ≠ 0 ↔ k.succ = 0 ∨ k.succ ∈ nine.below 0 := by decide
      simp only [label,Fin.cons_succ,Fin.cons_zero,below_iff]
      exact h i
    | succ j =>
      have h : ∀ k l : Fin 8, k = l ∨ k ∈ Fixed.pencils.below l ↔
          k.succ = l.succ ∨ k.succ ∈ nine.below l.succ := by decide
      simp only [label,Fin.cons_succ,old_le]
      exact h i j

def embed : nine.Vertex ↪o Classes [1,4,2] :=
  OrderEmbedding.ofMapLEIff (fun v ↦ label v.idx) fun i j ↦ label_le i.idx j.idx

theorem embed_range : Set.range embed = locus 4 := by
  ext a
  rw [singular_cases]
  constructor
  · rintro ⟨⟨i⟩,rfl⟩
    change label i = point ∨ ∃ j, label i = old j
    induction i using Fin.cases with
    | zero => exact Or.inl (Fin.cons_zero _ _)
    | succ i => exact Or.inr ⟨i,Fin.cons_succ _ _ _⟩
  rintro (rfl | ⟨i,rfl⟩)
  · exact ⟨nine.enum 0,show label 0 = point from Fin.cons_zero _ _⟩
  exact ⟨nine.enum i.succ,show label i.succ = old i from Fin.cons_succ _ _ _⟩

theorem embed_lower : IsLowerSet (Set.range embed) := by rw [embed_range]; exact lower _

end TerminalGeometry.SingularPencil.FourVariables

end

end NineSingular

section SingularDiagram

/-! Isomorphisms onto two lower sets, and cover tests in the full algebra orders. -/
noncomputable section
open HilbertModality TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil.FourVariables

def dualLocus : Set (Classes [1,4,8]) := polar.symm ⁻¹' locus 4

theorem dual_iff (b : Classes [1,4,8]) :
    b ∈ dualLocus ↔ ∃ (a : Classes [1,4,2]) (A : Projection 4 2),
        DualPair a b ∧ law A ∈ orbit a ∧ Singular A := by
  constructor
  · rintro ⟨A,ha,hs⟩
    exact ⟨polar.symm b,A,by simpa using polar_pair (polar.symm b),ha,hs⟩
  rintro ⟨a,A,h,ha,hs⟩
  rw [h.unique (polar_pair a)]
  change polar.symm (polar a) ∈ locus 4
  rw [polar.symm_apply_apply]
  exact ⟨A,ha,hs⟩

theorem dual_lower : IsLowerSet dualLocus :=
  fun _ _ h ↦ lower 4 (polar.symm.monotone h)

def diagram : nine.Vertex ≃o locus 4 :=
  (OrderEmbedding.orderIso (f := embed)).trans (OrderIso.setCongr _ _ embed_range)

def dualDiagram : nine.Vertex ≃o dualLocus :=
  diagram.trans
    { toFun := fun a ↦ ⟨polar a.val,by
        change polar.symm (polar a.val) ∈ locus 4
        rw [polar.symm_apply_apply]
        exact a.property⟩
      invFun := fun b ↦ ⟨polar.symm b.val,b.property⟩
      left_inv := fun a ↦ Subtype.ext (polar.symm_apply_apply _)
      right_inv := fun b ↦ Subtype.ext (polar.apply_symm_apply _)
      map_rel_iff' := polar.le_iff_le }

theorem arrow_iff (i j : nine.Vertex) :
    Arrow (diagram i).val (diagram j).val ↔ j.idx ∈ nine.children i.idx := by
  change Arrow (embed i) (embed j) ↔ _
  rw [← nine.edge_iff]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨embed.lt_iff_lt.mp h,fun _ hu hv ↦
      he (embed.lt_iff_lt.mpr hu) (embed.lt_iff_lt.mpr hv)⟩
  rintro ⟨h,he⟩
  refine ⟨embed.lt_iff_lt.mpr h,?_⟩
  intro c hu hv
  obtain ⟨k,rfl⟩ := embed_lower hv.le (Set.mem_range_self i)
  exact he (embed.lt_iff_lt.mp hu) (embed.lt_iff_lt.mp hv)

theorem dual_arrow_iff (i j : nine.Vertex) :
    Arrow (dualDiagram i).val (dualDiagram j).val ↔ j.idx ∈ nine.children i.idx :=
  polar.map_covBy.trans (arrow_iff i j)

theorem counts :
    Nat.card (locus 4) = 9 ∧ coverCount (locus 4) = 10 ∧
    Nat.card dualLocus = 9 ∧ coverCount dualLocus = 10 := by
  have hc : coverCount nine.Vertex = 10 := by rw [nine.covers]; decide
  rw [← Nat.card_congr diagram.toEquiv,← coverCount_congr diagram,
    ← Nat.card_congr dualDiagram.toEquiv,← coverCount_congr dualDiagram,nine.vertices,hc]
  exact ⟨rfl,rfl,rfl,rfl⟩

end TerminalGeometry.SingularPencil.FourVariables

end

end SingularDiagram
