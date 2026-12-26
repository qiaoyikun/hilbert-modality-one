import HilbertModality.Terminal.Coordinates
import HilbertModality.Terminal.Cubics

section MovingPlane

/-!
# Independent pairs for a linear operator

A plane U moves freely if u in U and A u in U imply u = 0.
Equivalently a basis of U and its images form an independent list.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

def Moves (A : Module.End ℂ V) (U : Submodule ℂ V) : Prop :=
  ∀ x ∈ U, A x ∈ U → x = 0

theorem Moves.project (h : Moves A U) :
    ∃ P : V →ₗ[ℂ] U, (∀ x ∈ U, P x = 0) ∧ ∀ u : U, P (A u.val) = u := by
  let f := U.mkQ.comp (A.comp U.subtype)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have he : A u.val ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hu
    exact Subtype.ext (h _ u.property he)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g.comp U.mkQ,fun x hx ↦ ?_,fun u ↦ DFunLike.congr_fun hg u⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hx,map_zero]

theorem Moves.union_rank [FiniteDimensional ℂ V] (h : Moves A U) :
    finrank ℂ (U ⊔ U.map A : Submodule ℂ V) = 2 * finrank ℂ U := by
  have hi : Function.Injective (A.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact Subtype.ext (h u.val u.property ((show A u.val = 0 from hu).symm ▸ U.zero_mem))
  have he := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  have hd : Disjoint U (U.map A) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hz ⟨v,hv,rfl⟩
    rw [h v hv hz,map_zero]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U (U.map A)
  rw [hd.eq_bot,finrank_bot,add_zero,he,← two_mul] at hh
  exact hh

structure Splitting (A : Module.End ℂ V) (U W Z : Submodule ℂ V) : Prop where
  middle : U ⊔ Z = W
  landing : Z ≤ W.comap A
  whole : W ⊔ U.map A = ⊤
  rankW : finrank ℂ U + finrank ℂ W = finrank ℂ V
  rankZ : finrank ℂ U + finrank ℂ Z = finrank ℂ W

theorem Moves.split [FiniteDimensional ℂ V] (h : Moves A U) :
    ∃ W Z, Splitting A U W Z := by
  obtain ⟨P,h0,h1⟩ := h.project
  let W := LinearMap.ker P
  let Z := W ⊓ LinearMap.ker (P.comp A)
  have hu : U ≤ W := fun x hx ↦ h0 x hx
  have hp : LinearMap.range P = ⊤ :=
    LinearMap.range_eq_top.mpr fun u ↦ ⟨A u.val,h1 u⟩
  have hi : LinearMap.range ((P.comp A).comp W.subtype) = ⊤ :=
    LinearMap.range_eq_top.mpr fun u ↦ ⟨⟨u.val,hu u.property⟩,h1 u⟩
  refine ⟨W,Z,le_antisymm (sup_le hu inf_le_left) ?_,fun _ hx ↦ hx.2,
    top_unique ?_,?_,?_⟩
  · intro w hw
    let u := P (A w)
    refine Submodule.mem_sup.mpr ⟨u.val,u.property,w-u.val,⟨W.sub_mem hw (hu u.property),?_⟩,
      add_sub_cancel _ _⟩
    change P (A (w - u.val)) = 0
    rw [map_sub,map_sub,h1,sub_self]
  · intro x _
    let u := P x
    refine Submodule.mem_sup.mpr ⟨x - A u.val,?_,A u.val,⟨u.val,u.property,rfl⟩,
      sub_add_cancel _ _⟩
    change P (x - A u.val) = 0
    rw [map_sub,h1,sub_self]
  · have he := P.finrank_range_add_finrank_ker
    rw [hp,finrank_top] at he
    exact he
  · have he := ((P.comp A).comp W.subtype).finrank_range_add_finrank_ker
    rw [hi,finrank_top,LinearMap.ker_comp,← W.finrank_map_subtype_eq,
      Submodule.map_comap_subtype] at he
    exact he

end TerminalGeometry.Terminal.Cubic

end

end MovingPlane

section MixedCubic

/-!
# Vanishing after two restrictions

Once a solution vanishes on V × W × W, the equation makes
C(Ax,y,Az) skew in x and y for x,y,z in W. It is also symmetric
in x and z. These two symmetries force it to vanish.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable {W Z : Submodule ℂ V}

namespace Solution

variable (C : Solution A t)

theorem on_image_basis {ι : Type} (b : Basis ι ℂ U) {y z : V}
    (h : ∀ i, C.val (A (b i).val) y z = 0) {x : V} (hx : x ∈ U) :
    C.val (A x) y z = 0 := by
  have he : Submodule.span ℂ (Set.range (A ∘ U.subtype ∘ b)) = U.map A := by
    rw [Set.range_comp,Set.range_comp,← Submodule.map_span,← Submodule.map_span,
      b.span_eq,Submodule.map_top,Submodule.range_subtype]
  apply C.on_span (S := Set.range (A ∘ U.subtype ∘ b)) _ (he.symm ▸
    (show A x ∈ U.map A from ⟨x,hx,rfl⟩))
  rintro _ ⟨i,rfl⟩
  exact h i

theorem join {y z : V} (h : ∀ x ∈ U, C.val x y z = 0)
    (g : ∀ x ∈ Z, C.val x y z = 0) {x : V} (hx : x ∈ U ⊔ Z) :
    C.val x y z = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [C.add,h _ hu,g _ hv,zero_add]

theorem rise (e : Splitting A U W Z) {y z : V} (h : ∀ x ∈ W, C.val x y z = 0)
    (g : ∀ x ∈ W, C.val (A x) y z = 0) (x : V) : C.val x y z = 0 := by
  apply C.join h (Z := U.map A) _ (e.whole.symm ▸ (show x ∈ (⊤ : Submodule ℂ V) from trivial))
  rintro _ ⟨u,hu,rfl⟩
  exact g u (e.middle ▸ (show u ∈ U ⊔ Z from (show U ≤ U ⊔ Z from le_sup_left) hu))

theorem skew (h : ∀ x, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (z : V) :
    C.val (A x) y z + C.val (A y) x z = 0 := by
  have he := C.equation x y z
  rw [C.first x (A y),C.reverse x y (A z),h _ _ hy _ hx,
    C.reverse x y z,h _ _ hy _ hx,mul_zero,add_zero] at he
  exact he

theorem twice (h : ∀ x, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    {x y z : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    C.val (A x) y (A z) = 0 := by
  have h₁ := C.skew h hx hy (A z)
  have h₂ := C.skew h hz hx (A y)
  have h₃ := C.skew h hy hz (A x)
  rw [C.reverse (A y) x] at h₁
  rw [C.reverse (A x) z] at h₂
  rw [C.reverse (A z) y] at h₃
  linear_combination (h₁ - h₂ + h₃) / 2


theorem diagonal (e : Splitting A U W Z)
    (h : ∀ x, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0) (v : V) : C.val v v v = 0 := by
  have h₂ (x : V) (y : V) (hy : y ∈ W) (z : V) : C.val x y z = 0 := by
    apply C.rise e _ _ x
    · intro u hu
      rw [C.reverse,h _ _ hy _ hu]
    intro u hu
    rw [C.reverse]
    apply C.rise e _ _ z
    · intro w hw
      rw [C.reverse,h _ _ hy _ hw]
    exact fun _ hw ↦ C.twice h hw hy hu
  apply C.rise e _ _ v
  · intro u hu
    rw [C.first,h₂ _ _ hu]
  intro u hu
  have ht (y z : V) : C.val u y z = 0 := by rw [C.first,h₂ _ _ hu]
  have he := C.equation u v v
  rw [ht,ht,ht,mul_zero,add_zero,add_zero] at he
  exact he

end Solution

end TerminalGeometry.Terminal.Cubic

end

end MixedCubic

section InitialCubic

/-!
# Independent initial values on a moving plane

Use the equation on U × U × U once for each unordered triple.
The remaining initial values on AU × U × Z are alternating in the
two indices from U.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable {W Z : Submodule ℂ V}

namespace Solution

variable (C : Solution A t)

theorem min_zero {ι : Type} [LinearOrder ι] (f : ι → ι → ι → ℂ)
    (hs : ∀ i j k, f i j k = f i k j)
    (hc : ∀ i j k, f i j k + f j i k + f k i j = 0)
    (h : ∀ i j k, j < i → j ≤ k → f i j k = 0) (i j k : ι) :
    f i j k = 0 := by
  have hl (a b c : ι) (hba : b < a) : f a b c = 0 := by
    rcases le_total b c with hbc|hcb
    · exact h _ _ _ hba hbc
    rw [hs]
    exact h _ _ _ (lt_of_le_of_lt hcb hba) hcb
  rcases lt_trichotomy i j with hij|rfl|hji
  · rcases lt_trichotomy i k with hik|rfl|hki
    · simpa only [hl _ _ _ hij,hl _ _ _ hik,add_zero] using hc i j k
    · have he := hc i j i
      rw [hl _ _ _ hij,hs i i j] at he
      linear_combination he / 2
    rw [hs,hl _ _ _ hki]
  · rcases lt_trichotomy i k with hik|rfl|hki
    · have he := hc i i k
      rw [hl _ _ _ hik] at he
      linear_combination he / 2
    · linear_combination hc i i i / 3
    rw [hs,hl _ _ _ hki]
  exact hl _ _ _ hji

theorem off_diagonal {ι : Type} [LinearOrder ι] (f : ι → ι → ℂ)
    (hs : ∀ i j, f i j + f j i = 0)
    (h : ∀ i j, i < j → f i j = 0) (i j : ι) : f i j = 0 := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact h _ _ hij
  · linear_combination hs i i / 2
  simpa only [h _ _ hji,add_zero] using hs i j


theorem initial {ι κ : Type} [LinearOrder ι] (b : Basis ι ℂ U) (d : Basis κ ℂ Z)
    (e : Splitting A U W Z)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    (h₁ : ∀ i j k, j < i → j ≤ k → C.val (A (b i).val) (b j).val (b k).val = 0)
    (h₂ : ∀ i j k, i < j → C.val (A (b i).val) (b j).val (d k).val = 0) :
    ∀ u ∈ U, ∀ y ∈ U, ∀ z ∈ W, C.val (A u) y z = 0 := by
  have hu : U ≤ W := e.middle ▸ (show U ≤ U ⊔ Z from le_sup_left)
  have hz : Z ≤ W := e.middle ▸ (show Z ≤ U ⊔ Z from le_sup_right)
  let v := fun i ↦ (b i).val
  have hw (i : ι) := hu (b i).property
  have h3 (i j : ι) {z : V} (hzw : z ∈ W) :
      C.val (A (v i)) (v j) z + C.val (A (v j)) (v i) z +
        C.val (A z) (v i) (v j) = 0 := by
    have he := C.equation (v i) (v j) z
    rw [C.first (v i) (A (v j)),← C.cycle (A z),h _ (hw i) _ (hw j) _ hzw,mul_zero] at he
    exact he
  intro u hU y hy z hwz
  apply C.on_image_basis b _ hU
  intro i
  rw [C.cycle]
  apply C.on_basis b _ hy
  intro j
  rw [C.cycle]
  apply C.join (U := U) (Z := Z) _ _ (e.middle.symm ▸ hwz)
  · intro x hx
    apply C.on_basis b _ hx
    intro k
    rw [C.cycle]
    exact min_zero (fun i j k ↦ C.val (A (v i)) (v j) (v k))
      (fun _ _ _ ↦ C.last _ _ _) (fun i j k ↦ h3 i j (hw k)) h₁ i j k
  intro x hx
  apply C.on_basis d _ hx
  intro k
  rw [C.cycle]
  apply off_diagonal (fun i j ↦ C.val (A (v i)) (v j) (d k).val) _
    (fun i j hij ↦ h₂ i j k hij) i j
  intro i j
  simpa only [h (A (d k).val) (e.landing (d k).property) (v i) (hw i) (v j) (hw j),add_zero] using
    h3 i j (hz (d k).property)


theorem from_initial (e : Splitting A U W Z)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    (f : ∀ u ∈ U, ∀ y ∈ U, ∀ z ∈ W, C.val (A u) y z = 0) :
    ∀ v, C.val v v v = 0 := by
  have hu : U ≤ W := e.middle ▸ (show U ≤ U ⊔ Z from le_sup_left)
  have hz : Z ≤ W := e.middle ▸ (show Z ≤ U ⊔ Z from le_sup_right)
  apply C.diagonal e
  intro x y hy z hwz
  apply C.join (U := W) (fun a ha ↦ h a ha y hy z hwz) (Z := U.map A) _
    (e.whole.symm ▸ (show x ∈ (⊤ : Submodule ℂ V) from trivial))
  rintro _ ⟨u,hU,rfl⟩
  rw [C.cycle]
  apply C.join (U := U) (Z := Z) _ _ (e.middle.symm ▸ hy)
  · intro v hv
    rw [← C.cycle]
    exact f u hU v hv z hwz
  intro v hv
  rw [C.cycle]
  apply C.join (U := U) (Z := Z) _ _ (e.middle.symm ▸ hwz)
  · intro w hw
    rw [C.first]
    exact f u hU w hw v (hz hv)
  intro w hw
  rw [C.cycle]
  have he := C.equation u v w
  have av : A v ∈ W := e.landing hv
  have aw : A w ∈ W := e.landing hw
  rw [h _ (hu hU) _ av _ (hz hw),h _ (hu hU) _ (hz hv) _ aw,
    h _ (hu hU) _ (hz hv) _ (hz hw),mul_zero,add_zero,add_zero] at he
  exact he

end Solution

end TerminalGeometry.Terminal.Cubic

end

end InitialCubic

section InitialCount

/-!
# Dimensions for two or three moving pairs

The bounds for a k-plane are N₃(n-k) + k(k-1)(n-2k)/2 + (k³-k)/3.
Only k = 2 and k = 3 are needed here.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

def starts (k : ℕ) : Finset (Triple (Fin k)) :=
  Finset.univ.filter fun p ↦ p.2.1 < p.1 ∧ p.2.1 ≤ p.2.2

def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

theorem two_sizes : (starts 2).card = 2 ∧ (pairs 2).card = 1 := by decide

theorem three_sizes : (starts 3).card = 8 ∧ (pairs 3).card = 3 := by decide

theorem range_size {ι α : Type} [Fintype ι] (f : ι → α) :
    (Set.range f).ncard ≤ Fintype.card ι := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]

variable [FiniteDimensional ℂ V]

theorem Moves.controls (h : Moves A U) (t : ℂ) :
    let n := finrank ℂ V
    let k := finrank ℂ U
    Bounds A t (monomialCount (n-k) 3 + (starts k).card + (pairs k).card * (n-2*k)) := by
  let n := finrank ℂ V
  let k := finrank ℂ U
  obtain ⟨W,Z,e⟩ := h.split
  have hw : finrank ℂ W = n-k := by
    have := e.rankW
    dsimp [n,k]
    omega
  have hz : finrank ℂ Z = n-2*k := by
    have := e.rankW
    have := e.rankZ
    dsimp [n,k]
    omega
  let b := finBasis ℂ U
  let d := finBasis ℂ Z
  let f : ↥(starts k) → Triple V := fun p ↦
    (A (b p.val.1).val,(b p.val.2.1).val,(b p.val.2.2).val)
  let g : ↥(pairs k) × Fin (finrank ℂ Z) → Triple V := fun p ↦
    (A (b p.1.val.1).val,(b p.1.val.2).val,(d p.2).val)
  obtain ⟨S,hS,hs,hg⟩ := restriction_set (A := A) (t := t) W
  refine ⟨S ∪ Set.range f ∪ Set.range g,
    (hS.union (Set.finite_range f)).union (Set.finite_range g),?_,?_⟩
  · refine (Set.ncard_union_le _ _).trans <| Nat.add_le_add
      ((Set.ncard_union_le _ _).trans <| Nat.add_le_add ?_ ?_) ?_
    · rwa [hw] at hs
    · simpa only [Fintype.card_coe] using range_size f
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hz] using range_size g
  intro C hc
  have h₀ := hg C (fun p hp ↦ hc p (.inl (.inl hp)))
  apply C.from_initial e h₀
  apply C.initial b d e h₀
  · intro i j l hji hjl
    let p : ↥(starts k) :=
      ⟨(i,j,l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji,hjl⟩⟩
    exact hc _ (.inl (.inr (Set.mem_range_self p)))
  intro i j l hij
  let p : ↥(pairs k) := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
  exact hc _ (.inr (Set.mem_range_self (p,l)))

end TerminalGeometry.Terminal.Cubic

end

end InitialCount

section ProportionalMaps

/-!
# Collinearity modulo a fixed subspace

Two linear maps with pointwise dependent values are proportional
if the first is onto a space of dimension at least two.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem outside [FiniteDimensional ℂ V] (S : Submodule ℂ V)
    (h : finrank ℂ S < finrank ℂ V) : ∃ x, x ∉ S := by
  obtain ⟨x,hx⟩ := S.exists_of_finrank_lt h
  exact ⟨x,by simpa using hx 1 one_ne_zero⟩

theorem proportional [FiniteDimensional ℂ Y] (f g : V →ₗ[ℂ] Y)
    (hf : Function.Surjective f) (hd : 2 ≤ finrank ℂ Y)
    (h : ∀ x, f x ≠ 0 → g x ∈ Submodule.span ℂ {f x}) :
    ∃ t : ℂ, ∀ z, g z = t • f z := by
  obtain ⟨v,hv⟩ := outside (⊥ : Submodule ℂ Y) (by rw [finrank_bot]; omega)
  obtain ⟨x,rfl⟩ := hf v
  rw [Submodule.mem_bot] at hv
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h x hv)
  let S := Submodule.span ℂ {f x}
  have hx : f x ∈ S := Submodule.mem_span_singleton_self _
  have he (z : V) (hz : f z ∉ S) : g z = a • f z := by
    have hz' : f z ≠ 0 := fun h0 ↦ hz (h0.symm ▸ S.zero_mem)
    have hn : f (x+z) ≠ 0 := by
      rw [map_add]
      intro he
      exact hz ((eq_neg_of_add_eq_zero_right he).symm ▸ S.neg_mem hx)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h z hz')
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h _ hn)
    rw [map_add,map_add,smul_add,← ha,← hb] at hc
    have he : (b-c) • f z = (c-a) • f x := by
      rw [sub_smul,sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (a • f x),← hc])
    have hb' : b = c := by
      by_contra hne
      exact hz ((S.smul_mem_iff (sub_ne_zero.mpr hne)).mp
        (he.symm ▸ S.smul_mem _ hx))
    rw [hb',sub_self,zero_smul] at he
    have hc' := sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right hv)
    rw [← hb,hb',hc']
  obtain ⟨w,hw⟩ := outside S (by exact (finrank_span_singleton hv).trans_lt (by omega))
  obtain ⟨y,rfl⟩ := hf w
  refine ⟨a,fun z ↦ ?_⟩
  by_cases hz : f z ∈ S
  · have hzy : f (z+y) ∉ S := by
      rw [map_add]
      intro hzy
      exact hw (by simpa using S.sub_mem hzy hz)
    have hr := he (z+y) hzy
    rw [map_add,map_add,smul_add,he y hw] at hr
    exact add_right_cancel hr
  exact he z hz

end TerminalGeometry.Terminal.Cubic

end

end ProportionalMaps

section ExtendPairs

/-!
# Extending the list of moving pairs

If a plane U cannot be enlarged while keeping U and A U independent,
some scalar shift of A takes values in U + A U.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

theorem add_dimension [FiniteDimensional ℂ V] {x : V} (hx : x ∉ U) :
    finrank ℂ (U ⊔ Submodule.span ℂ {x} : Submodule ℂ V) = finrank ℂ U + 1 := by
  have h : Disjoint U (Submodule.span ℂ {x}) :=
    Submodule.disjoint_span_singleton.mpr (fun he ↦ (hx he).elim)
  have hn : x ≠ 0 := fun he ↦ hx (he.symm ▸ U.zero_mem)
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {x})
  rwa [h.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at he

theorem Moves.enlarge (h : Moves A U) {x : V}
    (hn : (U ⊔ U.map A).mkQ x ≠ 0)
    (hx : (U ⊔ U.map A).mkQ (A x) ∉ Submodule.span ℂ {(U ⊔ U.map A).mkQ x}) :
    Moves A (U ⊔ Submodule.span ℂ {x}) := by
  let S := U ⊔ U.map A
  have hu : U ≤ S := le_sup_left
  have hv : U.map A ≤ S := le_sup_right
  have hq (z : V) (hz : z ∈ S) : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hz
  intro y hy hay
  obtain ⟨u,hu',w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨v,hv',z,hz,he⟩ := Submodule.mem_sup.mp hay
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hc : c = 0 := by
    by_contra hne
    apply hx
    have hr := congrArg S.mkQ he
    rw [map_add,map_add,map_add,hq _ (hu hv'),hq _ (hv ⟨u,hu',rfl⟩),zero_add,zero_add,
      map_smul,map_smul,map_smul] at hr
    apply (Submodule.smul_mem_iff _ hne).mp
    exact Submodule.mem_span_singleton.mpr ⟨d,hr⟩
  simp only [hc,zero_smul,add_zero] at he ⊢
  have hr := congrArg S.mkQ he
  rw [map_add,hq _ (hu hv'),zero_add,map_smul,hq _ (hv ⟨u,hu',rfl⟩)] at hr
  rcases smul_eq_zero.mp hr with hd|hd
  · rw [hd,zero_smul,add_zero] at he
    exact h u hu' (he ▸ hv')
  · exact (hn hd).elim

variable [FiniteDimensional ℂ V]

def HasPlane (A : Module.End ℂ V) (k : ℕ) : Prop :=
  ∃ U : Submodule ℂ V, Moves A U ∧ finrank ℂ U = k

theorem Moves.maximal (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) :
    ∃ t : ℂ, LinearMap.range (A - t • 1) ≤ U ⊔ U.map A := by
  let S := U ⊔ U.map A
  have hr : finrank ℂ S = 2 * finrank ℂ U := h.union_rank
  have hc : 2 ≤ finrank ℂ (V ⧸ S) := by
    have := S.finrank_quotient_add_finrank
    omega
  have hg (x : V) (hx : S.mkQ x ≠ 0) : S.mkQ (A x) ∈ Submodule.span ℂ {S.mkQ x} := by
    by_contra hne
    exact hm ⟨_,h.enlarge hx hne,add_dimension
      (fun hu ↦ hx ((Submodule.Quotient.mk_eq_zero S).mpr ((show U ≤ S from le_sup_left) hu)))⟩
  obtain ⟨t,ht⟩ := proportional S.mkQ (S.mkQ.comp A) S.mkQ_surjective hc hg
  refine ⟨t,?_⟩
  rintro _ ⟨v,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (A v - t • v) = 0
  rw [map_sub,map_smul,sub_eq_zero]
  exact ht v

theorem first_pair (hd : 2 ≤ finrank ℂ V) (hn : ¬ ∃ t : ℂ, A = t • 1) :
    HasPlane A 1 := by
  by_contra he
  have h : Moves A ⊥ := fun _ hx _ ↦ hx
  obtain ⟨t,ht⟩ := h.maximal (by simpa) (by simpa)
  rw [Submodule.map_bot,sup_bot_eq,le_bot_iff,LinearMap.range_eq_bot,sub_eq_zero] at ht
  exact hn ⟨t,ht⟩

end TerminalGeometry.Terminal.Cubic

end

end ExtendPairs

section OnePair

/-!
# Replacing a single pair of a maximal moving list

Shift the operator so that its image lies in U + A U. For each
hyperplane L of U we can replace the omitted pair by z, A z with
z outside U + A U, provided A z does not belong to L + A L.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

theorem Moves.shift (h : Moves A U) (t : ℂ) : Moves (A - t • 1) U := by
  intro x hx he
  apply h x hx
  change A x - t • x ∈ U at he
  simpa only [sub_add_cancel] using U.add_mem he (U.smul_mem t hx)

theorem Moves.shift_back (h : Moves (A - t • 1) U) : Moves A U := by
  intro x hx he
  exact h x hx (U.sub_mem he (U.smul_mem t hx))

theorem shift_span (A : Module.End ℂ V) (U : Submodule ℂ V) (t : ℂ) :
    U ⊔ U.map (A - t • 1) = U ⊔ U.map A := by
  have h (D : Module.End ℂ V) (z : ℂ) : U ⊔ U.map (D - z • 1) ≤ U ⊔ U.map D := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨-(z • x),U.neg_mem (U.smul_mem z hx),D x,⟨x,hx,rfl⟩,
      by rw [add_comm,← sub_eq_add_neg]; rfl⟩
  refine le_antisymm (h A t) ?_
  simpa only [neg_smul,sub_neg_eq_add,sub_add_cancel] using h (A-t • 1) (-t)

theorem replace_pair {L : Submodule ℂ V} (hl : Moves A L) {z : V}
    (hs : L ⊔ L.map A ≤ U) (hz : z ∉ U) (hu : A z ∈ U)
    (hb : A z ∉ L ⊔ L.map A) : Moves A (L ⊔ Submodule.span ℂ {z}) := by
  let R := L ⊔ L.map A
  have hn : R.mkQ z ≠ 0 := fun he ↦ hz (hs ((Submodule.Quotient.mk_eq_zero R).mp he))
  apply hl.enlarge hn
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have hm : c • z - A z ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ _ = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact hc
  have hc0 : c = 0 := by
    by_contra hne
    exact hz ((U.smul_mem_iff hne).mp (by simpa using U.add_mem (hs hm) hu))
  rw [hc0,zero_smul] at hc
  exact hb ((Submodule.Quotient.mk_eq_zero R).mp hc.symm)

theorem last_line {P S : Submodule ℂ V} (h : P ≤ S) {z : V} (hz : z ∉ S)
    {x : V} (hx : x ∈ S) (he : x ∈ P ⊔ Submodule.span ℂ {z}) : x ∈ P := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp he
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases ha : a = 0
  · rwa [ha,zero_smul,add_zero]
  exact (hz ((S.smul_mem_iff ha).mp (by simpa using S.sub_mem hx (h hv)))).elim

end TerminalGeometry.Terminal.Cubic

end

end OnePair

section PairImage

/-!
# Projection on a missing pair

Over a maximal family with 2 dim U + 2 ≤ dim V, the image of
the shifted operator has at most one coordinate along each pair.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable [FiniteDimensional ℂ V] {L S : Submodule ℂ V}

theorem zero_shift {P : Submodule ℂ V} (hp : finrank ℂ P < finrank ℂ V)
    (hr : LinearMap.range A ≤ P) (ht : LinearMap.range (A - t • 1) ≤ P) :
    t = 0 := by
  obtain ⟨x,hx⟩ := outside P hp
  by_contra hne
  have he : A x - t • x ∈ P := ht (LinearMap.mem_range_self _ x)
  exact hx ((P.smul_mem_iff hne).mp
    (by simpa using P.sub_mem (hr (LinearMap.mem_range_self A x)) he))

theorem outside_image (A : Module.End ℂ V) (hs : finrank ℂ S < finrank ℂ V)
    (hr : ¬ LinearMap.range A ≤ L) : ∃ z, z ∉ S ∧ A z ∉ L := by
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := SetLike.not_le_iff_exists.mp hr
  by_cases he : v ∈ S
  · obtain ⟨x,hx⟩ := outside S hs
    by_cases hm : A x ∈ L
    · refine ⟨x+v,fun ha ↦ hx ?_,fun ha ↦ hv ?_⟩
      · simpa using S.sub_mem ha he
      simpa using L.sub_mem ha hm
    exact ⟨x,hx,hm⟩
  exact ⟨v,he,hv⟩

theorem Moves.one_coordinate (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) (ha : LinearMap.range A ≤ U ⊔ U.map A)
    (hl : L ≤ U) (hL : finrank ℂ L + 1 = finrank ℂ U) :
    ∃ f : Dual ℂ V, ∀ v ∈ LinearMap.range A, f v = 0 → v ∈ L ⊔ L.map A := by
  let R := L ⊔ L.map A
  let S := U ⊔ U.map A
  by_cases he : LinearMap.range A ≤ R
  · exact ⟨0,fun _ hv _ ↦ he hv⟩
  have hs : finrank ℂ S = 2 * finrank ℂ U := h.union_rank
  obtain ⟨z,hz,haz⟩ := outside_image A (S := S) (by omega) he
  have hrs : R ≤ S := sup_le_sup hl (Submodule.map_mono hl)
  have hza : A z ∈ S := ha (LinearMap.mem_range_self A z)
  have hml : Moves A L := fun x hx hx' ↦ h x (hl hx) (hl hx')
  have hr := replace_pair hml hrs hz hza haz
  let Z := Submodule.span ℂ {z}
  let W := L ⊔ Z
  have hw : finrank ℂ W = finrank ℂ U := (add_dimension
    (U := L) (x := z) fun hx ↦ hz (hrs ((show L ≤ R from le_sup_left) hx))).trans hL
  have hm' : Moves A W := hr
  obtain ⟨t,ht⟩ := hm'.maximal (by omega) (by rwa [hw])
  let P := R ⊔ Submodule.span ℂ {A z}
  have hp : P ≤ S := sup_le hrs ((Submodule.span_singleton_le_iff_mem _ _).mpr hza)
  have hwp : W ⊔ W.map A = P ⊔ Z := by
    dsimp only [W,P,R,Z]
    rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    ac_rfl
  rw [hwp] at ht
  have ht0 : t = 0 := zero_shift (P := S ⊔ Z) (A := A)
    (by rw [show finrank ℂ (S ⊔ Z : Submodule ℂ V) = _ from add_dimension hz]; omega)
    (ha.trans le_sup_left) (ht.trans (sup_le_sup_right hp Z))
  rw [ht0,zero_smul,sub_zero] at ht
  obtain ⟨f,hf,hfr⟩ := Submodule.exists_le_ker_of_notMem haz
  refine ⟨f,fun v hv he ↦ ?_⟩
  have hv' : v ∈ P := last_line hp hz (ha hv) (ht hv)
  exact last_line hfr hf he hv'

end TerminalGeometry.Terminal.Cubic

end

end PairImage

section PairCoordinates

/-!
# Simultaneous bounds for all the moving pairs

Apply the replacement argument to the coordinate hyperplanes of U.
Their images in the two copies U and A U have zero intersection.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable [FiniteDimensional ℂ V] {L S : Submodule ℂ V}

theorem hyperplanes (U : Submodule ℂ V) :
    ∃ L : Fin (finrank ℂ U) → Submodule ℂ V,
      (∀ i, L i ≤ U) ∧ (∀ i, finrank ℂ (L i) + 1 = finrank ℂ U) ∧
      ∀ x ∈ U, (∀ i, x ∈ L i) → x = 0 := by
  let b := finBasis ℂ U
  let L := fun i ↦ (LinearMap.ker (b.coord i)).map U.subtype
  refine ⟨L,fun i ↦ ?_,fun i ↦ ?_,fun x hx hh ↦ ?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact u.property
  · have he : LinearMap.range (b.coord i) = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro c
      exact ⟨c • b i,by rw [map_smul,Basis.coord_apply,Basis.repr_self_apply,if_pos rfl,
        smul_eq_mul,mul_one]⟩
    dsimp only [L]
    rw [U.finrank_map_subtype_eq,add_comm]
    have hr := (b.coord i).finrank_range_add_finrank_ker
    rwa [he,finrank_top,Module.finrank_self] at hr
  · let u : U := ⟨x,hx⟩
    have he : b.repr u = 0 := by
      ext i
      obtain ⟨y,hy,hy'⟩ := hh i
      have hu : u = y := Subtype.ext hy'.symm
      rw [hu]
      exact hy
    exact congrArg Subtype.val ((map_eq_zero_iff b.repr b.repr.injective).mp he)

omit [FiniteDimensional ℂ V] in
theorem Moves.reflect (h : Moves A U)
    (hl : L ≤ U) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (he : x + A y ∈ L ⊔ L.map A) : x ∈ L ∧ y ∈ L := by
  obtain ⟨u,hu,_,⟨v,hv,rfl⟩,he⟩ := Submodule.mem_sup.mp he
  have hi : A (y-v) = u-x := by
    rw [map_sub,sub_eq_sub_iff_add_eq_add,add_comm,he,add_comm]
  have hz := h (y-v) (U.sub_mem hy (hl hv)) (hi.symm ▸ U.sub_mem (hl hu) hx)
  rw [hz,map_zero,eq_comm,sub_eq_zero] at hi
  exact ⟨hi ▸ hu,(sub_eq_zero.mp hz).symm ▸ hv⟩

theorem Moves.small_image (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) (ha : LinearMap.range A ≤ U ⊔ U.map A) :
    finrank ℂ (LinearMap.range A) ≤ finrank ℂ U := by
  obtain ⟨L,hl,hr,h0⟩ := hyperplanes U
  choose f hf using fun i ↦ h.one_coordinate hd hm ha (hl i) (hr i)
  let φ := (LinearMap.pi f).comp (LinearMap.range A).subtype
  have hi : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨v,hv⟩ he
    have he' : ∀ i, v ∈ L i ⊔ (L i).map A :=
      fun i ↦ hf i v hv (congrFun he i)
    apply Subtype.ext
    change v = 0
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (ha hv)
    have hxy := fun i ↦ h.reflect (hl i) hx hy (he' i)
    rw [h0 x hx (fun i ↦ (hxy i).1),h0 y hy (fun i ↦ (hxy i).2),map_zero,add_zero]
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem Moves.shift_rank (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) :
    ∃ t : ℂ, finrank ℂ (LinearMap.range (A - t • 1)) ≤ finrank ℂ U := by
  obtain ⟨t,ht⟩ := h.maximal hd hm
  refine ⟨t,(h.shift t).small_image hd ?_ ?_⟩
  · rintro ⟨W,hw,hW⟩
    exact hm ⟨W,hw.shift_back,hW⟩
  rwa [shift_span]

end TerminalGeometry.Terminal.Cubic

end

end PairCoordinates

section PairCriterion

/-!
# The exact moving-pair criterion

A linear operator moves a k-plane to an independent k-plane if
and only if 2k ≤ n and every scalar shift has rank at least k.
-/
noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

variable [FiniteDimensional ℂ V] {k : ℕ}

theorem Moves.range_bound (h : Moves A U) :
    finrank ℂ U ≤ finrank ℂ (LinearMap.range A) := by
  have hi : Function.Injective (A.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact Subtype.ext (h u.val u.property ((show A u.val = 0 from hu).symm ▸ U.zero_mem))
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem plane_iff : HasPlane A k ↔ 2*k ≤ finrank ℂ V ∧
    ∀ t : ℂ, k ≤ finrank ℂ (LinearMap.range (A - t • 1)) := by
  constructor
  · rintro ⟨W,hw,rfl⟩
    exact ⟨hw.union_rank.symm.trans_le (Submodule.finrank_le _),fun t ↦ (hw.shift t).range_bound⟩
  rintro ⟨hd,hr⟩
  induction k with
  | zero =>
    exact ⟨⊥,fun _ hx _ ↦ hx,finrank_bot _ _⟩
  | succ k ih =>
    obtain ⟨W,hw,hW⟩ := ih (by omega) (fun t ↦ le_trans (Nat.le_succ _) (hr t))
    by_contra hm
    obtain ⟨t,ht⟩ := hw.shift_rank (by omega) (by rwa [hW])
    have := hr t
    omega

theorem missing_plane (hd : 2*k ≤ finrank ℂ V) (hm : ¬ HasPlane A k) :
    ∃ t : ℂ, finrank ℂ V < finrank ℂ (A.eigenspace t) + k := by
  rw [plane_iff] at hm
  have := not_and.mp hm hd
  push_neg at this
  obtain ⟨t,ht⟩ := this
  refine ⟨t,?_⟩
  rw [Module.End.eigenspace_def]
  have := (A - t • 1).finrank_range_add_finrank_ker
  omega

end TerminalGeometry.Terminal.Cubic

end

end PairCriterion

section CubicSavings

/-!
# Coefficient savings on cubic forms

Two moving pairs save n²-n+2 coefficients. Three pairs save
at least n² as soon as there is room for all six vectors.
-/
open HilbertModality
namespace TerminalGeometry.Terminal.Cubic

variable {n h : ℕ}

theorem step_count (n : ℕ) :
    monomialCount (n+1) 3 = monomialCount n 3 + monomialCount (n+1) 2 := by
  unfold monomialCount
  rw [show n+1+3-1 = (n+2).succ by omega,
    show n+3-1 = n+2 by omega,add_comm (Nat.choose _ _)]
  exact Nat.choose_succ_succ (n+2) 2

theorem two_steps (hn : 2 ≤ n) :
    monomialCount n 3 = monomialCount (n-2) 3 + n^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2, Nat.add_sub_cancel,step_count (m+1),step_count m]
  nlinarith only [Rows.quad_twice (m+2),Rows.quad_twice (m+1)]

theorem three_saving (hn : 6 ≤ n) :
    monomialCount (n-3) 3 + 8 + 3*(n-6) + n^2 ≤ monomialCount n 3 := by
  rw [two_steps (n := n) (by omega),show n-2 = n-3+1 by omega,step_count (n-3)]
  have he : 8 + 3*(n-6) ≤ monomialCount (n-3+1) 2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 6+m-3+1 = m+4 by omega,show 6+m-6 = m by omega]
    nlinarith only [Rows.quad_twice (m+4),Nat.zero_le (m^2),Nat.zero_le m]
  omega

theorem one_saving (hn : 4 ≤ n) (hh : n ≤ h+1) :
    n^2 + 1 ≤ h^2 + monomialCount n 2 := by
  have hl : 2*n ≤ monomialCount n 2 := by
    nlinarith only [Rows.quad_twice n,Nat.mul_le_mul_right n (show 3 ≤ n by omega)]
  nlinarith only [hl,Nat.pow_le_pow_left (show n-1 ≤ h by omega) 2,
    show n-1+1 = n by omega,congrArg (fun x : ℕ ↦ x^2) (show n-1+1 = n by omega)]

theorem two_saving (hn : 4 ≤ n) (hh : 2 ≤ h) (hr : n < 6 ∨ n ≤ h+2) :
    n^2 + 1 + (monomialCount (n-2) 3 + 2 + (n-4)) ≤ h^2 + monomialCount n 3 := by
  rw [two_steps (n := n) (by omega)]
  have h₁ : 4 ≤ h^2 := Nat.pow_le_pow_left hh 2
  have h₂ : h+1 ≤ h^2 := by nlinarith
  omega

end TerminalGeometry.Terminal.Cubic

end CubicSavings

section CubicTests

/-!
# Three evaluations of the cubic eigenspace bound
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Terminal.Flow
namespace TerminalGeometry.Terminal.Cubic

variable {H : HF} {n : ℕ} {t : ℂ}

theorem cyclic_bound {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} (h : ∀ t, finrank ℂ (A.eigenspace t) ≤ 1) (t : ℂ)
    (hn : finrank ℂ V ≤ n) : Bounds A t (chosen n).card := by
  obtain ⟨v,hv⟩ := cyclic h
  let f : ↥(chosen n) → Triple V :=
    fun p ↦ (v,chain A v p.val.1.val,chain A v p.val.2.val)
  refine ⟨Set.range f,Set.finite_range _,?_,fun C hc ↦ C.controls hv hn ?_⟩
  · simpa only [Fintype.card_coe] using range_size f
  intro p hp
  exact hc _ (Set.mem_range_self ⟨p,hp⟩)

variable {T : Square (embDim H)} (hd : lastDegree H = 3) {h : 2 ≤ lastDegree H}
include hd

theorem small_test (hn : 4 ≤ embDim H) (hn' : embDim H < 6)
    (hc : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1) (t : ℂ) :
    embDim H ^ 2 + finrank ℂ ((induced h T).eigenspace t) ≤ monomialCount (embDim H) 3 := by
  have hm := eigenspace_size hd (hd' := h) (cyclic_bound hc t
    (n := embDim H) (by rw [Module.finrank_pi,Fintype.card_fin]))
  refine (Nat.add_le_add_left hm _).trans ?_
  rcases show embDim H = 4 ∨ embDim H = 5 by omega with e|e
  · rw [e,chosen_small.1]
    exact le_rfl
  rw [e,chosen_small.2]
  decide

theorem three_test (hn : 6 ≤ embDim H) (hm : HasPlane (letters T) 3) (t : ℂ) :
    embDim H ^ 2 + finrank ℂ ((induced h T).eigenspace t) ≤ monomialCount (embDim H) 3 := by
  obtain ⟨U,hu,hU⟩ := hm
  have he := hu.controls t
  dsimp only at he
  rw [Module.finrank_pi,Fintype.card_fin,hU,three_sizes.1,three_sizes.2] at he
  have hb := eigenspace_size hd (hd' := h) he
  have := three_saving hn
  omega

theorem two_test (hn : 4 ≤ embDim H) (hm : HasPlane (letters T) 2) (t : ℂ)
    {a : ℂ} (ha : 2 ≤ finrank ℂ ((letters T).eigenspace a))
    (hr : embDim H < 6 ∨ embDim H ≤ finrank ℂ ((letters T).eigenspace a) + 2) :
    embDim H ^ 2 + 1 + finrank ℂ ((induced h T).eigenspace t) ≤
      finrank ℂ ((letters T).eigenspace a)^2 + monomialCount (embDim H) 3 := by
  obtain ⟨U,hu,hU⟩ := hm
  have he := hu.controls t
  dsimp only at he
  rw [Module.finrank_pi,Fintype.card_fin,hU,two_sizes.1,two_sizes.2,one_mul] at he
  exact (Nat.add_le_add_left (eigenspace_size hd he) _).trans (two_saving hn ha hr)

end TerminalGeometry.Terminal.Cubic

end

end CubicTests

section CubicMatrixBound

/-!
# The matrix cost is absorbed by the cubic equation

For a nonscalar A in at least four variables every cubic eigenspace
has codimension at least the transcendence degree of the entries of A.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial TerminalGeometry.Presentation
open TerminalGeometry.Terminal.Flow TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal.Cubic

variable {H : HF} {n : ℕ} {t : ℂ}

variable {T : Square (embDim H)} (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
variable (hd' : 2 ≤ lastDegree H)
include hd hn

theorem cost (k : Subfield ℂ) (ht : ¬ Scalar T) (t : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced hd' T).eigenspace t) ≤
      monomialCount (embDim H) 3 := by
  have he : finrank ℂ (Vec (embDim H)) = embDim H := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have hb : trSize k (Flow.entries T) ≤ embDim H ^ 2 :=
    (trSize_le k (entries_finite T)).trans (entries_size T)
  by_cases hm : HasPlane (letters T) 2
  · by_cases hd6 : 6 ≤ embDim H
    · by_cases hm' : HasPlane (letters T) 3
      · exact (Nat.add_le_add_right hb _).trans (three_test hd hd6 hm' t)
      obtain ⟨a,ha⟩ := missing_plane (by omega) hm'
      rw [he] at ha
      have h₁ := eigenspace_cost k T a
      have h₂ := two_test (h := hd') hd hn hm t (a := a) (by omega) (.inr (by omega))
      omega
    by_cases hh : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1
    · exact (Nat.add_le_add_right hb _).trans (small_test hd hn (by omega) hh t)
    push_neg at hh
    obtain ⟨a,ha⟩ := hh
    have h₁ := eigenspace_cost k T a
    have h₂ := two_test (h := hd') hd hn hm t ha (.inl (by omega))
    omega
  obtain ⟨a,ha⟩ := missing_plane (by omega) hm
  rw [he] at ha
  have h₁ := eigenspace_cost k T a
  have h₂ := one_saving (h := finrank ℂ ((letters T).eigenspace a)) hn (by omega)
  have h₃ := eigenspace_bound hd' T ht t
  rw [(forms_size _ _).2,congrArg (monomialCount (embDim H)) hd,
    show lastDegree H - 1 = 2 by omega] at h₃
  omega

end TerminalGeometry.Terminal.Cubic

end

end CubicMatrixBound

section OperatorCriterion

/-!
# A single matrix test for all large enough relation spaces

The test compares the parameters of the matrix to the codimension
of each of its eigenspaces on forms. The allowance b is zero for
a strict estimate and one for an exact modality estimate.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal

variable {H : HF} {r j b : ℕ}

def OperatorTest (H : HF) (j b : ℕ) : Prop :=
  ∀ (hd : 2 ≤ lastDegree H) (T : Flow.Square (embDim H)), ¬ Flow.Scalar T → ∀ t : ℂ,
    trSize ⊥ (Flow.entries T) + j * finrank ℂ ((Flow.induced hd T).eigenspace t) + j^2 ≤
      j * monomialCount (embDim H) (lastDegree H) + j + b

namespace Shape
variable (h : Shape H r)
include h

theorem off_positive {x : Classes H} (hx : x ∉ topLevel H) :
    0 < min r (lastSize H) := by
  have ht : fiberDimension x < maxFiber H := lt_of_le_of_ne (le_maxFiber x) hx
  have ht := ht.trans_le (h.maximum_le.trans (min_le_left _ _))
  have := h.positive_last
  by_contra! he
  rw [show r = 0 by omega,zero_mul] at ht
  omega

theorem test_bound (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : fiberDimension x < embDim H ^ 2 - 1) :
    count k x + embDim H ^ 2 ≤ r * lastSize H + b := by
  obtain ⟨T,t,hn,hc⟩ := Flow.simultaneous h k hx
  have := hc j hj
  have := ht h.degree T hn t
  omega

theorem test_saving (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H)) :
    Saving H r b := fun k _ hx ↦ h.test_bound ht hj k hx

theorem test_strict (ht : OperatorTest H j 0) (hj : j ≤ min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_boundary (h.test_saving ht hj) k hx

theorem test_upper (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H))
    (hb : b ≤ 1) (k : Subfield ℂ) (x : Classes H) :
    count k x + embDim H ^ 2 ≤ r * lastSize H + 1 :=
  h.saving_upper (h.test_saving ht hj) hb k x

theorem test_exact (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H))
    (hb : b ≤ 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.saving_exact (h.test_saving ht hj) hb

theorem test_dense (ht : OperatorTest H j 0) (hj : j ≤ min r (lastSize H))
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_dense (h.test_saving ht hj) k x

end Shape

end TerminalGeometry.Terminal

end

end OperatorCriterion

section CubicTest

/-!
# The matrix estimate for all cubics in three or more variables

The plane cubic case splits into three ranks. An eigenspace of
dimension at least two on the letters limits the matrix parameters
to six. A cyclic operator gives two coefficients on cubics and a
matrix of full transcendence degree gives one.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal

variable {H : HF} {r j b : ℕ}

theorem plane_cubic_test (hd : lastDegree H = 3) (hn : embDim H = 3) :
    OperatorTest H 1 0 := by
  intro hd' T ht t
  rw [one_pow,one_mul,one_mul,congrArg (monomialCount (embDim H)) hd,
    show monomialCount (embDim H) 3 = 10 by rw [hn]; rfl]
  have h9 : embDim H ^ 2 = 9 := by rw [hn]; rfl
  have hb := (trSize_le ⊥ (Flow.entries_finite T)).trans (Flow.entries_size T)
  by_cases hg : trSize ⊥ (Flow.entries T) = embDim H ^ 2
  · have he := Cubic.eigenspace_size hd (hd' := hd')
      (Cubic.simple (by omega) hg t)
    omega
  by_cases hc : ∀ a, finrank ℂ ((Flow.letters T).eigenspace a) ≤ 1
  · have he := Cubic.eigenspace_size hd (hd' := hd')
      (Cubic.ternary_cyclic (by rw [Module.finrank_pi,Fintype.card_fin,hn]) hc t)
    omega
  push_neg at hc
  obtain ⟨a,ha⟩ := hc
  have he := Flow.eigenspace_cost ⊥ T a
  have h4 : 4 ≤ finrank ℂ ((Flow.letters T).eigenspace a)^2 := Nat.pow_le_pow_left ha 2
  have hh := Flow.eigenspace_bound hd' T ht t
  rw [(Flow.forms_size _ _).2,
    show monomialCount (embDim H) (lastDegree H) = 10 by rw [hn,hd]; rfl,
    show monomialCount (embDim H) (lastDegree H-1) = 6 by rw [hn,hd]; rfl] at hh
  omega

theorem all_cubic_test (hd : lastDegree H = 3) (hn : 3 ≤ embDim H) :
    OperatorTest H 1 0 := by
  rcases hn.eq_or_lt with he|he
  · exact plane_cubic_test hd he.symm
  intro hd' T ht t
  rw [one_pow,one_mul,one_mul,congrArg (monomialCount (embDim H)) hd,add_zero]
  exact Nat.add_le_add_right (Cubic.cost hd he hd' ⊥ ht t) _

end TerminalGeometry.Terminal

end

end CubicTest

section RestrictionNumbers

/-!
# Numerical ranges for restriction

For d ≥ n the smaller terminal dimension is strictly below the
dimension one degree earlier. For d ≥ 4 that earlier dimension is at
least n². Cubics admit a separate estimate with two equations.
-/
open HilbertModality
namespace TerminalGeometry.Terminal.Flow

variable {n d q r m R k : ℕ}

theorem consecutive (hn : 0 < n) (hd : 0 < d) :
    monomialCount n d * d = (n+d-1) * monomialCount n (d-1) := by
  have he := Nat.succ_mul_choose_eq (n+(d-1)-1) (d-1)
  rw [show (n+(d-1)-1).succ = n+d-1 by omega,show (d-1).succ = d by omega] at he
  exact he.symm

theorem smaller_lt (hn : 0 < n) (hd : n ≤ d) (hs : q+r = monomialCount n d) :
    min r q < monomialCount n (d-1) := by
  have hp : 0 < monomialCount n (d-1) := Nat.choose_pos (by omega)
  have ht : monomialCount n d < 2 * monomialCount n (d-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [consecutive hn (by omega),mul_right_comm 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  omega

theorem previous_large (hn : 2 ≤ n) (hd : 4 ≤ d) :
    n^2 ≤ monomialCount n (d-1) := by
  rcases hn.eq_or_lt with he|he
  · rw [← he,Rows.binary_monomials]
    omega
  rw [sq]
  exact (Rows.higher_count he (by omega)).le

theorem previous_strict (hn : 3 ≤ n) (hd : 4 ≤ d) :
    n^2 < monomialCount n (d-1) := by
  rw [sq]
  exact Rows.higher_count hn (by omega)

theorem inner_product (hm : k ≤ m) (hr : m+k ≤ R) :
    k * R + m^2 ≤ m * R + k^2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith only [Nat.mul_le_mul_right s hm]

theorem cubic_cut (hm : 2 ≤ m) (hr : m+2 ≤ monomialCount n 2) :
    n^2 + m^2 + n ≤ m * monomialCount n 2 + 4 := by
  have hq := Rows.quad_twice n
  have := inner_product hm hr
  rw [mul_comm _ 2,mul_add,mul_one,← sq] at hq
  omega

end TerminalGeometry.Terminal.Flow

end RestrictionNumbers

section RestrictionTest

/-!
# Using the hyperplane estimate at any smaller dimension

For cubics one always takes j = 2 as soon as both dimensions
are at least two. For higher degrees j = 1 suffices.
-/
noncomputable section
open HilbertModality Module TerminalGeometry.Presentation TerminalGeometry.Parameters
namespace TerminalGeometry.Terminal

variable {H : HF} {r j b : ℕ}

theorem restriction_test (hj : embDim H ^ 2 + j^2 ≤
    j * monomialCount (embDim H) (lastDegree H-1) + j + b) : OperatorTest H j b := by
  intro hd T ht t
  have hh := Flow.eigenspace_bound hd T ht t
  rw [(Flow.forms_size _ _).2] at hh
  have he := Nat.mul_le_mul_left j hh
  rw [mul_add] at he
  have hc := (trSize_le ⊥ (Flow.entries_finite T)).trans (Flow.entries_size T)
  omega

theorem degree_four_test (hd : 4 ≤ lastDegree H) (hn : 2 ≤ embDim H) :
    OperatorTest H 1 0 := by
  apply restriction_test
  rw [one_pow,one_mul]
  have := Flow.previous_large hn hd
  omega

theorem two_cubics_test (hd : lastDegree H = 3) (hn : 2 ≤ embDim H) :
    OperatorTest H 2 0 := by
  apply restriction_test
  rw [hd,show 3-1 = (2 : ℕ) by rfl,mul_comm 2,Rows.quad_twice,mul_add,mul_one,← sq]
  omega

namespace Shape
variable (h : Shape H r)
include h

theorem higher_all_strict (hd : 4 ≤ lastDegree H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have hm := h.off_positive hx
  have hn := two_letters h.letters_pos h.positive_last (by omega) h.slots
  exact h.test_strict (degree_four_test hd hn) hm k hx

theorem two_cubics_strict (hd : lastDegree H = 3) (hm : 2 ≤ min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have hn := two_letters h.letters_pos h.positive_last (by omega) h.slots
  exact h.test_strict (two_cubics_test hd hn) hm k hx

end Shape

end TerminalGeometry.Terminal

end

end RestrictionTest
