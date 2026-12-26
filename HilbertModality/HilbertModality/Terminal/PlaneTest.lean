import HilbertModality.Terminal.PlaneModels
import HilbertModality.Terminal.Spectra
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section ExactRank

/-!
# Exact row rank over the rationals, certified over the complex numbers

Use the first nonzero coordinate of each surviving row. The list of
rows may contain zero rows and dependencies in any order.
-/
open Module

namespace TerminalGeometry.ExactRank

variable {n : ℕ} {x y : Fin n → ℚ} {i : Fin n}

def pivot (x : Fin n → ℚ) : Option (Fin n) :=
  (List.finRange n).find? (fun i ↦ decide (x i ≠ 0))

theorem pivot_ne (h : pivot x = some i) : x i ≠ 0 := by
  unfold pivot at h
  simpa using List.find?_some h

theorem pivot_none : pivot x = none ↔ x = 0 := by
  simp [pivot,List.find?_eq_none,funext_iff]

/-- Materialize each row before looking for the next pivot. Splitting the
two maps prevents repeated evaluation of earlier elimination steps. -/
@[noinline] def materialize (xs : List (Fin n → ℚ)) : List (Vector ℚ n) :=
  xs.map Vector.ofFn

def cache (xs : List (Fin n → ℚ)) : List (Fin n → ℚ) :=
  (materialize xs).map fun a i ↦ a[i]

theorem cache_eq (xs : List (Fin n → ℚ)) : cache xs = xs := by
  have h : (fun x : Fin n → ℚ ↦ fun i : Fin n ↦ (Vector.ofFn x)[i]) = id := by
    funext x i
    simp
  rw [cache,materialize,List.map_map]
  exact (congrArg (fun f ↦ xs.map f) h).trans (List.map_id _)

def clearAt (x : Fin n → ℚ) (i : Fin n) (y : Fin n → ℚ) : Fin n → ℚ :=
  let a := y i / x i
  fun j ↦ y j - a * x j

def rows (l : List (Fin n → ℚ)) : ℕ :=
  match l with
  | [] => 0
  | x :: xs =>
    match pivot x with
    | none => rows xs
    | some i => rows (cache (xs.map (clearAt x i))) + 1
termination_by l.length
decreasing_by all_goals simp [cache_eq]

noncomputable def extend (x : Fin n → ℚ) : Fin n → ℂ := fun i ↦ x i

noncomputable def space (l : List (Fin n → ℚ)) :=
  Submodule.span ℂ (extend '' {x | x ∈ l})

theorem cons (x : Fin n → ℚ) (xs : List (Fin n → ℚ)) :
    space (x::xs) = Submodule.span ℂ {extend x} ⊔ space xs := by
  rw [space,show {y | y ∈ x :: xs} = insert x {y | y ∈ xs} by ext; simp,
    Set.image_insert_eq,Submodule.span_insert]
  rfl

theorem row_mem {l : List (Fin n → ℚ)} (h : x ∈ l) : extend x ∈ space l :=
  Submodule.subset_span ⟨_,h,rfl⟩

theorem clear_eq (x y : Fin n → ℚ) (i : Fin n) :
    extend (clearAt x i y) = extend y - ((y i : ℂ)/(x i : ℂ)) • extend x := by
  ext j
  simp [extend,clearAt]

theorem span_clear (x : Fin n → ℚ) (xs : List (Fin n → ℚ)) (i : Fin n) :
    space (x :: xs.map (clearAt x i)) = space (x :: xs) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain rfl|hm := List.mem_cons.mp hy
    · exact row_mem (List.mem_cons_self ..)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    rw [clear_eq]
    exact Submodule.sub_mem _ (row_mem (List.mem_cons_of_mem _ hz))
      (Submodule.smul_mem _ _ (row_mem (List.mem_cons_self ..)))
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain rfl|hm := List.mem_cons.mp hy
  · exact row_mem (List.mem_cons_self ..)
  have hh : extend (clearAt x i y) ∈ space (x :: xs.map (clearAt x i)) :=
    row_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
  rw [clear_eq] at hh
  simpa using Submodule.add_mem _ hh (Submodule.smul_mem _ ((y i : ℂ)/(x i : ℂ))
    (row_mem (List.mem_cons_self ..)))

theorem misses (h : x i ≠ 0) (xs : List (Fin n → ℚ)) :
    extend x ∉ space (xs.map (clearAt x i)) := by
  have he : space (xs.map (clearAt x i)) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    change (↑(u i - u i / x i * x i) : ℂ) = 0
    rw [div_mul_cancel₀ _ h,sub_self,Rat.cast_zero]
  intro hx
  have hz : (↑(x i) : ℂ) = 0 := he hx
  exact h (by exact_mod_cast hz)

theorem step (h : x i ≠ 0) (xs : List (Fin n → ℚ)) :
    finrank ℂ (space (x::xs)) = finrank ℂ (space (xs.map (clearAt x i))) + 1 := by
  have hx : extend x ≠ 0 := by
    intro he
    exact misses h xs (by rw [he]; exact Submodule.zero_mem _)
  let U := space (xs.map (clearAt x i))
  have hd := (Submodule.disjoint_span_singleton' (K := ℂ) hx).mpr (misses h xs)
  rw [← span_clear x xs i,cons,sup_comm]
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {extend x})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx] at he
  exact he

theorem correct (xs : List (Fin n → ℚ)) : rows xs = finrank ℂ (space xs) := by
  cases xs with
  | nil =>
    have h : {x | x ∈ ([] : List (Fin n → ℚ))} = ∅ := by ext; simp
    rw [space,h,Set.image_empty,Submodule.span_empty,finrank_bot,rows]
  | cons x xs =>
    rw [rows]
    cases h : pivot x with
    | none =>
      have he := pivot_none.mp h
      subst x
      rw [cons,show extend (0 : Fin n → ℚ) = 0 by ext; simp [extend],
        Submodule.span_singleton_eq_bot.mpr rfl,bot_sup_eq]
      exact correct _
    | some i =>
      simp only [cache_eq]
      rw [step (pivot_ne h)]
      exact congrArg (· + 1) (correct _)
termination_by xs.length
decreasing_by all_goals simp

theorem space_of_rows {α : Type} (l : List α) (hl : ∀ i, i ∈ l)
    (x : α → Fin n → ℚ) (y : α → Fin n → ℂ)
    (he : ∀ i, extend (x i) = y i) :
    space (l.map x) = Submodule.span ℂ (Set.range y) := by
  unfold space
  congr 1
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨i,(he i).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨x i,List.mem_map_of_mem (hl i),he i⟩

end TerminalGeometry.ExactRank

end ExactRank

section PlaneGrid

/-! A unisolvent ten-point grid over any field of characteristic zero. -/
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

abbrev Data (R : Type) := Fin 10 → R
abbrev Triple (R : Type) := R × R × R

variable {R : Type}

/-- Ordinary coefficients, in decreasing lexicographic order. -/
def polynomial [CommRing R] (c : Data R) (p : Triple R) :=
  let (x,y,z) := p
  c 0*x^3 + c 1*x^2*y + c 2*x^2*z + c 3*x*y^2 + c 4*x*y*z +
  c 5*x*z^2 + c 6*y^3 + c 7*y^2*z + c 8*y*z^2 + c 9*z^3

def grid [CommRing R] (i : Fin 10) : Triple R :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)
  | 3 => (1,1,0)
  | 4 => (1,-1,0)
  | 5 => (1,0,1)
  | 6 => (1,0,-1)
  | 7 => (0,1,1)
  | 8 => (0,1,-1)
  | _ => (1,1,1)

def interpolate [Field R] (p : Data R) (i : Fin 10) : R :=
  match i.val with
  | 0 => p 0
  | 1 => (p 3-p 4)/2-p 1
  | 2 => (p 5-p 6)/2-p 2
  | 3 => (p 3+p 4)/2-p 0
  | 4 => p 9-p 3-p 5-p 7+p 0+p 1+p 2
  | 5 => (p 5+p 6)/2-p 0
  | 6 => p 1
  | 7 => (p 7-p 8)/2-p 2
  | 8 => (p 7+p 8)/2-p 1
  | _ => p 2

set_option maxHeartbeats 600000 in
theorem interpolate_grid [Field R] [CharZero R] (p : Data R) (i : Fin 10) :
    polynomial (interpolate p) (grid i) = p i := by
  fin_cases i <;> dsimp [interpolate,polynomial,grid] <;> ring

set_option maxHeartbeats 600000 in
theorem grid_injective [Field R] [CharZero R] (c : Data R) :
    interpolate (fun i ↦ polynomial c (grid i)) = c := by
  funext i
  fin_cases i <;> dsimp [interpolate,polynomial,grid] <;> ring

open Module

noncomputable def make (c : Data ℂ) : W relH :=
  c 0 • mon 0 0 0 + c 1 • mon 0 0 1 + c 2 • mon 0 0 2 + c 3 • mon 0 1 1 +
  c 4 • mon 0 1 2 + c 5 • mon 0 2 2 + c 6 • mon 1 1 1 + c 7 • mon 1 1 2 +
  c 8 • mon 1 2 2 + c 9 • mon 2 2 2

theorem make_eval (c : Data ℂ) (p : V) : evaluate (make c) p = polynomial c p := by
  simp only [make,eval_add,eval_smul,eval_mon]
  simp [components,polynomial]
  ring

noncomputable def samples : W relH →ₗ[ℂ] Vec 10 :=
  LinearMap.pi fun i ↦ sample (H := relH) (coords.symm (grid i))

theorem samples_apply (z : W relH) (i : Fin 10) :
    samples z i = evaluate z (grid i) := rfl

theorem samples_surjective : Function.Surjective samples := by
  intro y
  refine ⟨make (interpolate y),?_⟩
  funext i
  rw [samples_apply,make_eval,interpolate_grid]

theorem samples_injective : Function.Injective samples := by
  have := finiteDimensional_trunc relH
  have he : finrank ℂ (W relH) = finrank ℂ (Vec 10) := by
    rw [relShape.size,finrank_pi,Fintype.card_fin]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr samples_surjective

theorem make_ne_zero (c : Data ℂ) : make c ≠ 0 ↔ ∃ i, polynomial c (grid i) ≠ 0 := by
  rw [← samples_injective.ne_iff,map_zero,Function.ne_iff]
  simp only [samples_apply,make_eval,Pi.zero_apply]

end TerminalGeometry.TernaryCubic.Input

end PlaneGrid

section PlaneDerivative

/-! A central difference computes the infinitesimal action exactly on cubics. -/
noncomputable section
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

open Module

open Flow MvPolynomial

def changeAt (i j : Fin 3) : Square 3 := Pi.single i (basisVector j)

theorem letter_action (i j : Fin 3) (x y : Vec 3) :
    aeval x (fieldMap 3 (changeAt i j) (linearForm y)) = y i*x j := by
  rw [field_linear,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,eval_linear,changeAt,Pi.single_eq_same,SymSq.dual_basis]
    rfl
  intro k _ hk
  rw [changeAt,Pi.single_eq_of_ne hk,map_smul,eval_linear,map_zero,LinearMap.zero_apply,
    smul_zero]

theorem central (i j : Fin 3) (x : Vec 3) {p : Poly 3} (hp : p ∈ Terminal.Forms relH) :
    aeval x (fieldMap 3 (changeAt i j) p) = x j *
      (aeval (x + basisVector i) p - aeval (x - basisVector i) p -
        2*aeval (basisVector i) p)/2 := by
  have h : p ∈ Submodule.span ℂ (Set.range fun y : Vec 3 ↦ linearForm y ^ 3) :=
    forms_span (H := relH) hp
  clear hp
  induction h using Submodule.span_induction with
  | mem p h =>
    obtain ⟨y,rfl⟩ := h
    have he : SymSq.dual 3 y (basisVector i) = y i := by
      rw [SymSq.dual_symm,SymSq.dual_basis]
    rw [Derivation.leibniz_pow,smul_eq_mul,map_nsmul,map_mul,letter_action]
    simp only [map_pow,eval_linear,map_add,map_sub,he]
    norm_num
    ring
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add,hp,hq]; ring
  | smul c p _ hp => simp only [Derivation.map_smul,map_smul,smul_eq_mul,hp]; ring

end TerminalGeometry.TernaryCubic.Input

end

end PlaneDerivative

section EquationMotion

/-! The tangent directions to the affine cone over a projective orbit. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} (h : Shape H 1) {z : W H}

def motion (z : W H) : Square (embDim H) →ₗ[ℂ] W H where
  toFun T := homogeneousEquiv H (induced h.degree T ((homogeneousEquiv H).symm z))
  map_add' T U := by
    rw [← map_add]
    apply congrArg (homogeneousEquiv H)
    apply Subtype.ext
    simp only [induced_apply,Submodule.coe_add,map_add,Derivation.add_apply]
  map_smul' c T := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg (homogeneousEquiv H)
    apply Subtype.ext
    simp only [induced_apply,Submodule.coe_smul,map_smul,Derivation.smul_apply]

theorem motion_stabilizes (hz : z ≠ 0) (T : Square (embDim H)) :
    T ∈ stabilizer (h.line hz) ↔ motion h z T ∈ Submodule.span ℂ {z} := by
  rw [← h.plane_line hz]
  let a := h.line hz
  let p := (homogeneousEquiv H).symm z
  have he : relations a = Submodule.span ℂ {p} := by
    simp only [a,relations,h.plane_line,Submodule.map_span,Set.image_singleton,p]
    rfl
  change _ ↔ proj H (induced h.degree T p).val ∈ a.J
  rw [← relation_mem,he]
  constructor
  · intro ht
    rw [← he,relation_mem]
    exact ht ⟨p,by rw [he]; exact Submodule.mem_span_singleton_self _⟩
  intro hf f
  have hf' : f.val ∈ Submodule.span ℂ {p} := by rw [← he]; exact f.property
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hf'
  change proj H (induced h.degree T f.val).val ∈ a.J
  rw [← relation_mem,← hc,he,map_smul]
  exact Submodule.smul_mem _ _ hf

def augmented (z : W H) : (Square (embDim H) × ℂ) →ₗ[ℂ] W H :=
  (motion h z).comp (LinearMap.fst _ _ _) + (LinearMap.snd _ _ _).smulRight z

theorem augmented_apply (z : W H) (T : Square (embDim H)) (c : ℂ) :
    augmented h z (T,c) = motion h z T + c • z := rfl

def forgetScalar (hz : z ≠ 0) :
    LinearMap.ker (augmented h z) →ₗ[ℂ] stabilizer (h.line hz) :=
  ((LinearMap.fst _ _ _).comp (LinearMap.ker (augmented h z)).subtype).codRestrict _
    (by
      rintro ⟨⟨T,c⟩,hp⟩
      rw [LinearMap.mem_ker,augmented_apply] at hp
      apply (motion_stabilizes h hz T).mpr
      exact Submodule.mem_span_singleton.mpr ⟨-c,by
        rw [neg_smul,eq_neg_of_add_eq_zero_left hp]⟩)

private theorem zero_augmented {M : Type} [AddCommGroup M] [Module ℂ M]
    {z : M} (hz : z ≠ 0) {c : ℂ} (h : 0 + c • z = 0) : c = 0 :=
  (smul_eq_zero.mp ((zero_add _).symm.trans h)).resolve_right hz

private theorem minus_augmented {M : Type} [AddCommGroup M] [Module ℂ M]
    {z u : M} {c : ℂ} (h : c • z = u) : u + (-c) • z = 0 := by
  rw [neg_smul,h,add_neg_cancel]

theorem forget_bijective (hz : z ≠ 0) : Function.Bijective (forgetScalar h hz) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨T,c⟩,hp⟩ he
    have ht : T = 0 := congrArg Subtype.val he
    subst T
    rw [LinearMap.mem_ker,augmented_apply,map_zero] at hp
    have hc := zero_augmented hz hp
    subst c
    rfl
  rintro ⟨T,hT⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((motion_stabilizes h hz T).mp hT)
  refine ⟨⟨(T,-c),?_⟩,rfl⟩
  rw [LinearMap.mem_ker,augmented_apply]
  exact minus_augmented hc

theorem affine_rank (hz : z ≠ 0) :
    finrank ℂ (LinearMap.range (augmented h z)) = fiberDimension (h.point hz) + 1 := by
  have he := (augmented h z).finrank_range_add_finrank_ker
  have hk := (LinearEquiv.ofBijective _ (forget_bijective h hz)).finrank_eq
  have hs := stabilizer_dimension h (a := h.line hz) (b := h.point hz) rfl
  rw [hk] at he
  simp [Square,Module.finrank_prod,Module.finrank_pi_fintype,← sq] at he
  rw [← hs] at he
  exact Nat.add_right_cancel (he.trans (add_right_comm _ _ _))

end TerminalGeometry.Terminal.Flow

end

end EquationMotion

section EquationColumns

/-! The equation and its n² elementary variable changes span the affine motion space. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module TerminalGeometry.Presentation
namespace TerminalGeometry.Terminal.Flow

variable {H : HF} (h : Shape H 1) {z : W H}

abbrev Slot (n : ℕ) := Option (Fin n × Fin n)

def directions {n : ℕ} : Slot n → Square n × ℂ
  | none => (0,1)
  | some (i,j) => (Pi.single i (basisVector j),0)

theorem decompose {n : ℕ} (T : Square n) :
    ∑ i, ∑ j, T i j • (Pi.single i (basisVector j) : Square n) = T := by
  funext a b
  simp [Finset.sum_apply,Pi.single_apply,basisVector,ite_apply]

theorem span_directions (n : ℕ) :
    Submodule.span ℂ (Set.range (directions (n := n))) = ⊤ := by
  apply top_unique
  rintro ⟨T,c⟩ _
  have he : (T,c) = c • directions none +
      ∑ i, ∑ j, T i j • directions (some (i,j)) := by
    ext
    · have hh := decompose T
      simpa [directions,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply] using
        congrFun (congrFun hh.symm _ ) _
    simp [directions,Prod.snd_sum]
  rw [he]
  have hm (i : Slot n) : directions i ∈ Submodule.span ℂ (Set.range directions) :=
    Submodule.subset_span (Set.mem_range_self _)
  exact Submodule.add_mem _ (Submodule.smul_mem _ c (hm _))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hm _))

def column (z : W H) : Slot (embDim H) → W H := augmented h z ∘ directions

theorem span_columns (z : W H) :
    Submodule.span ℂ (Set.range (column h z)) = LinearMap.range (augmented h z) := by
  rw [column,Set.range_comp,← Submodule.map_span,span_directions,Submodule.map_top]

theorem sampled_rank {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (L : W H →ₗ[ℂ] Y) (hl : Function.Injective L) (hz : z ≠ 0) :
    finrank ℂ (Submodule.span ℂ (Set.range (L ∘ column h z))) =
      fiberDimension (h.point hz) + 1 := by
  rw [Set.range_comp,← Submodule.map_span,span_columns,
    ← (Submodule.equivMapOfInjective _ hl _).finrank_eq,affine_rank h hz]

end TerminalGeometry.Terminal.Flow

end

end EquationColumns

section PlaneDirections

/-! Ten sample rows for the equation and the nine infinitesimal changes. -/
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

open Flow

variable {R : Type} [Field R]

def axis (i : Fin 3) : Triple R :=
  (if i = 0 then 1 else 0,if i = 1 then 1 else 0,if i = 2 then 1 else 0)

def coordinate (x : Triple R) (i : Fin 3) : R :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

def direction (F : Triple R → R) (x : Triple R) : Slot 3 → R
  | none => F x
  | some (i,j) =>
    coordinate x j * (F (x+axis i) - F (x-axis i) - 2*F (axis i))/2

theorem coords_axis (i : Fin 3) : Conics.coords (basisVector i) = axis i := by
  change (basisVector i 0,basisVector i 1,basisVector i 2) = _
  fin_cases i <;> simp [basisVector,Pi.single_apply,axis]

theorem coords_component (x : Vec 3) (i : Fin 3) :
    coordinate (Conics.coords x) i = x i := by
  fin_cases i <;> rfl

theorem direction_entry (z : W relH) (x : V) (i j : Fin 3) :
    evaluate (motion relShape z (changeAt i j)) x =
      direction (evaluate z) x (some (i,j)) := by
  obtain ⟨y,rfl⟩ := Conics.coords.surjective x
  obtain ⟨p,rfl⟩ := (homogeneousEquiv relH).surjective z
  have he : motion relShape (homogeneousEquiv relH p) (changeAt i j) =
      homogeneousEquiv relH (induced relShape.degree (changeAt i j) p) := by
    change homogeneousEquiv relH
      (induced _ _ ((homogeneousEquiv relH).symm (homogeneousEquiv relH p))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [he,direction,coords_component,← coords_axis,← map_add,← map_sub]
  simp only [evaluate,LinearEquiv.symm_apply_apply,sample_form,induced_apply]
  exact central i j y p.property

theorem column_eval (z : W relH) (i : Slot 3) (x : V) :
    evaluate (column relShape z i) x = direction (evaluate z) x i := by
  rcases i with _ | ⟨i,j⟩
  · change evaluate (motion relShape z 0 + (1:ℂ) • z) x = evaluate z x
    rw [eval_add,eval_smul,map_zero,eval_zero,Pi.zero_apply,one_mul,zero_add]
  change evaluate (motion relShape z (changeAt i j) + (0:ℂ) • z) x = _
  rw [eval_add,eval_smul,zero_mul,add_zero,direction_entry]

end TerminalGeometry.TernaryCubic.Input

end PlaneDirections

section PlaneRationalRank

/-! Rational evaluation and complex orbit rank. -/
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

open Flow

def changeBase (x : Triple ℚ) : V := (x.1,x.2.1,x.2.2)

def Extends (f : Triple ℚ → ℚ) (F : V → ℂ) : Prop :=
  ∀ x, (f x:ℂ) = F (changeBase x)

theorem change_add (x y : Triple ℚ) :
    changeBase (x+y) = changeBase x + changeBase y := by
  simp [changeBase,Prod.ext_iff]

theorem change_sub (x y : Triple ℚ) :
    changeBase (x-y) = changeBase x - changeBase y := by
  simp [changeBase,Prod.ext_iff]

theorem change_axis (i : Fin 3) : changeBase (axis i) = axis i := by
  fin_cases i <;> simp [changeBase,axis]

theorem change_coord (x : Triple ℚ) (i : Fin 3) :
    (coordinate (R := ℚ) x i : ℂ) = coordinate (changeBase x) i := by
  fin_cases i <;> rfl

theorem change_grid (i : Fin 10) : changeBase (grid i) = grid i := by
  fin_cases i <;> dsimp [grid] <;> simp [changeBase]

theorem extends_make (c : Data ℚ) :
    Extends (polynomial c) (evaluate (make (ExactRank.extend c))) := by
  intro x
  rw [make_eval]
  simp [changeBase,ExactRank.extend,polynomial]

variable {f : Triple ℚ → ℚ} {F : V → ℂ} {z : W relH}

def slots : List (Slot 3) :=
  none :: (List.finRange 3).flatMap (fun i ↦ (List.finRange 3).map (fun j ↦ some (i,j)))

theorem mem_slots (s : Slot 3) : s ∈ slots := by
  rcases s with _ | ⟨i,j⟩
  · exact List.mem_cons_self ..
  simp [slots]

def row (f : Triple ℚ → ℚ) (s : Slot 3) : Data ℚ :=
  fun i ↦ direction f (grid i) s

def rowRank (f : Triple ℚ → ℚ) : ℕ := ExactRank.rows (ExactRank.cache (slots.map (row f)))

theorem direction_cast (h : Extends f F) (s : Slot 3) (x : Triple ℚ) :
    (direction (R := ℚ) f x s : ℂ) = direction F (changeBase x) s := by
  rcases s with _ | ⟨i,j⟩
  · exact h _
  unfold Extends at h
  simp only [direction,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,h,
    change_coord,change_add,change_sub,change_axis]

theorem row_cast (h : Extends f (evaluate z)) (s : Slot 3) :
    ExactRank.extend (row f s) = samples (column relShape z s) := by
  ext i
  rw [samples_apply,column_eval]
  unfold ExactRank.extend row
  rw [direction_cast h,change_grid]

theorem rank_correct (h : Extends f (evaluate z)) (hz : z ≠ 0) :
    rowRank f = fiberDimension (relShape.point hz) + 1 := by
  rw [rowRank,ExactRank.cache_eq,ExactRank.correct,ExactRank.space_of_rows slots mem_slots _
    (samples ∘ column relShape z) (row_cast h)]
  exact sampled_rank relShape samples samples_injective hz

end TerminalGeometry.TernaryCubic.Input

end PlaneRationalRank

section RationalHessian

/-! Six entries suffice to evaluate the Hessian on the whole pencil. -/
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

variable {f : Triple ℚ → ℚ} {F : V → ℂ}

structure Jet where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  g : ℚ

def Jet.entry (m : Jet) (i j : Fin 3) : ℚ :=
  !![m.a,m.b,m.c;m.b,m.d,m.e;m.c,m.e,m.g] i j

def Jet.hess (m : Jet) : ℚ :=
  (m.a*m.d*m.g - m.a*m.e^2 - m.b^2*m.g + 2*m.b*m.c*m.e - m.c^2*m.d)/24

def Jet.combine (x y : Jet) (s : ℚ) : Jet :=
  ⟨x.a+s*y.a,x.b+s*y.b,x.c+s*y.c,x.d+s*y.d,x.e+s*y.e,x.g+s*y.g⟩

def entries (f : Triple ℚ → ℚ) (x : Triple ℚ) : Jet :=
  let t := f x
  let p (i : Fin 3) := f (axis i) - f (x+axis i)
  let b (i j : Fin 3) := f (x+axis i+axis j) - f (axis i+axis j) + t + p i + p j
  ⟨b 0 0,b 0 1,b 0 2,b 1 1,b 1 2,b 2 2⟩

def hessian (f : Triple ℚ → ℚ) (x : Triple ℚ) : ℚ := (entries f x).hess

def Jet.Matches (m : Jet) (F : V → ℂ) (x : V) : Prop :=
  ∀ i j, (m.entry i j : ℂ) = jet F x i j

theorem Jet.Matches.det {m : Jet} {x : V} (h : m.Matches F x) : (m.hess:ℂ) = Hess F x := by
  unfold Jet.Matches at h
  rw [Hess,Matrix.det_fin_three]
  simp only [← h]
  simp [Jet.hess,Jet.entry]
  ring

theorem axis_base (i : Fin 3) : axis i = base i := by fin_cases i <;> simp [axis,base]

theorem diff_symm (F : V → ℂ) (x u v) : diff F x u v = diff F x v u := by
  simp only [diff,add_assoc,add_comm u v]
  ring

theorem entries_match (h : Extends f F) (x : Triple ℚ) :
    (entries f x).Matches F (changeBase x) := by
  have he (i j : Fin 3) : (↑(f (x+axis i+axis j) - f (axis i+axis j) + f x +
      (f (axis i) - f (x+axis i)) + (f (axis j) - f (x+axis j))) : ℂ) =
      diff F (changeBase x) (base i) (base j) := by
    unfold Extends at h
    simp only [Rat.cast_add,Rat.cast_sub,h,change_add,change_axis,axis_base,diff]
    ring
  intro i j
  change _ = diff _ _ _ _
  fin_cases i <;> fin_cases j
  all_goals first | exact he _ _ | rw [diff_symm]; exact he _ _

theorem extends_hessian (h : Extends f F) : Extends (hessian f) (Hess F) :=
  fun x ↦ (entries_match h x).det

theorem Jet.combine_entry (m n : Jet) (s : ℚ) (i j) :
    (m.combine n s).entry i j = m.entry i j + s*n.entry i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem Jet.Matches.pencil {x : V} {m n : Jet}
    (h : m.Matches F x) (hn : n.Matches (Hess F) x) (s : ℚ) :
    (m.combine n s).Matches (TernaryCubic.pencil F s) x := by
  intro i j
  rw [Jet.combine_entry,Rat.cast_add,Rat.cast_mul,h i j,hn i j]
  simp only [jet,Matrix.of_apply,diff,TernaryCubic.pencil]
  ring

def recover (f : Triple ℚ → ℚ) (x : Triple ℚ) : ℚ × ℚ :=
  let z := f x
  let m := entries f x
  let n := entries (hessian f) x
  let p := fun s ↦ (m.combine n s).hess
  let a := p 1
  let b := p (-1)
  let i := (p 2 - p (-2) - 8*(a-b))/12
  let j := (2*i*m.hess-z*(a+b-2*m.hess))/6
  (i/z,j/z^2)

theorem recover_correct {i j : ℂ} (h : Extends f F) (hv : Values F i j)
    {x : Triple ℚ} (hx : f x ≠ 0) :
    ((recover f x).1:ℂ) = i ∧ ((recover f x).2:ℂ) = j := by
  have hm := entries_match h x
  have hn := entries_match (extends_hessian h) x
  have hh (s : ℚ) := (hm.pencil hn s).det
  have hz : F (changeBase x) ≠ 0 := by rw [← h x]; exact_mod_cast hx
  have hi := (hv (changeBase x)).1
  have hj := (hv (changeBase x)).2
  unfold readJ readI at hj
  unfold readI at hi
  simp only [recover,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_add,hh,hm.det,h x,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat]
  rw [hj,hi,mul_div_cancel_right₀ _ hz,mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
  exact ⟨rfl,rfl⟩

end TerminalGeometry.TernaryCubic.Input

end RationalHessian

section CubicPlaneLabel

/-! Exact rational labels for the common diagram. -/
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

inductive Label where
  | pure
  | double
  | concurrent
  | triangle
  | tangent
  | secant
  | cusp
  | regular (t : Option ℚ)
  deriving Repr, DecidableEq

noncomputable def Label.vertex : Label → Vertex
  | .pure => .pure
  | .double => .double
  | .concurrent => .concurrent
  | .triangle => .triangle
  | .tangent => .tangent
  | .secant => .secant
  | .cusp => .cusp
  | .regular t => .regular (t.map (fun x : ℚ ↦ (x:ℂ)))

theorem Label.injective : Function.Injective vertex := by
  intro l m
  cases l <;> cases m <;> simp [vertex]
  rename_i t s
  cases t <;> cases s <;> simp

def code (d : ℕ) : Option (Option ℚ) → Label
  | none =>
    if d = 3 then .pure else if d = 5 then .double else if d = 6 then .concurrent
    else if d = 7 then .tangent else .cusp
  | some t => if d = 7 then .triangle else if d = 8 then .secant else .regular t

def key (a b : ℚ) : Option (Option ℚ) :=
  if a = 0 ∧ b = 0 then none else some (if b = 0 then none else some (a^3/b^2))

noncomputable def castKey (k : Option (Option ℚ)) : Option (Option ℂ) :=
  k.map (Option.map (fun x : ℚ ↦ (x:ℂ)))

theorem key_cast (a b : ℚ) : castKey (key a b) = keyOf a b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [castKey,key,keyOf,parameter,ha,hb]

theorem code_correct {k : Option (Option ℚ)} {v : Vertex} (h : castKey k = v.key) :
    (code (rank v+1) k).vertex = v := by
  cases k <;> cases v <;> simp_all [code,rank,Vertex.key,castKey,Label.vertex]

end TerminalGeometry.TernaryCubic.Input

end CubicPlaneLabel

section PlaneProbe

/-!
# Recovery from ten ordinary coefficients, including every singular input

The output records the affine rank, the two Hessian scalars and a nonzero
sample. The label depends only on the projective invariant and the rank.
-/
open HilbertModality TerminalGeometry.Presentation TerminalGeometry.Terminal
open HilbertModality.Conics (V coords)
namespace TerminalGeometry.TernaryCubic.Input

structure Probe where
  index : Fin 10
  dimension : ℕ
  i : ℚ
  j : ℚ
  deriving Repr, DecidableEq

def Probe.label (p : Probe) := code p.dimension (key p.i p.j)

def probe (c : Data ℚ) : Option Probe :=
  let f := polynomial c
  (ExactRank.pivot (fun i : Fin 10 ↦ f (grid i))).map fun i ↦
    let h := recover f (grid i)
    ⟨i,rowRank f,h.1,h.2⟩

def classify (c : Data ℚ) : Option Label := (probe c).map Probe.label

noncomputable def equation (c : Data ℚ) : W relH := make (ExactRank.extend c)

variable {c : Data ℚ} {p : Probe}

theorem probe_none : probe c = none ↔ c = 0 := by
  simp only [probe,Option.map_eq_none_iff,ExactRank.pivot_none]
  constructor
  · intro he
    rw [← grid_injective c,he]
    funext i
    fin_cases i <;> dsimp [interpolate] <;> ring
  rintro rfl
  funext i
  simp [polynomial]

theorem classify_none : classify c = none ↔ c = 0 := by
  rw [classify,Option.map_eq_none_iff,probe_none]

theorem equation_ne : equation c ≠ 0 ↔ c ≠ 0 := by
  rw [Ne,Ne,← probe_none,probe,Option.map_eq_none_iff,ExactRank.pivot_none,
    ← ne_eq,← ne_eq,equation,make_ne_zero,Function.ne_iff]
  apply exists_congr
  intro i
  have he := extends_make c (grid i)
  rw [change_grid,make_eval] at he
  rw [← he,Pi.zero_apply]
  simp

theorem probe_spec (h : probe c = some p) :
    ∃ hz : equation c ≠ 0,
      polynomial c (grid p.index) ≠ 0 ∧
      p.dimension = fiberDimension (relShape.point hz) + 1 ∧
      Values (evaluate (equation c)) p.i p.j := by
  have hz := (equation_ne (c := c)).mpr (mt probe_none.mpr (by simp [h]))
  obtain ⟨w,hw⟩ := eval_listed hz
  obtain ⟨r,_,hv⟩ := w.signature.orbit hw.symm
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  have he : polynomial c (grid x) ≠ 0 := ExactRank.pivot_ne hx
  obtain ⟨hi,hj⟩ := recover_correct (extends_make c) hv he
  refine ⟨hz,he,rank_correct (extends_make c) hz,?_⟩
  simpa only [hi,hj] using hv

theorem probe_correct (h : probe c = some p) (hz : equation c ≠ 0) :
    relShape.point hz = diagram p.label.vertex := by
  obtain ⟨_,_,hr,hv⟩ := probe_spec h
  obtain ⟨v,he⟩ := eval_listed hz
  have hc := (class_iff hz v).mpr he
  rw [hc,dimensions] at hr
  obtain ⟨r,hne,hv'⟩ := v.signature.orbit he.symm
  obtain ⟨h₁,h₂⟩ := hv.unique hv' (eval_ne_iff.mpr hz)
  have hk : castKey (key p.i p.j) = v.key := by
    rw [key_cast,h₁,h₂,keyOf_scale _ _ hne,v.read_key]
  rw [Probe.label,hr,code_correct hk]
  exact hc

theorem classify_iff (l : Label) :
    classify c = some l ↔
      ∃ hz : equation c ≠ 0, relShape.point hz = diagram l.vertex := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz,_⟩ := probe_spec hp
    exact ⟨hz,probe_correct hp hz⟩
  rintro ⟨hz,he⟩
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (mt probe_none.mp (equation_ne.mp hz))
  have hl := Label.injective (diagram.injective ((probe_correct hp hz).symm.trans he))
  rw [classify,hp,Option.map_some,hl]

theorem dual_classify_iff (l : Label) :
    classify c = some l ↔
      ∃ hz : equation c ≠ 0, polarPair.dual (relShape.point hz) = dualDiagram l.vertex := by
  rw [classify_iff]
  apply exists_congr
  intro hz
  exact (polarPair.dualEquiv.injective.eq_iff).symm

end TerminalGeometry.TernaryCubic.Input

end PlaneProbe
