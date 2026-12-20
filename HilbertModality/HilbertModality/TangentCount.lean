import HilbertModality.WordTransport
import HilbertModality.MatrixEntries

/-! Counting the available tangent matrices and then the fibres with equal tangent data. -/
noncomputable section
namespace HilbertModality.Rows.Motion
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r k n : ℕ}
variable {R : (ι → ℂ) → System} {P : Set (ι → ℂ)} {S : System}

section
variable [Fintype ι] [Fintype κ] {b : ℕ}

theorem projection (T : Relation κ ι) (ht : ConstructibleSet (graph T))
    (U : Set (κ → ℂ)) (hb : affineDim U ≤ natDim b)
    (hk : ∀ a ∈ U, affineDim (T a) ≤ natDim k) :
    affineDim {x | ∃ a ∈ U, x ∈ T a} ≤ natDim (b+k) := by
  let f := fun z : κ ⊕ ι → ℂ ↦ z ∘ Sum.inr
  have he : {x | ∃ a ∈ U, x ∈ T a} = f '' overSet T U := by
    ext x
    constructor
    · rintro ⟨a,ha,hx⟩
      exact ⟨Sum.elim a x,⟨ha,hx⟩,rfl⟩
    rintro ⟨z,⟨ha,hz⟩,rfl⟩
    exact ⟨_,ha,hz⟩
  rw [he,natDim_add]
  have hf (i) : PolyOn id (fun z ↦ f z i) := PolyOn.coord id (Sum.inr i : κ ⊕ ι)
  exact (affineDim_polynomial_image _ hf).trans (((decomposition T ht).upper hk).trans
    (add_le_add_right hb _))

theorem count (hp : ConstructibleSet P) (hv : ∀ x ∈ P, Valid H (R x))
    (h : Vary H P R) (hd : natDim (r+(b+k)) ≤ affineDim P)
    (hf : ∀ y ∈ P, ∀ C : Model H (R y), ∃ (i : κ → ℕ) (L : κ → Space H →ₗ[ℂ] ℂ)
      (U : Set (κ → ℂ)), affineDim U ≤ natDim b ∧
      (∀ x ∈ P, ∀ B : Model H (R x), ∀ u : Arrow B C,
        (fun j ↦ L j (u.g (B.val {i j}))) ∈ U) ∧
      ∀ a ∈ U, affineDim (fiber P R C i L a) ≤ natDim k) : ModalityAtLeast H r := by
  refine countRows hp hv h hd ?_
  intro y hy C
  obtain ⟨i,L,U,hU,hf',ht⟩ := hf y hy C
  exact ⟨_,projection _ (graph_def hp hv h C i L) U hU ht,fun x hx B u ↦
    ⟨_,hf' x hx B u,hx,B,u,fun _ ↦ rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
theorem fiber_le {C : Model H S} {i : κ → ℕ} {L : κ → Space H →ₗ[ℂ] ℂ}
    {a : κ → ℂ} (U : P → Set (ι → ℂ)) (hd : ∀ t, affineDim (U t) ≤ natDim k)
    (hf : ∀ s t : P, ∀ B : Model H (R s), ∀ D : Model H (R t), ∀ u : Arrow B C,
      ∀ v : Arrow D C, (∀ j, L j (u.g (B.val {i j})) = L j (v.g (D.val {i j}))) →
      s.val ∈ U t) : affineDim (fiber P R C i L a) ≤ natDim k := by
  rcases (fiber P R C i L a).eq_empty_or_nonempty with hh|⟨t,ht,D,v,hv⟩
  · rw [hh];simp
  refine (affineDim_mono ?_).trans (hd ⟨t,ht⟩)
  rintro s ⟨hs,B,u,hu⟩
  exact hf ⟨s,hs⟩ ⟨t,ht⟩ B D u v (fun j ↦ (hu j).trans (hv j).symm)

end

section
open Lex
variable {m : ℕ}

def Closed (A : Subst n) (m : ℕ) :=
  ∀ i, m ≤ i → ∀ j : Fin n, j.val < m → A i j = 0

def Fix (A : Subst n) (m : ℕ) := ∀ i < m, act A (axis i) = axis i

theorem whole (A : Mat n n) : Closed (sub A) n := by
  intro i hi j _
  exact dif_neg (not_lt.mpr hi)

theorem active {A : Subst n} (ha : Closed A m) {p : Point} (hp : Active m p) :
    Active m (act A p) := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_or_ge j.val m with h|h
  · rw [ha i hi j h,zero_mul]
  rw [hp _ h,mul_zero]

theorem restrict {A F : Mat n n} (hu : m ≤ n)
    (ha : Closed (sub A) m) (hf : Closed (sub F) m) (he : part hu A = part hu F)
    {p : Point} (hp : Active m p) : act (sub A) p = act (sub F) p := by
  funext i
  by_cases hi : i < m
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < m
    · rw [sub,sub,dif_pos (hi.trans_le hu),dif_pos (hi.trans_le hu)]
      exact congrArg (· * p j.val)
        (congrFun he (⟨i,hi⟩,⟨j.val,hj⟩))
    rw [hp _ (not_lt.mp hj),mul_zero,mul_zero]
  exact (active ha hp _ (not_lt.mp hi)).trans (active hf hp _ (not_lt.mp hi)).symm

variable {T D : System} {B : Model H T} {C : Model H S} {E : Model H D}

theorem agree (hu : m ≤ n) (hl : D 1 = plain (box n 1))
    {u : Arrow B C} {v : Arrow E C}
    {A F G J : Mat n n} (ha : u.Has (sub A)) (hf : v.Has (sub F))
    (hg : v.inv.Has (sub G)) (hj : (u.thenMap v.inv).Has (sub J))
    (ha' : Closed (sub A) m) (hf' : Closed (sub F) m) (hg' : Closed (sub G) m)
    (he : part hu A = part hu F) : Fix (sub J) m := by
  intro i hi
  have hp := axis_active (hi.trans_le hu)
  rw [Arrow.comp_act ha hg hj hl hp,restrict hu ha' hf' he (active hg' (axis_active hi))]
  exact Arrow.reverse_act hg (show v.inv.inv.Has (sub F) from hf) hl hp

end

open Lex
variable {m b : ℕ} [Fintype ι]

structure Family (H : HF) (P : Set (ι → ℂ)) (R : (ι → ℂ) → System) (n : ℕ) : Prop where
  locus : ConstructibleSet P
  valid : ∀ x ∈ P, Valid H (R x)
  poly : Vary H P R
  low : ∀ x : P, R x 1 = plain (box n 1)
  letters : ∀ x : P, ∀ B : Model H (R x), B.letters n

def Changes (H : HF) (P : Set (ι → ℂ)) (R : (ι → ℂ) → System)
    (p : P → P → Subst n → Prop) : Prop :=
  ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t),
    ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → p s t (sub A)

omit [Fintype ι] in
theorem read_key {C : Model H S} (hl : S 1 = plain (box n 1)) (hu : m ≤ n) :
    ∃ L : Fin m × Fin m → Space H →ₗ[ℂ] ℂ, ∀ {T : System} {B : Model H T} {u : Arrow B C}
      {A : Mat n n}, u.Has (sub A) → (fun j ↦ L j (u.g (B.val {j.1.val}))) = part hu A := by
  choose L hL hw using fun i : Fin m ↦ point_read hl (axis_active (i.isLt.trans_le hu)) C
  refine ⟨fun p ↦ L p.2,?_⟩
  intro T B u A hA
  funext j
  rw [action hA (hL j.2) (hw _) j.1.val,← show (j.2.castLE hu).val = j.2.val from rfl,
    act_axis,sub,dif_pos (j.1.isLt.trans_le hu)]
  rfl

theorem tangent (f : Family H P R n) (hu : m ≤ n) (hd : natDim (r+(b+k)) ≤ affineDim P)
    (hc : Changes H P R (fun _ _ A ↦ Closed (n := n) A m))
    (hg : ∀ y : P, ∃ U : Set (Mat m m), affineDim U ≤ natDim b ∧
      ∀ s : P, ∀ B : Model H (R s), ∀ C : Model H (R y),
        ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → part hu A ∈ U)
    (U : P → Set (ι → ℂ)) (hdim : ∀ t, affineDim (U t) ≤ natDim k)
    (hi : Changes H P R (fun s t A ↦ Fix (n := n) A m → s.val ∈ U t)) :
    ModalityAtLeast H r := by
  refine count (κ := Fin m × Fin m) f.locus f.valid f.poly hd ?_
  intro y hy C
  let z : P := ⟨y,hy⟩
  obtain ⟨L,hL⟩ := read_key (C := C) (f.low z) hu
  obtain ⟨V,hV,hv⟩ := hg z
  refine ⟨fun j ↦ j.1.val,L,V,hV,?_,?_⟩
  · intro x hx B u
    obtain ⟨A,hA⟩ := u.matrix (f.letters ⟨x,hx⟩ B) (f.letters z C)
    rw [hL hA]
    exact hv ⟨x,hx⟩ B C u A hA
  intro a _
  refine fiber_le U hdim ?_
  intro s t B D u v he
  obtain ⟨A,hA⟩ := u.matrix (f.letters s B) (f.letters z C)
  obtain ⟨F,hF⟩ := v.matrix (f.letters t D) (f.letters z C)
  obtain ⟨G,hG⟩ := v.inv.matrix (f.letters z C) (f.letters t D)
  obtain ⟨J,hJ⟩ := (u.thenMap v.inv).matrix (f.letters s B) (f.letters t D)
  refine hi s t B D (u.thenMap v.inv) J hJ (agree hu (f.low t) hA hF hG hJ
    (hc s z B C u _ hA) (hc t z D C v _ hF) (hc z t C D v.inv _ hG) ?_)
  rw [← hL hA,← hL hF]
  exact funext he
end HilbertModality.Rows.Motion
