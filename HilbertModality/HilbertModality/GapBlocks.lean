import HilbertModality.RowMissing

/-! The missing pure powers give an invariant subspace in the tangent space. -/
noncomputable section
namespace HilbertModality.Rows.Gap
open TopLayer Lex
variable {H : HF} {R : System} {d r m z n i : ℕ}

def Lost (R : System) (d i : ℕ) := ∀ p ∈ R d, p (pure i d) = 0

structure Shape (H : HF) (R : System) (d r m z : ℕ) : Prop where
  valid : Valid H R
  hom : ∀ k, 0 < k → ∀ f ∈ R k, Supported k f
  low : R 1 = plain (box (embDim H) 1)
  depth : 2 ≤ d
  jump : d < r
  upper : m ≤ embDim H
  index : z < embDim H
  absent : Lost R d z
  split : ∀ i, Lost R d i ∨ point (axis i) d ∈ R d
  range : ∀ i < m, point (axis i) d ∈ R d
  room : plain (box m r) ⊆ R r
  step : ∀ i, shift i (point (axis z) d) ∈ hull R (d-1)

theorem block {S T : System} {B : Model H S} {C : Model H T} {u : Arrow B C} {A : Subst n}
    (hu : u.Has A) (hs : Valid H S) (hd : 0 < d) (hi : Lost S d i)
    {j : Fin n} (hj : point (axis j.val) d ∈ T d) : A i j = 0 := by
  obtain ⟨p,hp,he⟩ := u.transport hu hs hd (read hd hj)
    (fun b hb ↦ point_support _ _ _ hb.ne')
  have hz : p (pure i d) = 0 := by
    clear he
    induction hp using Submodule.span_induction with
    | mem x hx => exact hi x hx
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx,hy]
    | smul _ _ _ hx => simp [hx]
  rw [← he _ (pure_card _ _),pull_point _ _ (pure_card _ _),ev_pure,act_axis] at hz
  exact not_ne_iff.mp fun hn ↦ pow_ne_zero _ hn hz

section
variable (h : Shape H R d r m z)
include h
theorem lift_index {S T : System} {B : Model H S} {C : Model H T} {u : Arrow B C}
    {A : Subst (embDim H)} (hu : u.Has A) (_hs : Valid H S) (ht : Valid H T)
    (hb : B.letters (embDim H)) (hc : C.letters (embDim H))
    (hl : T 1 = plain (box (embDim H) 1)) (hr : S d = R d) (hr' : T d = R d) :
    ∃ i, Lost R d i ∧ A i ⟨z,h.index⟩ ≠ 0 := by
  obtain ⟨F,hF⟩ := u.inv.matrix hc hb
  have he := congrFun (Arrow.reverse_act hu hF hl (axis_active h.index)) z
  have hv : act A (axis z) = fun i ↦ A i ⟨z,h.index⟩ := funext fun i ↦ act_axis A ⟨z,h.index⟩ i
  rw [hv,act,axis,if_pos rfl] at he
  by_contra! hh
  have hz : (∑ j, sub F z j * A j.val ⟨z,h.index⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases h.split j.val with hj|hj
    · rw [hh _ hj,mul_zero]
    have h' : Lost T d z := by rw [Lost,hr'];exact h.absent
    rw [block hF ht (by have := h.depth;omega) h' (j := j) (hr.symm ▸ hj),zero_mul]
  exact zero_ne_one (hz.symm.trans he)

end

variable {t : ℕ} {w : Fin t → W} {x y : Vec t}

def factors (d z : ℕ) (x : Vec t) := fun j ↦ x j • point (axis z) d
def data (R : System) (d z : ℕ) (w : Fin t → W) (x : Vec t) :=
  changed R w (factors d z x)

structure Family (H : HF) (R : System) (d r m z : ℕ) (w : Fin t → W) : Prop extends
    Shape H R d r m z where
  inside : ∀ j, w j ∈ box m r
  bend : ∀ x : Vec t, Bend H R d r w (factors d z x)

variable {B : Model H (data R d z w x)} {C : Model H (data R d z w y)}
variable {u : Arrow B C} {A : Subst (embDim H)} (h : Family H R d r m z w)
include h

theorem first (x : Vec t) : data R d z w x 1 = plain (box (embDim H) 1) := by
  have := h.depth
  have := h.jump
  exact ((h.bend x).same (by decide) (by omega)).trans h.low

theorem middle (x : Vec t) : data R d z w x d = R d :=
  (h.bend x).same (by have := h.depth;omega) h.jump.ne

theorem letters (B : Model H (data R d z w x)) : B.letters (embDim H) :=
  (h.bend x).letters h.low B

omit h in
theorem project_pair (s : Shape H R d r m z)
    (hx : Bend H R d r w (factors d z x)) (hy : Bend H R d r w (factors d z y))
    (hu : u.Has A) : ∃ c : ℂ, ∀ p ∈ R r, Bounded m p →
    ∑ j, y j * p (w j) = c * ∑ j, x j * pull A (w j) p := by
  have hd := s.depth
  obtain ⟨i,hi,hn⟩ := lift_index s hu hx.valid hy.valid (hx.letters s.low B)
    (hy.letters s.low C) ((hy.same (by decide) (by have := s.jump;omega)).trans s.low)
    (hx.same (by omega) s.jump.ne) (hy.same (by omega) s.jump.ne)
  have hz (j : Fin (embDim H)) (hj : j.val < m) : A i j = 0 := by
    apply block hu hx.valid (show 0 < d by omega)
    · change Lost (data R d z w x) d i
      rw [Lost,data,hx.same (by omega) s.jump.ne];exact hi
    rw [data,hy.same (by omega) s.jump.ne];exact s.range _ hj
  let a := A i ⟨z,s.index⟩ ^ d
  have ha : a ≠ 0 := pow_ne_zero _ hn
  let b := point (axis z) d (pure i d)
  refine ⟨b/a,?_⟩
  intro p hp hb
  have he : i ::ₘ pure i (d-1) = pure i d := by
    rw [pure,← Multiset.replicate_succ,Nat.sub_add_cancel (by omega)]
  have hh := hx.compare_box hy hu hp hb (i := i) (a := pure i (d-1))
    (by rw [he,pure_card]) (by rw [he];exact hi) hz
    ⟨i,Multiset.mem_replicate.mpr ⟨by omega,rfl⟩,hz⟩
  have hv : pull A (pure i d) (point (axis z) d) = a := by
    rw [pull_point _ _ (pure_card _ _),ev_pure,act_axis A ⟨z,s.index⟩]
  rw [he] at hh
  simp only [factors,pull_coeff,hv,Pi.smul_apply,smul_eq_mul] at hh
  rw [div_mul_eq_mul_div,eq_div_iff ha,Finset.sum_mul,Finset.mul_sum]
  refine Eq.trans ?_ (hh.trans ?_)
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold b;ring

theorem project (hu : u.Has A) : ∃ c : ℂ, ∀ p ∈ R r, Bounded m p →
    ∑ j, y j * p (w j) = c * ∑ j, x j * pull A (w j) p :=
  project_pair h.toShape (h.bend x) (h.bend y) hu
end HilbertModality.Rows.Gap
