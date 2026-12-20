import HilbertModality.AdjacentChanges
import HilbertModality.LineFlagCounting

/-! Testing quartic corrections by binary evaluations and mixed monomials. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {k n : ℕ}

section
open Lex Motion

namespace Bend
variable [Fintype ι] [Fintype κ] {w : ι → W} {c : ι → Row} {v : κ → W} {b : κ → Row}
variable {R S : System} {m i j : ℕ} {A : Subst n}
variable {B : Model H (changed R w c)} {C : Model H (changed S v b)} {u : Arrow B C}
variable {p : Row} {D : ℕ → Quadratic m}

theorem triple_span (h : Bend H R 3 4 w c) (g : Bend H S 3 4 v b)
    (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hp : p ∈ hull S 4) (hb : ∀ f ∈ S 4, Bounded m f)
    (hw : ∀ i, fits m (w i)) (hc : ∀ i, Bounded m (b i))
    (hi : i < m) (hj : j < m) (hk : k < m) (hx : ∀ f ∈ R 3, f (i ::ₘ j ::ₘ {k}) = 0) :
    ∑ l, c l (i ::ₘ j ::ₘ {k}) * p (w l) =
      (∑ l, b l (i ::ₘ j ::ₘ {k}) * p (v l)) +
      (∑ z : Box m 2, D k z * p (i ::ₘ j ::ₘ z.val)) +
      (∑ z : Box m 2, D j z * p (i ::ₘ k ::ₘ z.val)) +
      (∑ z : Box m 2, D i z * p (j ::ₘ k ::ₘ z.val)) := by
  induction hp using Submodule.span_induction with
  | mem x hx' => exact h.triple_change g hu hf hm hD hx' (hb x hx') hw hc hi hj hk hx
  | zero => simp
  | add _ _ _ _ ha ha' =>
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,ha,ha']
    abel
  | smul c x _ ha =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,ha,mul_add]

end Bend

end

section
open Lex LineFlag

namespace QuarticTail
variable {b t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

abbrev Bin := Box 2 4
abbrev BinRow (i : ℕ) := point (p i) 4

theorem interpolate (i : Fin 5) :
    ∃ z : Bin → ℂ, ∀ j : Fin 5, ∑ w, z w * BinRow j w.val = if j = i then 1 else 0 := by
  let v : Bin → Vec 5 := fun w j ↦ BinRow j w.val
  have hv : Submodule.span ℂ (Set.range v) = ⊤ := by
    have hh := (Line.distinct 0 5).full (k := 4) (by decide)
    apply top_unique
    rw [← hh]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a.card = 4 at ha
    by_cases hb : fits 2 a
    · exact Submodule.subset_span ⟨⟨a,mem_box.mpr ⟨ha,hb⟩⟩,rfl⟩
    have hz : (fun j : Fin 5 ↦ point (p j) 4 a) = 0 :=
      funext fun j ↦ (Line.active 0 _).bound 4 _ hb
    change (fun j : Fin 5 ↦ point (p j) 4 a) ∈ _
    rw [hz]
    exact Submodule.zero_mem _
  let e : Vec 5 := fun j ↦ if j = i then 1 else 0
  have he : e ∈ Submodule.span ℂ (Set.range v) := hv.symm ▸ Submodule.mem_top
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp he
  exact ⟨z,fun j ↦ by simpa [e,v,Finset.sum_apply] using congrFun hz j⟩

def dual (i : Fin 5) : Bin → ℂ := (interpolate i).choose

theorem dual_test (i j : Fin 5) :
    ∑ w, dual i w * BinRow j w.val = if j = i then 1 else 0 :=
  (interpolate i).choose_spec j

end QuarticTail

end

open Lex LineFlag

namespace QuarticTail
variable {b t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

abbrev Out (t : ℕ) := Bin ⊕ Fin t

def word (w : Fin t → W) : Out t → W := Sum.elim Subtype.val w

def edit (f : Fin 5 → Row) (g : Fin t → Row) : Out t → Row :=
  Sum.elim (fun a ↦ ∑ i, dual i a • f i) g

theorem read_binary {w : Fin t → W} (hw : ∀ i, ¬fits 2 (w i))
    (f : Fin 5 → Row) (g : Fin t → Row) (a : W) (j : Fin 5) :
    ∑ l, edit f g l a * BinRow j (word w l) = f j a := by
  have hz (i : Fin t) : BinRow j (w i) = 0 := (Line.active 0 j).bound 4 _ (hw i)
  rw [Fintype.sum_sum_type]
  simp only [edit,word,Sum.elim_inl,Sum.elim_inr,hz,mul_zero,Finset.sum_const_zero,add_zero,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (i : Fin 5) : (∑ x, dual i x * f i a * BinRow j x.val) =
      (if j = i then 1 else 0) * f i a := by
    rw [← dual_test,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
  simp only [he]
  simp

theorem read_mixed {w : Fin t → W} (hw : ∀ i, ¬fits 2 (w i)) (hi : Function.Injective w)
    (f : Fin 5 → Row) (g : Fin t → Row) (a : W) (j : Fin t) :
    ∑ l, edit f g l a * delta (w j) (word w l) = g j a := by
  have hz (i : Bin) : i.val ≠ w j := fun he ↦ hw j (he ▸ (mem_box.mp i.property).2)
  rw [Fintype.sum_sum_type]
  simp [edit,word,delta,hz,hi.eq_iff]

theorem in_cell (hf : ∀ i, InBox 3 3 (f i)) (hg : ∀ i, InBox 3 3 (g i))
    (l : Out t) : InBox 3 3 (edit f g l) := by
  cases l with
  | inr i => exact hg i
  | inl a =>
    constructor
    · intro v hv
      simp [edit,Finset.sum_apply,fun i ↦ (hf i).supp v hv]
    intro v hv
    simp [edit,Finset.sum_apply,fun i ↦ (hf i).bound v hv]

end QuarticTail
end HilbertModality.Rows
