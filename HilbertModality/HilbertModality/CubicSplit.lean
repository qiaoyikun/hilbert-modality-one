import HilbertModality.CubicLift
import HilbertModality.Stretched

import Mathlib.Data.Matrix.Mul
noncomputable section
namespace HilbertModality.CubicForm
open Module
variable {n w d : ℕ}

section
abbrev Split (n w d : ℕ) := Vec d ≃ₗ[ℂ] Vec n × Vec w × ℂ
variable (E : Split n w d)

def left : Vec n →ₗ[ℂ] Vec d :=
  E.symm.toLinearMap.comp (LinearMap.inl ℂ _ _)
def high : (Vec w × ℂ) →ₗ[ℂ] Vec d :=
  E.symm.toLinearMap.comp (LinearMap.inr ℂ _ _)
def mid : Vec w →ₗ[ℂ] Vec d := (high E).comp (LinearMap.inl ℂ _ _)
def top : Vec d := E.symm (0,0,1)

@[simp] theorem left_apply (u) : E (left E u) = (u,0,0) := E.apply_symm_apply _
@[simp] theorem high_apply (v) : E (high E v) = (0,v) := E.apply_symm_apply _
@[simp] theorem mid_apply (u) : E (mid E u) = (0,u,0) := E.apply_symm_apply _
@[simp] theorem top_apply : E (top E) = (0,0,1) := E.apply_symm_apply _

variable (F : Lift n w) (c : Form n)

def law : Law d := LinearMap.mk₂ ℂ
  (fun x y ↦ mid E (Quad.pairing (F.ext c) (E x).1 (E y).1) +
    (F.pr (E x).2.1 ⬝ᵥ (E y).1 + F.pr (E y).2.1 ⬝ᵥ (E x).1) • top E)
  (by intros;simp [add_dotProduct,dotProduct_add,add_smul];abel)
  (by intros;simp [smul_dotProduct,dotProduct_smul,smul_add,smul_smul,mul_add])
  (by intros;simp [add_dotProduct,dotProduct_add,add_smul];abel)
  (by intros;simp [smul_dotProduct,dotProduct_smul,smul_add,smul_smul,mul_add])

theorem mul (x y) : law E F c x y = mid E (Quad.pairing (F.ext c) (E x).1 (E y).1) +
    (F.pr (E x).2.1 ⬝ᵥ (E y).1 + F.pr (E y).2.1 ⬝ᵥ (E x).1) • top E := rfl

theorem comm (x y) : law E F c x y = law E F c y x := by
  rw [mul,mul,Quad.pairing_comm,add_comm (F.pr (E x).2.1 ⬝ᵥ (E y).1)]

def tri (x y z : Vec n) := Quad.pairing (flat c) x y ⬝ᵥ z
theorem triple (x y z) :
    law E F c (law E F c x y) z = tri c (E x).1 (E y).1 (E z).1 • top E := by
  simp [mul,tri,projected]

theorem tri_basis (i j k : Fin n) :
    tri c (basisVector i) (basisVector j) (basisVector k) = c (idx i j k) := by
  rw [tri,Quad.pairing_basis]
  simp only [basisVector,dotProduct_single,mul_one]
  rfl

theorem cycle (x y z : Vec n) : tri c x y z = tri c y z x := by
  rw [show tri c x y z = tri c y x z by unfold tri;rw [Quad.pairing_comm]]
  simp only [tri,dotProduct,Quad.pairing_expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  change x i * (y j * c (idx j i k)) * z k = z k * (y j * c (idx j k i)) * x i
  rw [show idx j i k = idx j k i from congrArg (Sym.cons j) (Sym.cons_swap i k _)]
  ring

theorem assoc (x y z) : law E F c (law E F c x y) z = law E F c x (law E F c y z) := by
  rw [comm E F c x (law E F c y z),triple,triple,cycle]

theorem poly (i : LawIndex d) : PolyOn id (fun c ↦ lawCoordinates (law E F c) i) := by
  let x := (E (basisVector i.1)).1
  let y := (E (basisVector i.2.1)).1
  have hp (a : Fin w) : PolyOn id (fun c ↦ Quad.pairing (F.ext c) x y a) := by
    obtain ⟨p,he⟩ := Quad.pairing_poly (q := w) x y a
    exact (PolyOn.eval (y := F.ext) F.poly p).congr (fun c ↦ (he _).symm)
  exact (PolyOn.linear_apply (u := fun c ↦ Quad.pairing (F.ext c) x y)
    hp (mid E) i.2.2).add (PolyOn.const id _)

end

variable (E : Split n w d) (F : Lift n w) {c : Form n}

theorem mid_le (hc : c ∈ good F) : LinearMap.range (mid E) ≤ powerFromOne (law E F c) 1 := by
  rw [← Submodule.map_top, ← (show Submodule.span ℂ (Set.range (Quad.dir (F.ext c))) = ⊤ from hc),
      Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  refine Sym2.inductionOn w ?_
  intro i j
  rw [powerFromOne]
  refine Submodule.subset_span
    ⟨left E (basisVector i),left E (basisVector j),Submodule.mem_top,?_⟩
  simp [mul,Quad.pairing_basis]

theorem zmem (hn : 0 < n) (hc : c ∈ good F) : top E ∈ powerFromOne (law E F c) 2 := by
  let a : Fin n := ⟨0,hn⟩
  obtain ⟨b,hb⟩ := F.onto (basisVector a)
  rw [powerFromOne]
  refine Submodule.subset_span ⟨left E (basisVector a),mid E b,
    mid_le E F hc ⟨_,rfl⟩,?_⟩
  simp [mul,hb,basisVector,single_dotProduct]

theorem square (hn : 0 < n) (hc : c ∈ good F) :
    powerFromOne (law E F c) 1 = LinearMap.range (high E) := by
  apply le_antisymm
  · rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,_,rfl⟩
    rw [mul]
    apply Submodule.add_mem
    · exact ⟨(_,0),rfl⟩
    · exact Submodule.smul_mem _ _ ⟨(0,1),rfl⟩
  · rintro _ ⟨⟨v,t⟩,rfl⟩
    have he : high E (v,t) = mid E v + t • top E := by apply E.injective;simp
    rw [he]
    exact Submodule.add_mem _ (mid_le E F hc ⟨_,rfl⟩)
      (Submodule.smul_mem _ t (powerFromOne_succ_le (law E F c) 1 (zmem E F hn hc)))

theorem cube (hn : 0 < n) (hc : c ∈ good F) :
    powerFromOne (law E F c) 2 = Submodule.span ℂ {top E} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (zmem E F hn hc))
  rw [powerFromOne,square E F hn hc]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,⟨v,rfl⟩,rfl⟩
  rw [mul,high_apply]
  simp only [map_zero,zero_add]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem top_ne : top E ≠ 0 := by
  intro h
  have hu := top_apply E
  rw [h,map_zero] at hu
  simpa using congrArg (fun x : Vec n × Vec w × ℂ ↦ x.2.2) hu

theorem mem_X (hwpos : 0 < w) (D : Split n w (radicalDim [1,n,w,1]))
    (hn : 0 < n) (hc : c ∈ good F) :
    law D F c ∈ X [1,n,w,1] := by
  have hi : Function.Injective (high D) := fun x y h ↦ by
    have := congrArg D h
    simpa using this
  have hz : powerFromOne (law D F c) 3 = ⊥ := by
    rw [powerFromOne,cube D F hn hc,eq_bot_iff]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,v,hv,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change law D F c x _ = 0
    simp [mul]
  refine ⟨by simp [wellFormed,hn,hwpos],comm D F c,assoc D F c,hz,?_⟩
  · intro t ht
    change t ≤ 3 at ht
    rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega with rfl|rfl|rfl|rfl
    · simp [powerFromOne,Vec,radicalDim]
    · rw [square D F hn hc,LinearMap.finrank_range_of_inj hi]
      simp [finrank_prod,Vec]
    · rw [cube D F hn hc,finrank_span_singleton (top_ne D)]
      rfl
    · rw [hz,finrank_bot]
      rfl
end HilbertModality.CubicForm
