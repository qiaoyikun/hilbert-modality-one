import HilbertModality.JetDegree
import HilbertModality.MixedRows

noncomputable section
namespace HilbertModality.Rows.Jets
open TopLayer Lex
variable {H : HF} {R S : System} {B : Model H R} {C : Model H S}
variable {r s l k i d : ℕ} {u : Arrow B C}

def rest (B : Model H R) (d : ℕ) : Submodule ℂ (Space H) :=
  Submodule.span ℂ (B.val '' {w : W | 2 ≤ w.card ∧ (yd w = 0 → d ≤ w.card)})

theorem start {v} (hv : v ∈ powerFromOne B.law 1) : v ∈ rest B 2 := by
  rw [B.powers,words] at hv
  refine Submodule.span_mono (Set.image_mono ?_) hv
  exact fun _ h ↦ ⟨h,fun _ ↦ h⟩

theorem split {v} (hv : v ∈ rest B d) :
    ∃ c : ℂ, v - c • B.val (xy d 0) ∈ rest B (d+1) := by
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [add_smul,add_sub_add_comm];exact Submodule.add_mem _ ha hb⟩
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨c*a,by rw [mul_smul,← smul_sub];exact Submodule.smul_mem _ _ ha⟩
  | mem x hx =>
    obtain ⟨w,⟨hh,he⟩,rfl⟩ := hx
    by_cases ht : yd w = 0 ∧ w.card = d
    · have he' : w = xy d 0 := (only_x ht.1).trans (by rw [ht.2])
      exact ⟨1,by rw [he',one_smul,sub_self];exact Submodule.zero_mem _⟩
    refine ⟨0,?_⟩
    rw [zero_smul,sub_zero]
    exact Submodule.subset_span ⟨w,⟨hh,by omega⟩,rfl⟩

theorem improve {v} (P : v ∈ rest B 2)
    (h : ∀ j, 2 ≤ j → j < d → ∀ c : ℂ,
      v - c • B.val (xy j 0) ∈ rest B (j+1) → c = 0) : v ∈ rest B d := by
  induction d with
  | zero =>
    refine Submodule.span_mono (Set.image_mono ?_) P
    exact fun _ hh ↦ ⟨hh.1,fun _ ↦ Nat.zero_le _⟩
  | succ j ih =>
    by_cases hj : 2 ≤ j
    · obtain ⟨c,hc⟩ := split (ih fun k h1 h2 ↦ h k h1 (by omega))
      simpa [h j hj (by omega) c hc] using hc
    refine Submodule.span_mono (Set.image_mono ?_) P
    exact fun _ hh ↦ ⟨hh.1,fun _ ↦ le_trans (by omega : j+1 ≤ 2) hh.1⟩

theorem toHigh (B : Model H R) (hr : 0 < r) (hs : r ≤ s) (hd : s < r*d) :
    rest B d ≤ high B r s 1 (s+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,⟨hl,hh⟩,rfl⟩
  apply mem B (by omega) (by omega)
  have := deg w
  unfold wt
  by_cases hy : yd w = 0
  · specialize hh hy
    exact le_trans hd (le_add_right (Nat.mul_le_mul_left r (by omega : d ≤ xd w)))
  by_cases hx : xd w = 0
  · have hw := Nat.mul_le_mul_left s (by omega : 2 ≤ yd w)
    omega
  have hm := Nat.mul_pos hr (by omega : 0 < xd w)
  have hm' := Nat.mul_le_mul_left s (by omega : 1 ≤ yd w)
  omega

variable {α β γ : ℂ}

structure Tangent (u : Arrow B C) (α β : ℂ) : Prop where
  fst : α ≠ 0
  snd : β ≠ 0
  left : ∃ γ : ℂ, u.g (B.val (xy 1 0)) -
    (α • C.val (xy 1 0) + γ • C.val (xy 0 1)) ∈ powerFromOne C.law 1
  right : u.g (B.val (xy 0 1)) - β • C.val (xy 0 1) ∈ rest C 2

theorem tangent (u : Arrow B C) (hr : Valid H R) (hB : B.letters 2) (hC : C.letters 2)
    (hf : R 1 = plain (box 2 1)) (hf' : S 1 = plain (box 2 1))
    (hz : ∀ f ∈ R 3, f (xy 0 3) = 0) (hx : delta (xy 3 0) ∈ reads S) :
    ∃ α β, Tangent u α β := by
  obtain ⟨T,hT⟩ := u.matrix hB hC
  let A := sub T
  have hu : u.Has A := hT
  have ha := axis_active (by decide : 0 < 2)
  have he : A 1 0 = 0 := by
    have hp : point (axis 0) 3 ∈ reads S := by
      rw [point_axis];simpa [xy,pure] using hx
    have hh := Arrow.eqn hu hr (by decide : 0 < 3) hp (by simp : (xy 0 3).card = 3) hz
    have hw : act A (axis 0) 1 = 0 := by simpa [xy,ev] using hh
    exact (act_axis A 0 1).symm.trans hw
  have h0 : A 0 0 ≠ 0 := by
    intro h
    apply Arrow.act_ne hu hB hC hf' ha (axis_ne _)
    funext j
    change act A (axis 0) j = 0
    by_cases hj : 2 ≤ j
    · exact Arrow.active hu hB hf' ha _ hj
    rw [show act A (axis 0) j = A j 0 from act_axis A 0 j]
    interval_cases j <;> assumption
  have h1 : A 1 1 ≠ 0 := by
    obtain ⟨j,hj⟩ := hu.row hf (by decide : 1 < 2)
    fin_cases j
    · exact (hj he).elim
    exact hj
  refine ⟨A 0 0,A 1 1,h0,h1,⟨A 0 1,?_⟩,start ?_⟩
  · simpa [Model.lin,Fin.sum_univ_two,x_word,y_word] using hu 0
  simpa [Model.lin,Fin.sum_univ_two,he,y_word] using hu 1

theorem Tend (B : Model H R) (hs : r ≤ s) :
    high B r r l k ≤ high B r s l k := by
  apply Submodule.span_mono
  apply Set.image_mono
  rintro w ⟨hp,hl,hk⟩
  exact ⟨hp,hl,hk.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)⟩

def error (u : Arrow B C) (β : ℂ) := u.g (B.val (xy 0 1)) - β • C.val (xy 0 1)

theorem lead_x (h : Tangent u α β) (hr : 0 < r) (hs : r < s) :
    Lead C r s (1+0) r (u.g (B.val (xy 1 0))) (α • C.val (xy 1 0)) := by
  refine ⟨Submodule.smul_mem _ _ (mem _ (by simp) (by simp) (by simp)),?_⟩
  obtain ⟨c,hc⟩ := h.left
  have h1 := Tend C hs.le (toHigh C hr le_rfl (by omega : r < r*2) (start hc))
  have h2 : c • C.val (xy 0 1) ∈ high C r s 1 (r+1) :=
    Submodule.smul_mem _ _ (mem _ (by simp) (by simp) (by simpa using hs))
  rw [← sub_sub] at h1
  simpa using Submodule.add_mem _ h1 h2

theorem lead_y (hh : error u β ∈ rest C d) (hr : 0 < r) (hs : r ≤ s) (hd : s < r*d) :
    Lead C r s (0+1) s (u.g (B.val (xy 0 1))) (β • C.val (xy 0 1)) :=
  ⟨Submodule.smul_mem _ _ (mem _ (by simp) (by simp) (by simp)),toHigh C hr hs hd hh⟩

theorem atOrder (hs : 2 ≤ s)
    (hh : error u β - γ • C.val (xy s 0) ∈ rest C (s+1)) :
    Lead C 1 s (0+1) s (u.g (B.val (xy 0 1)))
      (β • C.val (xy 0 1) + γ • C.val (xy s 0)) := by
  refine ⟨Submodule.add_mem _ ?_ ?_,?_⟩
  · exact Submodule.smul_mem _ _ (mem _ (by simp) (by simp) (by simp))
  · exact Submodule.smul_mem _ _ (mem _ (by simp;omega) (by simp;omega) (by simp))
  rw [← sub_sub]
  exact toHigh C (by decide) (by omega) (by omega : s < 1*(s+1)) hh

theorem lead_power (h : Tangent u α β) (hr : 0 < r) (hs : r < s) (hi : 0 < i) :
    Lead C r s (i+0) (r*i) (u.g (B.val (xy i 0))) (α^i • C.val (xy i 0)) := by
  induction i,hi using Nat.le_induction with
  | base => simpa using lead_x h hr hs
  | succ i hi ih =>
    have hh := ih.product (lead_x h hr hs) (by omega) (by decide)
    rw [map_smul C.law,LinearMap.smul_apply,map_smul,smul_smul,xy_mul _ hi (by decide),
      ← pow_succ,← Nat.mul_succ] at hh
    exact hh
end HilbertModality.Rows.Jets
