import HilbertModality.ForkFamily

/-! The leading quadratic relations force a monomial tangent matrix. -/
noncomputable section
namespace HilbertModality.Rows.Fork
open Module Fibers TopLayer Lex
variable {H : HF} {n : ℕ} {i j : ℕ} {x y : Index → ℂ} {A : Mat 4 4}
variable {B : Model H (sys H x)} {C : Model H (sys H y)} {u : Arrow B C}
variable (h : Shape H) (hu : u.Has (sub A))

include h hu

theorem square (l : Fin 4) (hl : l.val < 2) :
    ∃ k : Fin 2, ∀ j : Fin 4, A (j,l) ≠ 0 → j.val = k.val := by
  obtain ⟨k,c,_,hc⟩ := (fan h).mark (edit y) (edit x) rfl hu hl
    (axis_active l.isLt)
  refine ⟨k,fun j hj ↦ ?_⟩
  have he := congrFun hc j.val
  rw [act_axis,sub,dif_pos j.isLt,Pi.smul_apply,axis] at he
  split at he
  · omega
  simp [hj] at he

theorem mixed {i j : Fin 4} (hi : 2 ≤ i.val) (hj : j.val < 2 ∨ j = i) :
    A (i,2) * A (j,3) + A (i,3) * A (j,2) = 0 := by
  have hx : i.val ::ₘ {j.val} ∉ slots := by
    simp only [slots,Finset.mem_insert,Finset.mem_singleton,Stem.two_eq]
    rcases hj with hj|rfl <;> omega
  have he := Arrow.constraint hu ((fan h).valid (edit x)) ((fan h).valid (edit y))
    (by decide : 0 < 2) (by simp) (slot_out hx)
    (show delta (2 ::ₘ {3}) ∈ sys H y 2 from delta_mem (s := slots) (by decide))
  change pull (sub A) (i.val ::ₘ {j.val}) (delta ((2 : Fin 4).val ::ₘ {(3 : Fin 4).val})) = 0 at he
  simp only [pull_pair _ _ _ (by decide : (2 : Fin 4) ≠ 3),sub,
    dif_pos i.isLt,dif_pos j.isLt] at he
  exact he

theorem other {i l : Fin 4} (hi : 2 ≤ i.val) (hl : 2 ≤ l.val) (hv : A (i,l) ≠ 0)
    (m : Fin 4) (hm : 2 ≤ m.val) (hd : m ≠ l) (j : Fin 4) (hj : A (j,m) ≠ 0) :
    2 ≤ j.val ∧ j ≠ i := by
  by_contra! hz
  have hh := mixed h hu hi (j := i) (.inr rfl)
  have he := mixed h hu hi (j := j) (by exact or_iff_not_imp_left.mpr (fun hn ↦ hz (by omega)))
  rw [mul_comm (A (i,3)),← two_mul] at hh
  have h0 := mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  have h2 : l = 2 ∧ m = 3 ∨ l = 3 ∧ m = 2 := by
    simp only [Fin.ext_iff] at *
    change l.val = 2 ∧ m.val = 3 ∨ l.val = 3 ∧ m.val = 2
    omega
  rcases h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [h0.resolve_left hv,hv,hj] at he
  simp [h0.resolve_right hv,hv,hj] at he

theorem high (m : Fin 4) (hm : 2 ≤ m.val) :
    ∃ i : Fin 4, 2 ≤ i.val ∧ A (i,m) ≠ 0 := by
  by_cases hx : ∃ i : Fin 4, 2 ≤ i.val ∧ A (i,m) ≠ 0
  · exact hx
  push_neg at hx
  obtain ⟨l,hl⟩ := hu.row (by rfl) (by decide : 2 < 4)
  have hv : A (2,l) ≠ 0 := hl
  have hh : 2 ≤ l.val := by
    by_contra! hz
    obtain ⟨k,hk⟩ := square h hu l hz
    have : 2 = k.val := hk 2 hv
    omega
  obtain ⟨j,hj⟩ := Arrow.hit hu (by rfl) ((fan h).letters (edit x) rfl B)
    ((fan h).letters (edit y) rfl C) m
  rw [sub,dif_pos j.isLt] at hj
  have hj' := other h hu (i := 2) (by decide) hh hv m hm
    (by intro he;subst m;exact hv (hx _ (by decide))) j hj
  exact ⟨j,hj'.1,hj⟩

theorem sparse : Sparse 4 A := by
  intro i j l _ hi hj
  by_cases hl : l.val < 2
  · obtain ⟨k,hk⟩ := square h hu l hl
    exact Fin.ext ((hk i hi).trans (hk j hj).symm)
  obtain ⟨m,hm,hd⟩ : ∃ m : Fin 4, 2 ≤ m.val ∧ l ≠ m := by
    by_cases hh : l = 2
    · exact ⟨3,by decide,by rw [hh];decide⟩
    exact ⟨2,by decide,hh⟩
  obtain ⟨k,hk,hv⟩ := high h hu m hm
  have hi' := other h hu hk hm hv l (by omega) hd i hi
  have hj' := other h hu hk hm hv l (by omega) hd j hj
  omega

omit hu in
theorem lower : ModalityAtLeast H 2 :=
  Motion.sparse (family h) (by decide)
    (by rw [Extra.univ_dim,natDim_le_natDim];decide) (fun _ _ _ _ _ _ ha ↦ sparse h ha) (rigid h)
end HilbertModality.Rows.Fork
