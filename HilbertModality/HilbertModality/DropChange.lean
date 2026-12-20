import HilbertModality.DropGrid
import HilbertModality.LayerSpace

noncomputable section
namespace HilbertModality.Drop
open Module
variable {e k d i j r s : ℕ} (B : Frame e k d) (c : ℂ) (h : Fits e k)

theorem peel {i j r s : ℕ} {v u : Vec d} (hv : v ∈ grid B i j)
    (hp : ∀ a, allowed i j a → ¬allowed r s a → B a = u) :
    ∃ b : ℂ, ∃ w ∈ grid B r s, v = b • u + w := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    by_cases ht : allowed r s a
    · exact ⟨0,B a,Submodule.subset_span ⟨a,ht,rfl⟩,by simp⟩
    exact ⟨1,0,Submodule.zero_mem _,by simp [hp a ha ht]⟩
  | zero => exact ⟨0,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    obtain ⟨b,w,hw,rfl⟩ := hy
    exact ⟨a+b,v+w,Submodule.add_mem _ hv hw,by rw [add_smul];abel⟩
  | smul r x _ hx =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    exact ⟨r*a,r • v,Submodule.smul_mem _ _ hv,by rw [smul_add,mul_smul]⟩

theorem peelY {v} (hv : v ∈ grid B i 0) :
    ∃ b : ℂ, ∃ w ∈ grid B i 1, v = b • Y B + w := by
  apply peel B hv
  rintro (a|a|a) ha ht <;> simp only [allowed] at ha ht
  · omega
  · rw [← M_fin,show a.val = 0 by omega]

theorem peelP {v} (hv : v ∈ grid B i j) :
    ∃ b : ℂ, ∃ w ∈ grid B (i+1) j, v = b • P B i + w := by
  apply peel B hv
  rintro (a|a|a) ha ht <;> simp only [allowed] at ha ht
  · rw [← P_fin,show a.val = i by omega]
  · omega

theorem xread (he : 0 < e) :
    ∃ L : Vec d →ₗ[ℂ] ℂ, L (Xtop B) = 1 ∧ ∀ v ∈ grid B e 0, L v = 0 := by
  let a : Fin e := ⟨e-1,by omega⟩
  refine ⟨B.coord (.inl a),?_,fun v hv ↦ entry B hv (by simp [allowed])⟩
  rw [show Xtop B = _ from P_fin B a]
  simp [Basis.coord_apply]

theorem mread (hi : i < k) :
    ∃ L : Vec d →ₗ[ℂ] ℂ, L (M B i) = 1 ∧ ∀ v ∈ grid B 0 (i+1), L v = 0 := by
  let a : Fin k := ⟨i,hi⟩
  refine ⟨B.coord (.inr (.inl a)),?_,fun v hv ↦ entry B hv (by simp [allowed,a])⟩
  rw [show M B i = _ from M_fin B a]
  simp [Basis.coord_apply]

include h in
theorem recoverP (n : ℕ) (a : Fin e) (ha : n+a.val+1 < e) :
    (B.coord (.inl ⟨n+a.val+1,ha⟩)).comp (law B c (P B n)) = B.coord (.inl a) := by
  apply B.ext
  rintro (b|b|b) <;> rw [LinearMap.comp_apply]
  · rw [← P_fin,pp]
    unfold P
    split
    · simp [Basis.coord_apply,Finsupp.single_apply,Fin.ext_iff]
    simp [Basis.coord_apply,Finsupp.single_apply,show b ≠ a by intro he;subst b;omega]
  · rw [← M_fin,pm B c h]
    unfold M
    split <;> simp [Basis.coord_apply,Finsupp.single_apply]
  · rw [← z_fin,pz]
    simp [Basis.coord_apply,Finsupp.single_apply,Z]

include h in
theorem recoverM (n : ℕ) (a : Fin k) (ha : n+a.val+1 < k) :
    (B.coord (.inr (.inl ⟨n+a.val+1,ha⟩))).comp (law B c (P B n)) =
      B.coord (.inr (.inl a)) := by
  apply B.ext
  rintro (b|b|b) <;> rw [LinearMap.comp_apply]
  · rw [← P_fin,pp]
    unfold P
    split <;> simp [Basis.coord_apply,Finsupp.single_apply]
  · rw [← M_fin,pm B c h]
    unfold M
    split
    · simp [Basis.coord_apply,Finsupp.single_apply,Fin.ext_iff]
    simp [Basis.coord_apply,Finsupp.single_apply,show b ≠ a by intro he;subst b;omega]
  · rw [← z_fin,pz]
    simp [Basis.coord_apply,Finsupp.single_apply,Z]

include h in
theorem shift {n : ℕ} {v} (hv : law B c (P B n) v = 0) :
    ∃ a : ℂ, ∃ w ∈ grid B (e-(n+1)) (k-(n+1)), v = a • Z B + w := by
  obtain ⟨a,w,hw,rfl⟩ := decomp B v
  rw [map_add,map_smul,pz,smul_zero,zero_add] at hv
  refine ⟨a,w,?_,rfl⟩
  apply B.mem_span_image.mpr
  intro b hb
  change allowed _ _ b
  by_contra hh
  apply Finsupp.mem_support_iff.mp hb
  rcases b with b|b|b <;> simp only [allowed] at hh
  · rw [← Basis.coord_apply,← recoverP B c h n b (by omega),LinearMap.comp_apply,hv,map_zero]
  · rw [← Basis.coord_apply,← recoverM B c h n b (by omega),LinearMap.comp_apply,hv,map_zero]
  · exact entry B hw (by simp [allowed])
end HilbertModality.Drop

/-! The annihilators of the second and kth powers constrain the images of z and y. -/
namespace HilbertModality.Drop
variable {e k d i j : ℕ} (B : Frame e k d) (c : ℂ)

theorem ykill {v} (hv : v ∈ grid B i j) (hi : k ≤ i+1) (hj : 1 ≤ j) :
    law B c (Y B) v = 0 := by
  have hm := grid_mul B c (show Y B ∈ grid B (e+k) 0 from mmem B le_rfl) hv (.inr hj)
  rwa [last B (by omega) (by omega),Submodule.mem_bot] at hm

variable {e k d i j : ℕ} {B : Frame e k d} {c c' : ℂ} (h : Fits e k)
    {g : Vec d ≃ₗ[ℂ] Vec d}
    (hg : ∀ u v, g (law B c u v) = law B c' (g u) (g v))
include h hg

theorem image (hi : 1 ≤ i) : (grid B i i).map g.toLinearMap = grid B i i := by
  have hr : TopLayer.Respects (law B c) (law B c') g.toLinearMap := hg
  have he := hr.powers g.surjective i
  obtain _|n := i
  · omega
  rwa [powers B c h,powers B c' h] at he

theorem preserve (hi : 1 ≤ i) {v} (hv : v ∈ grid B i i) : g v ∈ grid B i i := by
  rw [← image h hg hi]
  exact ⟨v,hv,rfl⟩

theorem annihilate (hi : 1 ≤ i) {u} (hu : ∀ v ∈ grid B i i, law B c u v = 0) :
    law B c' (P B i) (g u) = 0 := by
  have hp : P B i ∈ grid B i i := pmem B le_rfl
  rw [← image h hg hi] at hp
  obtain ⟨v,hv,hv'⟩ := hp
  change g v = _ at hv'
  rw [comm,← hv',← hg,hu v hv,map_zero]

theorem changeX : ∃ a : ℂ, g (Xtop B) = a • Xtop B ∧ a ≠ 0 := by
  have := h.lo
  have := h.lt
  have hx := preserve h hg (by omega : 1 ≤ e-1) (pmem B le_rfl)
  obtain ⟨a,ha⟩ := line B (anti B le_rfl (by omega) hx)
  refine ⟨a,ha,fun hz ↦ ?_⟩
  rw [hz,zero_smul,map_eq_zero_iff _ g.injective] at ha
  obtain ⟨L,hl,_⟩ := xread B (by omega)
  change Xtop B = 0 at ha
  rw [ha,map_zero] at hl
  exact zero_ne_one hl

theorem changeZ : ∃ f : ℂ, ∃ D ∈ grid B (e-2) (k-2), g (Z B) = f • Z B + D :=
  shift B c' h (annihilate h hg (le_refl 1) fun _ hv ↦ zkill B c hv le_rfl)

theorem changeY : ∃ t b : ℂ, ∃ w ∈ grid B (e-k) 1, g (Y B) = t • Z B + (b • Y B + w) := by
  have := h.lo
  have hz := annihilate h hg (by omega : 1 ≤ k-1)
    (fun v hv ↦ ykill B c hv (by omega) (by omega))
  obtain ⟨a,v,hv,he⟩ := shift B c' h hz
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.sub_self] at hv
  obtain ⟨b,w,hw,rfl⟩ := peelY B hv
  exact ⟨a,b,w,hw,he⟩

end HilbertModality.Drop
