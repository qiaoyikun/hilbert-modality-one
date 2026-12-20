import HilbertModality.PencilFourModel

/-! Reduction of every four-variable pencil, including singular pencils. -/
noncomputable section
namespace HilbertModality.Pencil4
open Module Conics

def sub (e : W ≃ₗ[ℂ] W) := (LinearEquiv.refl ℂ ℂ).prodCongr e

def pull (e : W ≃ₗ[ℂ] W) (A : Form) :=
  A.compl₁₂ (sub e).toLinearMap (sub e).toLinearMap

def restrict (A : Form) :=
  A.compl₁₂ (LinearMap.inr ℂ ℂ W) (LinearMap.inr ℂ ℂ W)

theorem plane (A B : Form) :
    ∃ (e : W ≃ₗ[ℂ] W) (b c : Bool),
      (∀ x y, pull e A (0,x,y) (0,x,y) = bit b*x^2+bit c*y^2) ∧
      (b = true ∨ c = true ∨
        ∃ i j : Bool, ∀ x y, pull e B (0,x,y) (0,x,y) = bit i*x^2+bit j*y^2) := by
  have hd : finrank ℂ W = 2 := by simp [W,finrank_prod]
  obtain ⟨b,c,e,he⟩ := diagonal_two (restrict A) hd
  by_cases hb : b = true
  · exact ⟨e,b,c,he,.inl hb⟩
  by_cases hc : c = true
  · exact ⟨e,b,c,he,.inr (.inl hc)⟩
  obtain ⟨i,j,k,hk⟩ := diagonal_two (restrict B) hd
  refine ⟨k,b,c,?_,.inr (.inr ⟨i,j,hk⟩)⟩
  intro x y
  change restrict A (k (x,y)) (k (x,y)) = _
  obtain ⟨⟨r,s⟩,h⟩ := e.surjective (k (x,y))
  rw [← h,he]
  simp [bit,hb,hc]

theorem planeExpand (A B : Form) (b c : Bool)
    (hA : ∀ x y, A (0,x,y) (0,x,y) = bit b*x^2+bit c*y^2)
    (hB : b = true ∨ c = true ∨
      ∃ i j : Bool, ∀ x y, B (0,x,y) (0,x,y) = bit i*x^2+bit j*y^2) :
    Covered (fun z : U ↦ (A z.2 z.2,z.1*z.2.1+B z.2 z.2)) := by
  obtain ⟨a,_,_,d,e,_,ha⟩ := expand A
  obtain ⟨p,f,h,q,z,g,hb⟩ := expand B
  have hs : b = true ∨ c = true ∨ g = 0 := by
    rcases hB with h|h|⟨i,j,hh⟩
    · exact .inl h
    · exact .inr (.inl h)
    right;right
    have eq (x y) := (hb 0 x y).symm.trans (hh x y)
    linear_combination eq 1 1 - eq 1 0 - eq 0 1
  refine dropR p q z ?_ (markedAll a b c d e f g h hs)
  intro r t x y
  simp only [ha,hb,binary,Prod.mk.injEq]
  constructor
  · linear_combination (ha 0 x y).symm.trans (hA x y)
  ring

theorem align {L : V →ₗ[ℂ] ℂ} (hl : L ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ v, L (e v) = v.1 := by
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  let u := (L v)⁻¹ • v
  have hu : L u = 1 := by unfold u;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  have hr : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr fun a ↦
    ⟨a • u,by rw [map_smul,hu,smul_eq_mul,mul_one]⟩
  have hd : finrank ℂ (LinearMap.ker L) = 2 := by
    have h := L.finrank_range_add_finrank_ker
    rw [hr,finrank_top,finrank_self,show finrank ℂ V = 3 by simp [V,W,finrank_prod]] at h
    omega
  let j : W ≃ₗ[ℂ] LinearMap.ker L := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd];simp [W,finrank_prod])
  let f : V → V := fun v ↦ v.1 • u+(j v.2).val
  have hf (v : V) : L (f v) = v.1 := by
    unfold f
    rw [map_add,map_smul,hu,
      LinearMap.mem_ker.mp (j v.2).property,smul_eq_mul,mul_one,add_zero]
  have hg : InvertibleMap f := by
    apply gl
    · intros;simp [f,add_smul];abel
    · intros;simp [f,smul_add,smul_smul]
    rintro ⟨t,p⟩ hz
    have ht := hf (t,p)
    rw [hz,map_zero] at ht
    change 0 = t at ht
    subst t
    have hp : j p = 0 := Subtype.ext (by simpa [f] using hz)
    rw [map_eq_zero_iff _ j.injective] at hp
    simp [hp]
  obtain ⟨e,he⟩ := hg
  exact ⟨e,fun v ↦ by rw [he,hf]⟩

theorem active (A B : Form) {L : V →ₗ[ℂ] ℂ} (hl : L ≠ 0) :
    Covered (fun z : U ↦ (A z.2 z.2,z.1*L z.2+B z.2 z.2)) := by
  obtain ⟨e,he⟩ := align hl
  let C := A.compl₁₂ e.toLinearMap e.toLinearMap
  let D := B.compl₁₂ e.toLinearMap e.toLinearMap
  obtain ⟨p,b,c,ha,hb⟩ := plane C D
  let F := (LinearEquiv.refl ℂ ℂ).prodCongr ((sub p).trans e)
  refine step (f := F) ⟨F,fun _ ↦ rfl⟩ gl_id
    (planeExpand (pull p C) (pull p D) b c ha hb) ?_
  intro r t x y
  let v := sub p (t,x,y)
  change (A (e v) (e v),r*L (e v)+B (e v) (e v)) = _
  rw [he]
  rfl

def family (A B : Form) (L : V →ₗ[ℂ] ℂ) (u : ℂ) (z : U) : W :=
  (A z.2 z.2,u*z.1^2+z.1*L z.2+B z.2 z.2)

theorem ternary (A B : Form) (w : W) :
    Covered (fun z : U ↦ (A z.2 z.2,B z.2 z.2)+z.1^2 • w) :=
  extend _ (quadrics (LinearMap.BilinMap.toQuadraticMap A)
    (LinearMap.BilinMap.toQuadraticMap B)) w

theorem radical (A B : Form) (L : V →ₗ[ℂ] ℂ) (u : ℂ) :
    Covered (family A B L u) := by
  by_cases hu : u = 0
  · unfold family
    subst u
    by_cases hl : L = 0
    · subst L
      simpa [family] using ternary A B 0
    simpa [family] using active A B hl
  let p := -(2*u)⁻¹
  have hp : 2*u*p = -1 := by
    unfold p
    rw [mul_neg,mul_inv_cancel₀ (mul_ne_zero (by norm_num) hu)]
  let C : Form := B + (u*p^2+p) • (LinearMap.mul ℂ ℂ).compl₁₂ L L
  have hc (v) : C v v = B v v+(u*p^2+p)*L v*L v := by
    change B v v+(u*p^2+p)*(L v*L v) = _
    ring
  have hf : InvertibleMap (fun z : U ↦ (z.1+p*L z.2,z.2)) := by
    apply gl
    · intros;simp [Prod.ext_iff];ring
    · intros;simp [Prod.ext_iff];ring
    rintro ⟨r,t⟩ hz
    change (r+p*L t,t) = ((0:ℂ),(0:V)) at hz
    rw [Prod.mk.injEq] at hz
    obtain ⟨hr,rfl⟩ := hz
    simp at hr
    simp [hr]
  refine step hf gl_id (ternary A C (0,u)) ?_
  intro r t x y
  simp [family,hc,Prod.ext_iff]
  linear_combination r*L (t,x,y)*hp

theorem singular (A B : Bi) (hs : ∀ u v, A u v = A v u) {r : U}
    (hr : r ≠ 0) (hz : A r = 0) : Covered (fun v ↦ (A v v,B v v)) := by
  let R := Submodule.span ℂ ({r} : Set U)
  obtain ⟨M,hM⟩ := R.exists_isCompl
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ U r hr
  have hd : finrank ℂ M = 3 := by
    have h := Submodule.finrank_add_eq_of_isCompl hM
    rw [← e.finrank_eq,finrank_self,show finrank ℂ U = 4 by simp [U,V,W,finrank_prod]] at h
    omega
  let p : V ≃ₗ[ℂ] M := LinearEquiv.ofFinrankEq _ _ (by rw [hd];simp [V,W,finrank_prod])
  let g := (e.prodCongr p).trans (R.prodEquivOfIsCompl M hM)
  let f := M.subtype.comp p.toLinearMap
  let L := (B r + B.flip r).comp f
  have h (v : U) : A v r = 0 := by rw [hs,hz,LinearMap.zero_apply]
  refine step (f := g) ⟨g,fun _ ↦ rfl⟩ gl_id
    (radical (A.compl₁₂ f f) (B.compl₁₂ f f) L (B r r)) ?_
  intro a t x y
  change (A (a • r+f (t,x,y)) (a • r+f (t,x,y)),
    B (a • r+f (t,x,y)) (a • r+f (t,x,y))) =
    (A (f (t,x,y)) (f (t,x,y)), B r r * a^2+a*(B r (f (t,x,y))+B (f (t,x,y)) r) +
      B (f (t,x,y)) (f (t,x,y)))
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hz,h,smul_zero,
    LinearMap.zero_apply,add_zero,zero_add,Prod.mk.injEq,true_and,smul_eq_mul]
  constructor <;> ring

private theorem switchW (c : ℂ) : InvertibleMap (fun w : W ↦ (w.2,w.1+c*w.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; ring
  · intros; simp [Prod.ext_iff,smul_eq_mul]; ring
  · rintro ⟨x,y⟩ h
    simp [Prod.ext_iff] at h
    obtain ⟨rfl,h⟩ := h
    simp at h
    simp [h,Prod.ext_iff]

theorem full (A B : Bi) (ha : ∀ u v, A u v = A v u) (hb : ∀ u v, B u v = B v u) :
    Covered (fun v ↦ (A v v,B v v)) := by
  by_cases hi : Function.Injective A
  · have hd : finrank ℂ U = finrank ℂ (U →ₗ[ℂ] ℂ) := by
      change finrank ℂ U = finrank ℂ (Dual ℂ U)
      simp
    let e := LinearEquiv.ofBijective A
      ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
    let T := e.symm.toLinearMap.comp B
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨r,hr⟩ := hc.exists_hasEigenvector
    have h : B r = c • A r := by
      have h' : e.symm (B r) = c • r := hr.apply_eq_smul
      rw [e.symm_apply_eq,map_smul] at h'
      exact h'
    have hz : (B - c • A) r = 0 := by rw [LinearMap.sub_apply,LinearMap.smul_apply,h,sub_self]
    have hs (x y) : (B - c • A) x y = (B - c • A) y x := by
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,ha x y,hb x y]
    refine step gl_id (switchW c) (singular _ A hs hr.2 hz) ?_
    intro r x y z
    simp [smul_eq_mul]
  · have h : ¬ ∀ x, A x = 0 → x = 0 :=
      fun h ↦ hi (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
    push_neg at h
    obtain ⟨r,hz,hr⟩ := h
    exact singular A B ha hr hz

theorem classify (A B : QuadraticForm ℂ U) : Covered (fun v ↦ (A v,B v)) := by
  simpa only [QuadraticMap.associated_eq_self_apply] using
    full (QuadraticMap.associatedHom ℂ A) (QuadraticMap.associatedHom ℂ B)
      (QuadraticMap.associated_isSymm ℂ A) (QuadraticMap.associated_isSymm ℂ B)
end HilbertModality.Pencil4
