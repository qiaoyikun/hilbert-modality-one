import HilbertModality.FiniteShape
import HilbertModality.Terminal.Quartic
import HilbertModality.Terminal.SymmetricPairs
import HilbertModality.TernaryOutputs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sigma

section PencilOrbit

/-!
# Eight pencils of ternary quadrics

We use the companion's input and output spaces V and W. Representatives
are ordered as in Fixed.pencils, in particular indices 5 and 6 are O₇
and O₆. The changes of basis act on the entire pair.
-/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace TerminalGeometry.Pencils

def shape (i : Fin 8) : Pair
  | (x,y,z) => match i.val with
    | 0 => (x*y,x^2+y^2+z^2)
    | 1 => (x*y,x^2+z^2)
    | 2 => (x*y,z^2)
    | 3 => (x*y,y^2+x*z)
    | 4 => (x^2,y^2+x*z)
    | 5 => (x*y,x*z)
    | 6 => (x^2,y^2)
    | _ => (x^2,x*y)

def EquivPair (P Q : Pair) :=
  ∃ (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W), ∀ v, P (g v) = h (Q v)

def Weak (P Q : Pair) :=
  ∃ (g : V →ₗ[ℂ] V) (h : W →ₗ[ℂ] W), ∀ v, Q v = h (P (g v))

def Full (P : Pair) := ∀ f : W →ₗ[ℂ] ℂ, (∀ v, f (P v) = 0) → f = 0

variable {P Q R : Pair}

theorem expand_out {M : Type} [AddCommGroup M] [Module ℂ M] (f : W →ₗ[ℂ] M)
    (w : W) : f w = w.1 • f (1,0) + w.2 • f (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  simp [Prod.smul_mk,smul_eq_mul]

theorem full_iff :
    Full P ↔ ∀ a b : ℂ, (∀ v, a*(P v).1 + b*(P v).2 = 0) → a = 0 ∧ b = 0 := by
  constructor
  · intro h a b hh
    let f : W →ₗ[ℂ] ℂ := a • LinearMap.fst _ _ _ + b • LinearMap.snd _ _ _
    have hf := h f hh
    exact ⟨by simpa [f] using DFunLike.congr_fun hf (1,0),
      by simpa [f] using DFunLike.congr_fun hf (0,1)⟩
  intro h f hf
  obtain ⟨ha,hb⟩ := h (f (1,0)) (f (0,1)) (fun v ↦ by
    have hh := hf v
    rw [expand_out f] at hh
    simpa [smul_eq_mul,mul_comm] using hh)
  apply LinearMap.ext
  intro w
  rw [expand_out,ha,hb,smul_zero,smul_zero,add_zero,LinearMap.zero_apply]

namespace EquivPair

theorem refl (P) : EquivPair P P := ⟨.refl _ _,.refl _ _,fun _ ↦ rfl⟩

theorem symm (h : EquivPair P Q) : EquivPair Q P := by
  obtain ⟨g,k,h⟩ := h
  exact ⟨g.symm,k.symm,fun v ↦ by rw [LinearEquiv.eq_symm_apply,← h,g.apply_symm_apply]⟩

theorem trans (h : EquivPair P Q) (h' : EquivPair Q R) : EquivPair P R := by
  obtain ⟨g,k,h⟩ := h
  obtain ⟨g',k',h'⟩ := h'
  exact ⟨g'.trans g,k'.trans k,fun v ↦ by simp only [LinearEquiv.trans_apply,h,h']⟩

theorem weak (h : EquivPair P Q) : Weak P Q := by
  obtain ⟨g,k,h⟩ := h
  exact ⟨g.toLinearMap,k.symm.toLinearMap,fun v ↦ by simp [h]⟩

theorem full (h : EquivPair P Q) (hp : Full P) : Full Q := by
  obtain ⟨g,k,h⟩ := h
  intro f hf
  have hh : f.comp k.symm.toLinearMap = 0 := by
    apply hp
    intro v
    obtain ⟨u,rfl⟩ := g.surjective v
    simp [h,hf]
  apply LinearMap.ext
  intro v
  simpa using DFunLike.congr_fun hh (k v)

theorem of_move {f : V → V} {k : W → W} (hf : InvertibleMap f) (hk : InvertibleMap k)
    (h : ∀ x y z : ℂ, P (f (x,y,z)) = k (Q (x,y,z))) : EquivPair P Q := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨l,hl⟩ := hk
  exact ⟨g,l,fun ⟨x,y,z⟩ ↦ by rw [hg,hl,h]⟩

end EquivPair

theorem shape_full (i : Fin 8) : Full (shape i) := by
  apply full_iff.mpr
  intro a b h
  have h1 := h (1,0,0)
  have h2 := h (0,1,0)
  have h3 := h (0,0,1)
  have h4 := h (1,1,0)
  have h5 := h (1,0,1)
  fin_cases i <;> norm_num [shape] at h1 h2 h3 h4 h5 <;> simp_all

def Listed (P : Pair) := Full P → ∃ i, EquivPair P (shape i)

theorem EquivPair.listed (h : EquivPair P Q) (hq : Listed Q) : Listed P := by
  intro hp
  obtain ⟨i,hi⟩ := hq (h.full hp)
  exact ⟨i,h.trans hi⟩

theorem shape_listed (i : Fin 8) : Listed (shape i) := fun _ ↦ ⟨i,.refl _⟩

theorem first_zero (h : ∀ v, (P v).1 = 0) : Listed P := fun hp ↦
  False.elim (one_ne_zero ((full_iff.mp hp 1 0 (fun v ↦ by simp [h])).1))

theorem second_zero (h : ∀ v, (P v).2 = 0) : Listed P := fun hp ↦
  False.elim (one_ne_zero ((full_iff.mp hp 0 1 (fun v ↦ by simp [h])).2))

end TerminalGeometry.Pencils

end

end PencilOrbit

section PencilSplit

/-! A pencil containing a reduced singular conic. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace TerminalGeometry.Pencils

variable {a b c d e f : ℂ}

theorem root (ha : a ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ a*t^2 = 1 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  refine ⟨t,fun he ↦ inv_ne_zero ha (by rw [← ht,he];norm_num),?_⟩
  rw [ht,mul_inv_cancel₀ ha]

theorem switch : InvertibleMap (fun v : V ↦ (v.2.1,v.1,v.2.2)) := by
  apply gl
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h ⊢
    tauto

theorem exchange : InvertibleMap (fun v : W ↦ (v.2,v.1)) :=
  ⟨LinearEquiv.prodComm _ _ _,fun _ ↦ rfl⟩

theorem swap_split (a b c d e f : ℂ) :
    EquivPair (splitPair a b c d e f) (splitPair b a c d f e) := by
  apply EquivPair.of_move switch gl_id
  intro x y z
  simp only [splitPair,id,Prod.mk.injEq]
  constructor <;> ring

theorem diagonal (a b c d : ℂ) (hc : c ≠ 0) :
    EquivPair (splitPair a b c d 0 0)
      (shape (if a = 0 then (if b = 0 then 2 else 1) else if b = 0 then 1 else 0)) := by
  obtain ⟨r,i,hr,hi⟩ := scaled a
  obtain ⟨s,j,hs,hj⟩ := scaled b
  obtain ⟨t,ht,ht'⟩ := root hc
  have h : EquivPair (splitPair a b c d 0 0) (splitPair (bit i) (bit j) 1 0 0 0) := by
    apply EquivPair.of_move (triangular hr hs ht 0 0)
      (lower (mul_ne_zero hr hs) one_ne_zero (d*r*s))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,← hi,← hj]
    constructor
    · ring
    linear_combination z^2*ht'
  have hu : a = 0 ↔ bit i = 0 := by rw [← hi]; simp [hr]
  have hv : b = 0 ↔ bit j = 0 := by rw [← hj]; simp [hs]
  apply h.trans
  rw [if_congr hu rfl rfl,if_congr hv rfl rfl,if_congr hv rfl rfl]
  cases i <;> cases j <;> simp [bit]
  · convert EquivPair.refl (shape 2) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair]
  · apply (swap_split _ _ _ _ _ _).trans
    convert EquivPair.refl (shape 1) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair]
  · convert EquivPair.refl (shape 1) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair]
  convert EquivPair.refl (shape 0) using 1
  funext ⟨x,y,z⟩;simp [shape,splitPair]

private theorem rotate : InvertibleMap
    (fun v : V ↦ (v.1+v.2.1,v.1-v.2.1,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff,sub_eq_zero] at h
  obtain ⟨hs,rfl,rfl⟩ := h
  have hx : x = 0 := by linear_combination hs/2
  simp [Prod.ext_iff,hx]

private theorem rotate_out : InvertibleMap (fun v : W ↦ (v.1-v.2,2*v.1+2*v.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y⟩ h
  simp [Prod.ext_iff,sub_eq_zero] at h
  obtain ⟨rfl,he⟩ := h
  have hx : x = 0 := by linear_combination he/4
  simp [Prod.ext_iff,hx]

theorem binary_line (a b d : ℂ) : Listed (splitPair a b 0 d 0 0) := by
  obtain ⟨r,i,hr,hi⟩ := scaled a
  obtain ⟨s,j,hs,hj⟩ := scaled b
  have h : EquivPair (splitPair a b 0 d 0 0) (splitPair (bit i) (bit j) 0 0 0 0) := by
    apply EquivPair.of_move (triangular hr hs one_ne_zero 0 0)
      (lower (mul_ne_zero hr hs) one_ne_zero (d*r*s))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,← hi,← hj]
    constructor <;> ring
  have h7 : Listed (splitPair 1 0 0 0 0 0) := by
    refine fun _ ↦ ⟨7,EquivPair.of_move gl_id exchange ?_⟩
    intro x y z; simp [splitPair,shape]
  apply h.listed
  cases i <;> cases j
  · exact second_zero (by rintro ⟨x,y,z⟩;simp [bit,splitPair])
  · exact (swap_split _ _ _ _ _ _).listed h7
  · exact h7
  refine fun _ ↦ ⟨6,EquivPair.of_move rotate rotate_out ?_⟩
  intro x y z
  simp [splitPair,bit,shape,Prod.ext_iff];constructor <;> ring

private theorem cross_in : InvertibleMap
    (fun v : V ↦ (v.1+Complex.I*v.2.2,v.1-Complex.I*v.2.2,v.2.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff] at h
  obtain ⟨h1,h2,rfl⟩ := h
  have hx : x = 0 := by linear_combination (h1+h2)/2
  simp [hx,Complex.I_ne_zero] at h1
  simp [Prod.ext_iff,hx,h1]

private theorem cross_out : InvertibleMap (fun v : W ↦ (v.2,2*v.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; ring
  · intros; simp [Prod.ext_iff,smul_eq_mul]; ring
  rintro ⟨x,y⟩ h
  simp [Prod.ext_iff] at h ⊢
  tauto

theorem cross (a b d : ℂ) (he : e ≠ 0) (hf : f ≠ 0) :
    EquivPair (splitPair a b 0 d e f) (shape 1) := by
  have h : EquivPair (splitPair a b 0 d e f) (splitPair 0 0 0 0 1 1) := by
    apply EquivPair.of_move (triangular (inv_ne_zero he) (inv_ne_zero hf)
      one_ne_zero (-a*(e⁻¹)^2) (-b*(f⁻¹)^2))
      (lower (mul_ne_zero (inv_ne_zero he) (inv_ne_zero hf)) one_ne_zero
        (d*e⁻¹*f⁻¹-b*(f⁻¹)^2-a*(e⁻¹)^2))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,mul_zero,zero_mul,mul_inv_cancel_left₀ he,
      mul_inv_cancel_left₀ hf]
    constructor <;> ring
  apply h.trans
  apply EquivPair.of_move cross_in cross_out
  intro x y z
  simp [splitPair,shape,Prod.ext_iff]
  constructor
  · linear_combination -z^2*Complex.I_sq
  ring

theorem single_cross (a b d : ℂ) (he : e ≠ 0) :
    EquivPair (splitPair a b 0 d e 0) (shape (if b = 0 then 5 else 3)) := by
  obtain ⟨s,j,hs,hj⟩ := scaled b
  have h : EquivPair (splitPair a b 0 d e 0) (splitPair 0 (bit j) 0 0 1 0) := by
    apply EquivPair.of_move (triangular (inv_ne_zero he) hs one_ne_zero (-a*(e⁻¹)^2) 0)
      (lower (mul_ne_zero (inv_ne_zero he) hs) one_ne_zero (d*e⁻¹*s))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,← hj,mul_inv_cancel_left₀ he]
    constructor <;> ring
  have hv : b = 0 ↔ bit j = 0 := by rw [← hj]; simp [hs]
  apply h.trans
  rw [if_congr hv rfl rfl]
  cases j <;> simp [bit]
  · convert EquivPair.refl (shape 5) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair,bit]
  convert EquivPair.refl (shape 3) using 1
  funext ⟨x,y,z⟩;simp [shape,splitPair,bit]

theorem split_listed (a b c d e f : ℂ) : Listed (splitPair a b c d e f) := by
  by_cases hc : c = 0
  · subst c
    by_cases he : e = 0
    · subst e
      by_cases hf : f = 0
      · subst f;exact binary_line a b d
      exact fun _ ↦ ⟨_,(swap_split _ _ _ _ _ _).trans (single_cross b a d hf)⟩
    by_cases hf : f = 0
    · subst f;exact fun _ ↦ ⟨_,single_cross a b d he⟩
    exact fun _ ↦ ⟨_,cross a b d he hf⟩
  have h : EquivPair (splitPair a b c d e f)
      (splitPair (a-e^2/(4*c)) (b-f^2/(4*c)) c 0 0 0) := by
    apply EquivPair.of_move (triangular one_ne_zero one_ne_zero one_ne_zero (-e/(2*c)) (-f/(2*c)))
      (lower one_ne_zero one_ne_zero (d-e*f/(2*c)))
    intro x y z
    simp only [splitPair,Prod.mk.injEq]
    constructor
    · ring
    field_simp
    ring
  exact fun _ ↦ ⟨_,h.trans (diagonal _ _ _ _ hc)⟩

end TerminalGeometry.Pencils

end

end PencilSplit

section PencilDouble

/-! Pencils containing a square, and removal of redundant companion codes. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace TerminalGeometry.Pencils

variable {a b c d e f : ℂ}

def dbl (a b c d e f : ℂ) : Pair
  | (x,y,z) => (x^2,a*x^2 + b*y^2 + c*z^2 + d*x*y + e*x*z + f*y*z)

theorem swap_dbl (a b c d e f : ℂ) :
    EquivPair (dbl a b c d e f) (dbl a c b e d f) := by
  have h : InvertibleMap (fun v : V ↦ (v.1,v.2.2,v.2.1)) :=
    ⟨(LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.prodComm _ _ _),fun _ ↦ rfl⟩
  apply EquivPair.of_move h gl_id
  intro x y z
  simp [dbl];ring

theorem shear {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) (u v : ℂ) :
    InvertibleMap (fun p : V ↦ (p.1,r*p.2.1 + u*p.1,s*p.2.2 + v*p.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h
    obtain ⟨rfl,h⟩ := h
    simpa [Prod.ext_iff,hr,hs] using h

theorem eliminate (a d c e : ℂ) (hb : b ≠ 0) :
    EquivPair (dbl a b c d e 0) (dbl 0 1 c 0 e 0) := by
  obtain ⟨r,hr,hr'⟩ := root hb
  let u := -d/(2*b)
  apply EquivPair.of_move (shear hr one_ne_zero u 0)
    (lower one_ne_zero one_ne_zero (a+b*u^2+d*u))
  intro x y z
  simp [dbl]
  have he : 2*b*u + d = 0 := by unfold u;field_simp;ring
  linear_combination y^2*hr' + r*x*y*he

private theorem split_diag :
    EquivPair (dbl 0 1 1 0 0 0) (shape 2) := by
  have hi : InvertibleMap (fun v : V ↦ (v.2.2,v.1+v.2.1,Complex.I*(v.1-v.2.1))) := by
    apply gl
    · intros; simp [Prod.ext_iff];repeat' first | constructor | ring1
    · intros; simp [Prod.ext_iff,smul_eq_mul];repeat' first | constructor | ring1
    rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff,Complex.I_ne_zero,sub_eq_zero] at h
    obtain ⟨rfl,hs,rfl⟩ := h
    have hx : x = 0 := by linear_combination hs/2
    simp [Prod.ext_iff,hx]
  have ho : InvertibleMap (fun w : W ↦ (w.2,4*w.1)) := by
    apply gl
    · intros; simp [Prod.ext_iff];ring
    · intros; simp [Prod.ext_iff,smul_eq_mul];ring
    rintro ⟨x,y⟩ h
    simp [Prod.ext_iff] at h ⊢
    tauto
  apply EquivPair.of_move hi ho
  intro x y z
  simp [dbl,shape,mul_pow,Complex.I_sq]
  ring

theorem double_regular (a d e : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) :
    EquivPair (dbl a b c d e 0) (shape 2) :=
  (eliminate a d c e hb).trans ((swap_dbl _ _ _ _ _ _).trans
    ((eliminate 0 e _ _ hc).trans split_diag))

theorem double_rank_one (a d e : ℂ) (hb : b ≠ 0) :
    EquivPair (dbl a b 0 d e 0) (shape (if e = 0 then 6 else 4)) := by
  apply (eliminate _ _ _ _ hb).trans
  by_cases he : e = 0
  · rw [if_pos he,he]
    apply EquivPair.of_move gl_id gl_id
    intro x y z;simp [dbl,shape]
  rw [if_neg he]
  apply EquivPair.of_move (shear one_ne_zero (inv_ne_zero he) 0 0) gl_id
  intro x y z
  simp [dbl,shape]
  field_simp
  ring

theorem double_line (a e : ℂ) (hd : d ≠ 0) :
    EquivPair (dbl a 0 0 d e 0) (shape 7) := by
  have hv : InvertibleMap (fun v : V ↦ (v.1,d⁻¹*(v.2.1-e*v.2.2),v.2.2)) := by
    apply gl
    · intros; simp [Prod.ext_iff];ring
    · intros; simp [Prod.ext_iff,smul_eq_mul];ring
    rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff,hd,sub_eq_zero] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp
  apply EquivPair.of_move hv (lower one_ne_zero one_ne_zero a)
  intro x y z
  simp [dbl,shape]
  field_simp
  ring

theorem diagonal_listed (a b c d e : ℂ) : Listed (dbl a b c d e 0) := by
  by_cases hb : b = 0
  · subst b
    by_cases hc : c = 0
    · subst c
      by_cases hd : d = 0
      · subst d
        by_cases he : e = 0
        · subst e
          intro h
          exact (one_ne_zero (full_iff.mp h (-a) 1
            (by rintro ⟨x,y,z⟩;simp [dbl]) |>.2)).elim
        exact fun _ ↦ ⟨7,(swap_dbl _ _ _ _ _ _).trans (double_line _ _ he)⟩
      exact fun _ ↦ ⟨7,double_line _ _ hd⟩
    exact fun _ ↦ ⟨_,(swap_dbl _ _ _ _ _ _).trans (double_rank_one _ _ _ hc)⟩
  by_cases hc : c = 0
  · subst c;exact fun _ ↦ ⟨_,double_rank_one _ _ _ hb⟩
  exact fun _ ↦ ⟨2,double_regular _ _ _ hb hc⟩

private theorem complete_square (a b d e f : ℂ) (hc : c ≠ 0) :
    Listed (dbl a b c d e f) := by
  let u := -f/(2*c)
  apply EquivPair.listed _ (diagonal_listed a (b+c*u^2+f*u) c (d+e*u) e)
  apply EquivPair.of_move (triangular one_ne_zero one_ne_zero one_ne_zero 0 u) gl_id
  intro x y z
  simp [dbl]
  have h : 2*c*u+f = 0 := by unfold u;field_simp;ring
  linear_combination y*z*h

theorem double_listed (a b c d e f : ℂ) : Listed (dbl a b c d e f) := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      by_cases hf : f = 0
      · subst f;exact diagonal_listed _ _ _ _ _
      apply EquivPair.listed _ ((swap_dbl a f 0 (d+e) e f).listed
        (complete_square a 0 e (d+e) f hf))
      apply EquivPair.of_move (triangular one_ne_zero one_ne_zero one_ne_zero 0 1) gl_id
      intro x y z
      simp [dbl];ring
    exact (swap_dbl _ _ _ _ _ _).listed (complete_square a 0 e d f hb)
  exact complete_square _ _ _ _ _ hc

theorem model_listed (i : Code) : Listed (model i) := by
  obtain ⟨s,t,a,b,c,d,e,f⟩ := i
  cases t
  · cases s
    · exact first_zero (by rintro ⟨x,y,z⟩; simp [model,bit])
    apply EquivPair.listed _ (double_listed (bit a) (bit b) (bit c) (bit d) (bit e) (bit f))
    apply EquivPair.of_move gl_id gl_id
    intro x y z;simp [model,bit,dbl]
  let u := bit s
  apply EquivPair.listed _ (split_listed (bit a+bit b*u^2-bit d*u) (bit b) (bit c)
    (bit d-2*bit b*u) (bit e-bit f*u) (bit f))
  apply EquivPair.of_move (shear one_ne_zero one_ne_zero (-u) 0) gl_id
  intro x y z
  simp only [model,u,splitPair,id,Prod.mk.injEq,show bit true = 1 from rfl]
  constructor <;> ring

theorem normal (P : Pair) (h : Done P) (hp : Full P) : ∃ i, EquivPair P (shape i) := by
  obtain ⟨i,g,h,hh⟩ := h
  exact EquivPair.listed (Q := model i) ⟨g,h,hh⟩ (model_listed i) hp

end TerminalGeometry.Pencils

end

end PencilDouble

section SmallOrder

/-!
# Finite orders given by short lists

An entry of `below` lists the strictly lower vertices. The certificates check
transitivity, the topological ordering and the transitive reduction. In
particular no edge is inferred just from a dimension count.
-/

namespace TerminalGeometry

/-- Keep the lower targets for which no intermediate lower vertex exists. -/
def immediate {n : ℕ} (down : Fin n → List (Fin n)) (i : Fin n) : List (Fin n) :=
  (down i).filter fun j ↦ (down i).all fun k ↦ decide (j ∉ down k)

structure SmallOrder (n : ℕ) where
  name : Fin n → String
  below : Fin n → List (Fin n)
  children : Fin n → List (Fin n)
  sorted : ∀ i, ∀ j ∈ below i, i < j
  trans : ∀ i, ∀ j ∈ below i, ∀ k ∈ below j, k ∈ below i
  reduction : ∀ i, immediate below i = children i
  distinct : ∀ i, (children i).Nodup

namespace SmallOrder

variable {n : ℕ} (D : SmallOrder n)

structure Vertex (D : SmallOrder n) where
  idx : Fin n
  deriving DecidableEq

def enum : Fin n ≃ D.Vertex where
  toFun := Vertex.mk
  invFun := Vertex.idx
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype D.Vertex := Fintype.ofEquiv _ D.enum

theorem vertices : Nat.card D.Vertex = n := (Nat.card_congr D.enum.symm).trans (Nat.card_fin n)

instance : PartialOrder D.Vertex where
  le x y := x.idx = y.idx ∨ x.idx ∈ D.below y.idx
  le_refl x := .inl rfl
  le_trans := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ (h | h) (e | e)
    · exact .inl (h.trans e)
    · exact .inr (h.symm ▸ e)
    · exact .inr (e ▸ h)
    · exact .inr (D.trans _ _ e _ h)
  le_antisymm := by
    intro x y h e
    apply D.enum.symm.injective
    exact h.elim id fun h ↦ e.elim Eq.symm fun e ↦
      ((D.sorted _ _ h).not_ge (D.sorted _ _ e).le).elim

theorem lt_iff (x y : D.Vertex) : x < y ↔ x.idx ∈ D.below y.idx := by
  constructor
  · exact fun h ↦ h.le.resolve_left fun he ↦ h.ne (D.enum.symm.injective he)
  intro h
  exact lt_of_le_of_ne (.inr h) fun he ↦
    (D.sorted _ _ h).ne (congrArg Vertex.idx he.symm)

theorem edge_iff (x y : D.Vertex) : x ⋖ y ↔ x.idx ∈ D.children y.idx := by
  rw [← D.reduction, immediate, List.mem_filter, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(D.lt_iff _ _).mp h.lt, fun i hi hx ↦
      h.2 ((D.lt_iff x ⟨i⟩).mpr hx) ((D.lt_iff ⟨i⟩ y).mpr hi)⟩
  rintro ⟨h, h'⟩
  exact ⟨(D.lt_iff _ _).mpr h, fun z hx hy ↦
    h' _ ((D.lt_iff _ _).mp hy) ((D.lt_iff _ _).mp hx)⟩

theorem isBottom (i : Fin n) (h : ∀ j, i = j ∨ i ∈ D.below j) : ∀ x, D.enum i ≤ x :=
  fun x ↦ h x.idx

theorem isTop (i : Fin n) (h : ∀ j, j = i ∨ j ∈ D.below i) : ∀ x, x ≤ D.enum i :=
  fun x ↦ h x.idx

theorem max_iff (x : D.Vertex) : IsMax x ↔ ∀ i, x.idx ∉ D.below i := by
  constructor
  · intro hx i hi
    have he := (D.lt_iff x ⟨i⟩).mpr hi
    exact he.not_ge (hx he.le)
  intro h y hy
  exact le_of_eq (D.enum.symm.injective (hy.resolve_right (h y.idx))).symm

def edgeListEquiv : Edges D.Vertex ≃ Σ i : Fin n, ↥(D.children i).toFinset where
  toFun e := ⟨e.val.1.idx, e.val.2.idx, List.mem_toFinset.mpr ((D.edge_iff _ _).mp e.property)⟩
  invFun e := ⟨(⟨e.1⟩, ⟨e.2.val⟩), (D.edge_iff _ _).mpr (List.mem_toFinset.mp e.2.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem covers : coverCount D.Vertex = (List.ofFn fun i ↦ (D.children i).length).sum := by
  unfold coverCount
  rw [Nat.card_congr D.edgeListEquiv, Nat.card_sigma, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup (D.distinct i)]

theorem twoMax (i j : Fin n) (hne : i ≠ j)
    (h : ∀ k, (∀ l, k ∉ D.below l) ↔ k = i ∨ k = j) :
    Nat.card {x : D.Vertex // IsMax x} = 2 := by
  have e (x : D.Vertex) : IsMax x ↔ x.idx = i ∨ x.idx = j := (D.max_iff _).trans (h x.idx)
  refine Nat.card_eq_two_iff.mpr
    ⟨⟨D.enum i, (e _).mpr (.inl rfl)⟩, ⟨D.enum j, (e _).mpr (.inr rfl)⟩,
      fun h ↦ hne (congrArg (Vertex.idx ∘ Subtype.val) h), Set.eq_univ_of_forall ?_⟩
  rintro ⟨⟨k⟩, hk⟩
  rcases (e _).mp hk with he | he
  · change k = i at he
    subst k
    exact .inl rfl
  · change k = j at he
    subst k
    exact .inr rfl

end SmallOrder

end TerminalGeometry

end SmallOrder

section Fixed

/-!
# The fixed diagrams

The names follow Sections 4–6. Indices start at zero. Each row of `children`
gives the immediate specializations of the vertex with that index.
All the order and reduction certificates are checked by reduction in Lean.
-/

namespace TerminalGeometry.Fixed

set_option maxHeartbeats 2000000

/-- F6. -/
def f6 : SmallOrder 5 where
  name := !["z(z-1)", "z²", "z", "1", "0"]
  below := ![[1, 2, 3, 4], [3, 4], [3, 4], [4], []]
  children := ![[1, 2], [3], [3], [4], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f6_covers : coverCount f6.Vertex = 5 := by
  rw [f6.covers]
  decide

theorem f6_bottom : ∀ x, f6.enum 4 ≤ x := f6.isBottom _ (by decide)

theorem f6_top : ∀ x, x ≤ f6.enum 0 := f6.isTop _ (by decide)

/-- F7. -/
def f7short : SmallOrder 13 where
  name := !["O*", "C*", "R*", "O+", "C+", "R+", "O0", "D*", "C0", "R0", "Dw", "Dv", "D0"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [4, 7, 8, 10, 11, 12],
      [5, 7, 9, 10, 11, 12], [4, 5, 6, 8, 9, 10, 11, 12], [8, 10, 11, 12],
      [9, 10, 11, 12], [8, 9, 10, 11, 12], [10, 11, 12], [11, 12], [11, 12],
      [11, 12], [12], []]
  children := ![[1, 2, 3], [4, 7], [5, 7], [4, 5, 6], [8, 10], [9, 10], [8, 9, 10], [10], [11],
      [11], [11], [12], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f7short_covers : coverCount f7short.Vertex = 22 := by
  rw [f7short.covers]
  decide

theorem f7short_bottom : ∀ x, f7short.enum 12 ≤ x := f7short.isBottom _ (by decide)

theorem f7short_top : ∀ x, x ≤ f7short.enum 0 := f7short.isTop _ (by decide)

/-- F7. -/
def f7long : SmallOrder 14 where
  name := !["O*", "C*", "R*", "O+", "C+", "R+", "O0", "D*", "C0", "R0", "Dw", "D'", "Dv",
      "D0"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [4, 7, 8, 10, 11, 12, 13],
      [5, 7, 9, 10, 11, 12, 13], [4, 5, 6, 8, 9, 10, 12, 13], [8, 10, 12, 13],
      [9, 10, 12, 13], [8, 9, 10, 12, 13], [10, 11, 12, 13], [12, 13], [12, 13],
      [12, 13], [12, 13], [13], []]
  children := ![[1, 2, 3], [4, 7], [5, 7], [4, 5, 6], [8, 10], [9, 10], [8, 9, 10], [10, 11],
      [12], [12], [12], [12], [13], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f7long_covers : coverCount f7long.Vertex = 24 := by
  rw [f7long.covers]
  decide

theorem f7long_bottom : ∀ x, f7long.enum 13 ≤ x := f7long.isBottom _ (by decide)

theorem f7long_top : ∀ x, x ≤ f7long.enum 0 := f7long.isTop _ (by decide)

/-- F8. -/
def f8_1 : SmallOrder 3 where
  name := !["S", "D4", "T4"]
  below := ![[1, 2], [2], []]
  children := ![[1], [2], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f8_1_covers : coverCount f8_1.Vertex = 2 := by
  rw [f8_1.covers]
  decide

theorem f8_1_bottom : ∀ x, f8_1.enum 2 ≤ x := f8_1.isBottom _ (by decide)

theorem f8_1_top : ∀ x, x ≤ f8_1.enum 0 := f8_1.isTop _ (by decide)

/-- F8. -/
def f8_2 : SmallOrder 6 where
  name := !["S", "D4", "D5", "T4", "T5", "T6"]
  below := ![[1, 2, 3, 4, 5], [2, 3, 4, 5], [4, 5], [4, 5], [5], []]
  children := ![[1], [2, 3], [4], [4], [5], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f8_2_covers : coverCount f8_2.Vertex = 6 := by
  rw [f8_2.covers]
  decide

theorem f8_2_bottom : ∀ x, f8_2.enum 5 ≤ x := f8_2.isBottom _ (by decide)

theorem f8_2_top : ∀ x, x ≤ f8_2.enum 0 := f8_2.isTop _ (by decide)

/-- F8. -/
def f8_3 : SmallOrder 9 where
  name := !["S", "D4", "D5", "T4", "D6", "T5", "T6", "T7", "T8"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8], [4, 5, 6, 7, 8], [5, 6, 7, 8],
      [6, 7, 8], [6, 7, 8], [7, 8], [8], []]
  children := ![[1], [2, 3], [4, 5], [5], [6], [6], [7], [8], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f8_3_covers : coverCount f8_3.Vertex = 10 := by
  rw [f8_3.covers]
  decide

theorem f8_3_bottom : ∀ x, f8_3.enum 8 ≤ x := f8_3.isBottom _ (by decide)

theorem f8_3_top : ∀ x, x ≤ f8_3.enum 0 := f8_3.isTop _ (by decide)

/-- F9 with no final ones, also F11a. -/
def pencils : SmallOrder 8 where
  name := !["O1", "O2", "O3", "O4", "O5", "O7", "O6", "O8"]
  below := ![[1, 2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7], [4, 6, 7], [4, 5, 6, 7], [6, 7], [7],
      [7], []]
  children := ![[1], [2, 3], [4], [4, 5], [6], [7], [7], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem pencils_covers : coverCount pencils.Vertex = 9 := by
  rw [pencils.covers]
  decide

theorem pencils_bottom : ∀ x, pencils.enum 7 ≤ x := pencils.isBottom _ (by decide)

theorem pencils_top : ∀ x, x ≤ pencils.enum 0 := pencils.isTop _ (by decide)

/-- F9. -/
def f9tail : SmallOrder 18 where
  name := !["R2", "S1", "R1", "A2", "D1", "S0", "R0", "A1", "B2", "D0", "A0", "Cg", "B1",
      "Ch", "B0", "Ct", "Ca", "C0"]
  below := ![[2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17],
      [4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17],
      [6, 7, 10, 11, 12, 13, 14, 15, 16, 17],
      [7, 8, 10, 11, 12, 13, 14, 15, 16, 17], [9, 11, 13, 15, 16, 17],
      [9, 12, 14, 15, 16, 17], [10, 11, 13, 14, 15, 16, 17],
      [10, 11, 12, 13, 14, 15, 16, 17], [11, 12, 13, 14, 15, 16, 17], [15, 16, 17],
      [13, 14, 16, 17], [13, 15, 16, 17], [14, 15, 16, 17], [16, 17], [16, 17],
      [16, 17], [17], []]
  children := ![[2, 3], [4, 5, 8], [6, 7], [7, 8], [9, 11], [9, 12], [10, 11], [10, 11, 12],
      [11, 12], [15], [13, 14], [13, 15], [14, 15], [16], [16], [16], [17], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f9tail_covers : coverCount f9tail.Vertex = 31 := by
  rw [f9tail.covers]
  decide

theorem f9tail_bottom : ∀ x, f9tail.enum 17 ≤ x := f9tail.isBottom _ (by decide)

theorem f9tail_maxima : Nat.card {x : f9tail.Vertex // IsMax x} = 2 :=
  f9tail.twoMax 0 1 (by decide) (by decide)

/-- F10, an ordinary layer. -/
def body : SmallOrder 6 where
  name := !["22", "21", "20", "11", "10", "00"]
  below := ![[1, 2, 3, 4, 5], [2, 3, 4, 5], [4, 5], [4, 5], [5], []]
  children := ![[1], [2, 3], [4], [4], [5], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem body_covers : coverCount body.Vertex = 6 := by
  rw [body.covers]
  decide

theorem body_bottom : ∀ x, body.enum 5 ≤ x := body.isBottom _ (by decide)

theorem body_top : ∀ x, x ≤ body.enum 0 := body.isTop _ (by decide)

/-- F10, the last layer. -/
def terminal : SmallOrder 10 where
  name := !["22+", "21", "22-", "20+", "11", "10+", "20-", "00+", "10-", "00-"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 4, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 9],
      [5, 6, 7, 8, 9], [5, 7, 8, 9], [7, 8, 9], [8, 9], [9], [9], []]
  children := ![[1, 2], [3, 4], [3], [5, 6], [5], [7, 8], [8], [9], [9], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem terminal_covers : coverCount terminal.Vertex = 13 := by
  rw [terminal.covers]
  decide

theorem terminal_bottom : ∀ x, terminal.enum 9 ≤ x := terminal.isBottom _ (by decide)

theorem terminal_top : ∀ x, x ≤ terminal.enum 0 := terminal.isTop _ (by decide)

/-- F12. -/
def f12 : SmallOrder 10 where
  name := !["S1", "S0", "D1", "D0", "T2", "T1", "T0", "O2", "O1", "O0"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 4, 5, 6, 7, 8, 9], [3, 4, 5, 6, 7, 8, 9],
      [5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [6, 7, 8, 9], [8, 9], [8, 9], [9], []]
  children := ![[1, 2], [3, 4], [3, 4], [5], [5], [6, 7], [8], [8], [9], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f12_covers : coverCount f12.Vertex = 13 := by
  rw [f12.covers]
  decide

theorem f12_bottom : ∀ x, f12.enum 9 ≤ x := f12.isBottom _ (by decide)

theorem f12_top : ∀ x, x ≤ f12.enum 0 := f12.isTop _ (by decide)

end TerminalGeometry.Fixed

end Fixed

section PencilArcs

/-! Each cover can be made by adding one monomial to one of the two conics. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace TerminalGeometry.Pencils

def path (Q : Pair) (first : Bool) (i j : Fin 3) (t : ℂ) (v : V) : W :=
  let w := t*(coords.symm v i*coords.symm v j)
  if first then ((Q v).1+w,(Q v).2) else ((Q v).1,(Q v).2+w)

theorem xyz (x y z : ℂ) :
    (coords.symm (x,y,z) 0,coords.symm (x,y,z) 1,coords.symm (x,y,z) 2) = (x,y,z) :=
  coords.apply_symm_apply _

theorem path_formula (Q : Pair) (first : Bool) (i j : Fin 3) (t x y z : ℂ) :
    path Q first i j t (x,y,z) =
      let w := t*(![x,y,z] i*![x,y,z] j)
      if first then ((Q (x,y,z)).1+w,(Q (x,y,z)).2)
      else ((Q (x,y,z)).1,(Q (x,y,z)).2+w) := by
  have he : coords.symm (x,y,z) = ![x,y,z] := by
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    funext a
    fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simp only [path,he]

theorem four_five {t : ℂ} (ht : t ≠ 0) :
    EquivPair (path (shape 4) true 0 1 t) (shape 3) := by
  have h : EquivPair (path (shape 4) true 0 1 t) (splitPair (t⁻¹^2) (t⁻¹^2) 0
      (-2*t⁻¹^2) 1 0) := by
    apply EquivPair.of_move (shear (inv_ne_zero ht) one_ne_zero (-t⁻¹) 0) gl_id
    intro x y z
    rw [path_formula]
    simp [shape,splitPair,Prod.ext_iff,mul_add,ht]
    constructor <;> field_simp <;> ring
  apply h.trans
  have hh := single_cross (t⁻¹^2) (t⁻¹^2) (-2*t⁻¹^2) one_ne_zero
  have hn : t⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  rw [if_neg hn] at hh
  exact hh

theorem step (i j : Fin 8) (h : j ∈ Fixed.pencils.children i) :
    ∃ (first : Bool) (p q : Fin 3), ∀ t : ℂ, t ≠ 0 →
      EquivPair (path (shape j) first p q t) (shape i) := by
  have hc : ∀ p q, q ∈ Fixed.pencils.children p →
      p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨
      p = 2 ∧ q = 4 ∨ p = 3 ∧ q = 4 ∨ p = 3 ∧ q = 5 ∨
      p = 4 ∧ q = 6 ∨ p = 5 ∧ q = 7 ∨ p = 6 ∧ q = 7 := by decide
  rcases hc i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨false,1,1,fun t ht ↦ ?_⟩
    have hh := diagonal 1 t 1 0 one_ne_zero
    rw [if_neg one_ne_zero,if_neg ht] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,0,0,fun t ht ↦ ?_⟩
    have hh := diagonal t 0 1 0 one_ne_zero
    rw [if_neg ht,if_pos rfl] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,1,2,fun t ht ↦ ?_⟩
    convert cross 0 1 0 one_ne_zero ht using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,2,2,fun t ht ↦ ?_⟩
    convert double_regular 0 0 1 one_ne_zero ht using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,dbl];ring
  · exact ⟨true,0,1,fun _ ht ↦ four_five ht⟩
  · refine ⟨false,1,1,fun t ht ↦ ?_⟩
    have hh := single_cross 0 t 0 one_ne_zero
    rw [if_neg ht] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,0,2,fun t ht ↦ ?_⟩
    have hh := double_rank_one 0 0 t one_ne_zero
    rw [if_neg ht] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,dbl];ring
  · refine ⟨true,0,2,fun t ht ↦ ?_⟩
    have hh := single_cross 1 0 0 ht
    rw [if_pos rfl] at hh
    apply EquivPair.trans _ hh
    apply EquivPair.of_move gl_id exchange
    intro x y z
    simp only [id,path_formula]
    simp [shape,splitPair];ring
  refine ⟨false,1,1,fun t ht ↦ ?_⟩
  have hh := double_rank_one 0 1 0 ht
  rw [if_pos rfl] at hh
  convert hh using 1
  funext ⟨x,y,z⟩;rw [path_formula];simp [shape,dbl];ring

end TerminalGeometry.Pencils

end

end PencilArcs

section PencilForms

/-! Two ways a pencil can occur in a cube-zero algebra. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module TerminalGeometry.SymSq
namespace TerminalGeometry.Pencils

abbrev T := Space 3
abbrev two := LinearEquiv.finTwoArrow ℂ ℂ

def Forms (u v : T) (P : Pair) : Prop :=
  ∀ w, P w = (quad 3 u (coords.symm w), quad 3 v (coords.symm w))

def Outputs (A : Projection 3 2) (P : Pair) : Prop :=
  ∀ w, two (A (mul 3 (coords.symm w) (coords.symm w))) = P w

def Relations (A : Projection 3 4) (P : Pair) : Prop :=
  ∃ u v : T, LinearMap.ker A = Submodule.span ℂ {u,v} ∧ Forms u v P

variable {P Q : Pair} {u v : T}

theorem forms_shape (i : Fin 8) : ∃ u v, Forms u v (shape i) := by
  let xx := basis 3 s(0,0)
  let yy := basis 3 s(1,1)
  let zz := basis 3 s(2,2)
  let xy := basis 3 s(0,1)
  let xz := basis 3 s(0,2)
  fin_cases i
  case' «0» => refine ⟨xy,xx+yy+zz,?_⟩
  case' «1» => refine ⟨xy,xx+zz,?_⟩
  case' «2» => refine ⟨xy,zz,?_⟩
  case' «3» => refine ⟨xy,yy+xz,?_⟩
  case' «4» => refine ⟨xx,yy+xz,?_⟩
  case' «5» => refine ⟨xy,xz,?_⟩
  case' «6» => refine ⟨xx,yy,?_⟩
  case' «7» => refine ⟨xx,xy,?_⟩
  all_goals
    rintro ⟨x,y,z⟩
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    simp [xx,yy,zz,xy,xz,shape,quad_basis,h.1,h.2.1,h.2.2,pow_two]

theorem Forms.toOutputs (h : Forms u v P) : ∃ A, Outputs A P := by
  refine ⟨two.symm.toLinearMap.comp ((SymSq.polar 3 u).prod (SymSq.polar 3 v)),fun w ↦ ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,h w]
  exact congrArg₂ Prod.mk (polar_square u _) (polar_square v _)

end TerminalGeometry.Pencils

end

end PencilForms

section PencilTests

/-! Intrinsic polynomial tests on a pencil of conics. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace TerminalGeometry.Pencils

def PolyFamily {m : ℕ} (F : Law m → Pair) :=
  ∀ v, PolyOn lawCoordinates (fun z ↦ (F z v).1) ∧ PolyOn lawCoordinates (fun z ↦ (F z v).2)

structure Test (p : Pair → ℂ) : Prop where
  poly : ∀ {m} {F : Law m → Pair}, PolyFamily F → PolyOn lawCoordinates (fun z ↦ p (F z))

namespace Test

variable {p q : Pair → ℂ}

theorem const (x : ℂ) : Test (fun _ ↦ x) := by constructor;intro m F _;exact PolyOn.const _ _

theorem fst (v : V) : Test (fun P ↦ (P v).1) := by constructor;intro m F h;exact (h v).1

theorem snd (v : V) : Test (fun P ↦ (P v).2) := by constructor;intro m F h;exact (h v).2

theorem add (hp : Test p) (hq : Test q) : Test (fun P ↦ p P + q P) := by
  constructor
  intro m F h
  exact (hp.poly h).add (hq.poly h)

theorem sub (hp : Test p) (hq : Test q) : Test (fun P ↦ p P - q P) := by
  constructor
  intro m F h
  exact (hp.poly h).sub (hq.poly h)

theorem mul (hp : Test p) (hq : Test q) : Test (fun P ↦ p P * q P) := by
  constructor
  intro m F h
  exact (hp.poly h).mul (hq.poly h)

theorem pow (hp : Test p) (n : ℕ) : Test (fun P ↦ (p P)^n) := by
  constructor
  intro m F h
  exact (hp.poly h).pow n

end Test

def Approaches (P Q : Pair) := ∀ p : Pair → ℂ, Test p → (∀ R, Weak P R → p R = 0) → p Q = 0

structure Separates (p : Pair → ℂ) (S T : List (Fin 8)) : Prop where
  poly : Test p
  vanish : ∀ i ∈ S, ∀ R, Weak (shape i) R → p R = 0
  nonzero : ∀ j ∈ T, p (shape j) ≠ 0

theorem Separates.exclude {p : Pair → ℂ} {S T} (h : Separates p S T)
    {i j} (hd : Approaches (shape i) (shape j)) : i ∈ S → j ∉ T :=
  fun hi hj ↦ h.nonzero _ hj (hd p h.poly (h.vanish _ hi))

def form (a b : ℂ) (x : V) (P : Pair) := a*(P x).1+b*(P x).2
def polar (a b : ℂ) (x y : V) (P : Pair) :=
  form a b (x+y) P - form a b x P - form a b y P

theorem form_poly (a b : ℂ) (x : V) : Test (form a b x) :=
  ((Test.const a).mul (Test.fst x)).add ((Test.const b).mul (Test.snd x))

theorem polar_poly (a b : ℂ) (x y : V) : Test (polar a b x y) :=
  ((form_poly a b (x+y)).sub (form_poly a b x)).sub (form_poly a b y)

def X : V := (1,0,0)
def Y : V := (0,1,0)
def Z : V := (0,0,1)

theorem out (h : W →ₗ[ℂ] W) (v : W) :
    h v = (v.1*(h (1,0)).1 + v.2*(h (0,1)).1, v.1*(h (1,0)).2 + v.2*(h (0,1)).2) :=
  expand_out h v

end TerminalGeometry.Pencils

end

end PencilTests

section PencilDet

/-! The binary determinant cubic of a pencil and its multiple roots. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module Matrix
namespace TerminalGeometry.Pencils

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def columns (x : Fin 3 → V) : Mat :=
  Matrix.of fun i j ↦ ![(x j).1,(x j).2.1,(x j).2.2] i

def gram (a b : ℂ) (P : Pair) : Mat :=
  Matrix.of fun i j ↦ polar a b (![X,Y,Z] i) (![X,Y,Z] j) P

def detAt (a b : ℂ) (P : Pair) := (gram a b P).det

theorem det_poly (a b : ℂ) : Test (detAt a b) := by
  constructor
  intro m F h
  exact PolyOn.det (M := fun z ↦ gram a b (F z))
    fun i j ↦ (polar_poly a b (![X,Y,Z] i) (![X,Y,Z] j)).poly h

private theorem gram_eq (i : Fin 8) (a b : ℂ) (x : Fin 3 → V) :
    Matrix.of (fun j k ↦ polar a b (x j) (x k) (shape i)) =
      (columns x)ᵀ * gram a b (shape i) * columns x := by
  apply Matrix.ext
  intro j k
  fin_cases i <;> simp [columns,Matrix.mul_apply,Fin.sum_univ_three,gram,polar,form,
    X,Y,Z,shape,Prod.mk_add_mk] <;> ring

theorem det_weak (i : Fin 8) {R : Pair} (h : Weak (shape i) R) :
    ∃ p q r s l : ℂ, ∀ a b, detAt a b R =
      l * detAt (a*p+b*q) (a*r+b*s) (shape i) := by
  obtain ⟨g,k,h⟩ := h
  let x := fun j : Fin 3 ↦ g (![X,Y,Z] j)
  refine ⟨(k (1,0)).1,(k (1,0)).2,(k (0,1)).1,(k (0,1)).2,(columns x).det^2,?_⟩
  intro a b
  let A := a*(k (1,0)).1+b*(k (1,0)).2
  let B := a*(k (0,1)).1+b*(k (0,1)).2
  have he (v) : form a b v R = form A B (g v) (shape i) := by
    rw [form,h,out]
    unfold form A B
    ring
  have hm : gram a b R = (columns x)ᵀ * gram A B (shape i) * columns x := by
    rw [← gram_eq]
    apply Matrix.ext
    intro j k'
    simp only [gram,Matrix.of_apply,polar,he,map_add,x]
  change (gram a b R).det = _ * (gram A B (shape i)).det
  rw [hm,det_mul,det_mul,det_transpose]
  ring

theorem det_shape (i : Fin 8) (a b : ℂ) :
    detAt a b (shape i) = if i = 0 then 2*b*(4*b^2-a^2)
      else if i = 1 ∨ i = 2 then -2*b*a^2 else if i = 3 ∨ i = 4 then -2*b^3 else 0 := by
  have hx : ![X,Y,Z] 2 = Z := rfl
  fin_cases i <;> simp only [detAt,Matrix.det_fin_three,gram,Matrix.of_apply,hx] <;>
    norm_num [polar,form,shape,X,Y,Z,Fin.ext_iff,Fin.val_ofNat] <;> ring

/-- The following four entries are twice the coefficients of the binary cubic. -/
def a3 (P : Pair) := 2*detAt 1 0 P
def b3 (P : Pair) := detAt 1 1 P - detAt 1 (-1) P - 2*detAt 0 1 P
def c3 (P : Pair) := detAt 1 1 P + detAt 1 (-1) P - 2*detAt 1 0 P
def d3 (P : Pair) := 2*detAt 0 1 P

theorem a3_poly : Test a3 := (Test.const _).mul (det_poly _ _)
theorem b3_poly : Test b3 := ((det_poly 1 1).sub (det_poly 1 (-1))).sub
  ((Test.const 2).mul (det_poly 0 1))
theorem c3_poly : Test c3 := ((det_poly 1 1).add (det_poly 1 (-1))).sub
  ((Test.const 2).mul (det_poly 1 0))
theorem d3_poly : Test d3 := (Test.const _).mul (det_poly _ _)

def disc (P : Pair) := b3 P ^ 2 * c3 P ^ 2 - 4*a3 P*c3 P ^ 3 - 4*b3 P ^ 3*d3 P -
  27*a3 P ^ 2*d3 P ^ 2 + 18*a3 P*b3 P*c3 P*d3 P

def hess (P : Pair) := b3 P ^ 2 - 3*a3 P*c3 P

theorem disc_poly : Test disc :=
  (((((b3_poly.pow 2).mul (c3_poly.pow 2)).sub
    (((Test.const 4).mul a3_poly).mul (c3_poly.pow 3))).sub
    (((Test.const 4).mul (b3_poly.pow 3)).mul d3_poly)).sub
    (((Test.const 27).mul (a3_poly.pow 2)).mul (d3_poly.pow 2))).add
    (((((Test.const 18).mul a3_poly).mul b3_poly).mul c3_poly).mul d3_poly)

theorem hess_poly : Test hess :=
  (b3_poly.pow 2).sub (((Test.const 3).mul a3_poly).mul c3_poly)


theorem multiple {i : Fin 8} (hi : i ≠ 0) {R : Pair} (h : Weak (shape i) R) :
    ∃ p q r s : ℂ, ∀ a b, detAt a b R = (a*p+b*q)^2*(a*r+b*s) := by
  obtain ⟨p,q,r,s,l,h⟩ := det_weak i h
  simp only [det_shape,if_neg hi] at h
  by_cases h1 : i = 1 ∨ i = 2
  · refine ⟨p,q,-2*l*r,-2*l*s,fun a b ↦ ?_⟩
    rw [h,if_pos h1]
    ring
  by_cases h2 : i = 3 ∨ i = 4
  · refine ⟨r,s,-2*l*r,-2*l*s,fun a b ↦ ?_⟩
    rw [h,if_neg h1,if_pos h2]
    ring
  exact ⟨0,0,0,0,fun a b ↦ by simp [h,h1,h2]⟩

theorem triple {i : Fin 8} (hi : 3 ≤ i.val) {R : Pair} (h : Weak (shape i) R) :
    ∃ r s l : ℂ, ∀ a b, detAt a b R = l*(a*r+b*s)^3 := by
  obtain ⟨p,q,r,s,l,h⟩ := det_weak i h
  simp only [det_shape,if_neg (show i ≠ 0 by omega),
    if_neg (show ¬(i = 1 ∨ i = 2) by omega)] at h
  by_cases h2 : i = 3 ∨ i = 4
  · refine ⟨r,s,-2*l,fun a b ↦ ?_⟩
    rw [h,if_pos h2]
    ring
  exact ⟨0,0,0,fun a b ↦ by simp [h,h2]⟩

theorem disc_test : Separates disc [1,2,3,4,5,6,7] [0] := by
  refine ⟨disc_poly,?_,?_⟩
  · intro i hi R hR
    have hi' : i ≠ 0 := by rintro rfl; revert hi; decide
    obtain ⟨p,q,r,s,h⟩ := multiple hi' hR
    have ha : a3 R = 2*p^2*r := by rw [a3,h];ring
    have hb : b3 R = 2*(p^2*s+2*p*q*r) := by simp only [b3,h];ring
    have hc : c3 R = 2*(2*p*q*s+q^2*r) := by simp only [c3,h];ring
    have hd : d3 R = 2*q^2*s := by rw [d3,h];ring
    rw [disc,ha,hb,hc,hd]
    ring
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  norm_num [disc,a3,b3,c3,d3,det_shape]

theorem hess_test : Separates hess [3,4,5,6,7] [1,2] := by
  refine ⟨hess_poly,?_,?_⟩
  · intro i hi R hR
    have ht : ∀ j : Fin 8, j ∈ [3,4,5,6,7] → 3 ≤ j.val := by decide
    obtain ⟨r,s,l,h⟩ := triple (ht i hi) hR
    simp only [hess,a3,b3,c3,h]
    ring
  intro j hj
  simp at hj
  rcases hj with rfl|rfl <;> norm_num [hess,a3,b3,c3,det_shape,Fin.ext_iff,Fin.val_ofNat]

theorem singular_test : Separates (detAt 1 1) [5,6,7] [3,4] := by
  refine ⟨det_poly _ _,?_,?_⟩
  · intro i hi R hR
    have ht : ∀ j : Fin 8, j ∈ [5,6,7] → 5 ≤ j.val := by decide
    have hh := ht i hi
    obtain ⟨p,q,r,s,l,h⟩ := det_weak i hR
    rw [h,det_shape,if_neg (by omega),if_neg (by omega),if_neg (by omega),mul_zero]
  intro j hj
  simp at hj
  rcases hj with rfl|rfl <;> norm_num [det_shape,Fin.ext_iff,Fin.val_ofNat]

end TerminalGeometry.Pencils

end

end PencilDet

section PencilIncidence

/-!
# Two incidence tests for pencils

Three discriminants on fixed planes give a 3 × 3 coefficient matrix.
If some member of the pencil is a square, the matrix kills an element
of the Veronese conic. A common factor is tested by a binary resultant.
-/

noncomputable section
open HilbertModality HilbertModality.Conics Matrix
namespace TerminalGeometry.Pencils

def polar₁ (x y : V) (P : Pair) := (P (x+y)).1-(P x).1-(P y).1
def polar₂ (x y : V) (P : Pair) := (P (x+y)).2-(P x).2-(P y).2

theorem pol₁ (x y : V) : Test (polar₁ x y) :=
  ((Test.fst (x+y)).sub (Test.fst x)).sub (Test.fst y)
theorem pol₂ (x y : V) : Test (polar₂ x y) :=
  ((Test.snd (x+y)).sub (Test.snd x)).sub (Test.snd y)

def minor (x y : V) (P : Pair) : Vec 3 :=
  ![4*(P x).1*(P y).1 - (polar₁ x y P)^2,
    4*((P x).1*(P y).2+(P x).2*(P y).1)-2*polar₁ x y P*polar₂ x y P,
    4*(P x).2*(P y).2 - (polar₂ x y P)^2]

theorem minor_poly (x y : V) (i : Fin 3) : Test (fun P ↦ minor x y P i) := by
  fin_cases i
  · exact (((Test.const 4).mul (Test.fst x)).mul (Test.fst y)).sub ((pol₁ x y).pow 2)
  · exact ((Test.const 4).mul (((Test.fst x).mul (Test.snd y)).add
      ((Test.snd x).mul (Test.fst y)))).sub (((Test.const 2).mul (pol₁ x y)).mul (pol₂ x y))
  exact (((Test.const 4).mul (Test.snd x)).mul (Test.snd y)).sub ((pol₂ x y).pow 2)

def planes : Fin 3 → V × V := ![(X,Y),(X,Z),(X+Y,X+Z)]

def minors (P : Pair) := Matrix.of fun i ↦ minor (planes i).1 (planes i).2 P

def squareTest (P : Pair) := (minors P).det

theorem square_poly : Test squareTest := by
  constructor
  intro m F h
  exact PolyOn.det (M := fun z ↦ minors (F z))
    fun i j ↦ (minor_poly (planes i).1 (planes i).2 j).poly h

theorem eval_minor (P : Pair) (x y : V) (a b : ℂ) :
    minor x y P ⬝ᵥ ![a^2,a*b,b^2] =
      4*form a b x P*form a b y P - (polar a b x y P)^2 := by
  simp [dotProduct,Fin.sum_univ_three,minor,polar,form,polar₁,polar₂]
  ring

theorem square_vanish (P : Pair) {a b c : ℂ} (hn : a ≠ 0 ∨ b ≠ 0) (l : V →ₗ[ℂ] ℂ)
    (h : ∀ x, form a b x P = c*(l x)^2) : squareTest P = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨![a^2,a*b,b^2],?_,?_⟩
  · intro he
    rcases hn with ha|hb
    · exact pow_ne_zero 2 ha (congrFun he 0)
    exact pow_ne_zero 2 hb (congrFun he 2)
  funext i
  change minor (planes i).1 (planes i).2 P ⬝ᵥ ![a^2,a*b,b^2] = 0
  rw [eval_minor,polar,h,h,h,map_add]
  ring

theorem orthogonal (x y : ℂ) : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a*x+b*y = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨1,0,.inl one_ne_zero,by simp [h.1]⟩
  exact ⟨-y,x,by simp; tauto,by ring⟩

theorem weak_square {P R : Pair} (l : V →ₗ[ℂ] ℂ)
    (hs : (∀ v, (P v).1 = l v ^ 2) ∨ (∀ v, (P v).2 = l v ^ 2))
    (h : Weak P R) : squareTest R = 0 := by
  obtain ⟨g,k,h⟩ := h
  rcases hs with hx|hx
  · obtain ⟨a,b,hn,he⟩ := orthogonal (k (0,1)).1 (k (0,1)).2
    refine square_vanish R (c := a*(k (1,0)).1+b*(k (1,0)).2) hn (l.comp g) ?_
    intro v
    rw [form,h,out,hx,LinearMap.comp_apply]
    linear_combination (P (g v)).2*he
  obtain ⟨a,b,hn,he⟩ := orthogonal (k (1,0)).1 (k (1,0)).2
  refine square_vanish R (c := a*(k (0,1)).1+b*(k (0,1)).2) hn (l.comp g) ?_
  intro v
  rw [form,h,out,hx,LinearMap.comp_apply]
  linear_combination (P (g v)).1*he

theorem square_test : Separates squareTest [2,4,6,7] [0,1,3,5] := by
  refine ⟨square_poly,?_,?_⟩
  · intro i hi R h
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact weak_square ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ W))
        (.inr fun _ ↦ rfl) h
    all_goals exact weak_square (LinearMap.fst ℂ ℂ W) (.inl fun _ ↦ rfl) h
  intro j hj
  have hp : planes 2 = (X+Y,X+Z) := rfl
  have hm (P x y) : minor x y P 2 = 4*(P x).2*(P y).2-(polar₂ x y P)^2 := rfl
  simp at hj
  rcases hj with rfl|rfl|rfl|rfl <;>
    simp only [squareTest,Matrix.det_fin_three,minors,Matrix.of_apply,hp,hm] <;>
    norm_num [planes,minor,X,Y,Z,polar₁,polar₂,shape]

def resultant (P : Pair) :=
  ((P X).1*(P Y).2-(P X).2*(P Y).1)^2 -
    ((P X).1*polar₂ X Y P-(P X).2*polar₁ X Y P)*
      (polar₁ X Y P*(P Y).2-polar₂ X Y P*(P Y).1)

theorem resultant_poly : Test resultant :=
  ((((Test.fst X).mul (Test.snd Y)).sub ((Test.snd X).mul (Test.fst Y))).pow 2).sub
    ((((Test.fst X).mul (pol₂ X Y)).sub ((Test.snd X).mul (pol₁ X Y))).mul
      (((pol₁ X Y).mul (Test.snd Y)).sub ((pol₂ X Y).mul (Test.fst Y))))

theorem common_factor {P R : Pair} (f : V →ₗ[ℂ] W) (hp : ∀ x, P x = x.1 • f x)
    (h : Weak P R) : resultant R = 0 := by
  obtain ⟨g,k,h⟩ := h
  have he (x) : R x = (g x).1 • k (f (g x)) := by rw [h,hp,map_smul]
  have hf (a : ℂ) (w : W) : (a • w).1 = a*w.1 := rfl
  have hs (a : ℂ) (w : W) : (a • w).2 = a*w.2 := rfl
  simp only [resultant,polar₁,polar₂,he,map_add,hf,hs,Prod.fst_add,
    Prod.snd_add,smul_eq_mul]
  ring

theorem factor_test : Separates resultant [5,7] [6] := by
  refine ⟨resultant_poly,?_,?_⟩
  · intro i hi R h
    simp at hi
    rcases hi with rfl|rfl
    · exact common_factor (LinearMap.snd ℂ ℂ W) (fun _ ↦ rfl) h
    refine common_factor ((LinearMap.fst ℂ ℂ W).prod
      ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ W))) ?_ h
    rintro ⟨x,y,z⟩
    simp [shape,pow_two]
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  norm_num [resultant,X,Y,polar₁,polar₂,shape]

end TerminalGeometry.Pencils

end

end PencilIncidence

section PencilOrder

/-! The five closed conditions exclude precisely the missing comparisons. -/
namespace TerminalGeometry.Pencils

set_option synthInstance.maxSize 512 in
private theorem compare_all :
    ∀ i j : Fin 8,
      (i ∈ [1,2,3,4,5,6,7] → j ∉ [0]) →
      (i ∈ [3,4,5,6,7] → j ∉ [1,2]) →
      (i ∈ [5,6,7] → j ∉ [3,4]) →
      (i ∈ [2,4,6,7] → j ∉ [0,1,3,5]) →
      (i ∈ [5,7] → j ∉ [6]) →
      j = i ∨ j ∈ Fixed.pencils.below i := by decide

theorem necessary (i j : Fin 8) (h : Approaches (shape i) (shape j)) :
    j = i ∨ j ∈ Fixed.pencils.below i :=
  compare_all i j (disc_test.exclude h) (hess_test.exclude h) (singular_test.exclude h)
    (square_test.exclude h) (factor_test.exclude h)

end TerminalGeometry.Pencils

end PencilOrder

section Glue

/-!
# Joining two consecutive layers

Each vertex x of the first layer has one edge to f(x) in the second.
Strict monotonicity makes every such edge a cover, even if two incomparable
vertices have the same image. The layers themselves may be arbitrary posets.
-/

namespace TerminalGeometry

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

structure Link (P Q : Type) [PartialOrder P] [PartialOrder Q] where
  send : P → Q
  strict : StrictMono send

inductive Glue (f : Link P Q)
  | upper : P → Glue f
  | lower : Q → Glue f

namespace Glue

variable {f : Link P Q} {x y : P} {u v : Q}

def asSum (f : Link P Q) : Glue f ≃ P ⊕ Q where
  toFun
    | upper x => .inl x
    | lower u => .inr u
  invFun
    | .inl x => upper x
    | .inr u => lower u
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance (f : Link P Q) [Finite P] [Finite Q] : Finite (Glue f) :=
  Finite.of_equiv _ (asSum f).symm

theorem vertices (f : Link P Q) [Finite P] [Finite Q] :
    Nat.card (Glue f) = Nat.card P + Nat.card Q :=
  (Nat.card_congr (asSum f)).trans Nat.card_sum

def below : Glue f → Glue f → Prop
  | upper x, upper y => x ≤ y
  | lower u, lower v => u ≤ v
  | lower u, upper x => u ≤ f.send x
  | upper _, lower _ => False

instance : PartialOrder (Glue f) where
  le := below
  le_refl a := by cases a <;> exact le_rfl
  le_trans := by
    rintro (_|_) (_|_) (_|_) h k <;> simp only [below] at * <;> try contradiction
    · exact h.trans k
    · exact h.trans (f.strict.monotone k)
    · exact h.trans k
    · exact h.trans k
  le_antisymm := by
    rintro (_|_) (_|_) h k <;> simp only [below] at * <;> try contradiction
    · exact congrArg upper (le_antisymm h k)
    · exact congrArg lower (le_antisymm h k)

@[simp] theorem upper_le : (upper x : Glue f) ≤ upper y ↔ x ≤ y := Iff.rfl

@[simp] theorem lower_le : (lower u : Glue f) ≤ lower v ↔ u ≤ v := Iff.rfl

@[simp] theorem cross_le : (lower u : Glue f) ≤ upper x ↔ u ≤ f.send x := Iff.rfl

@[simp] theorem not_back : ¬ (upper x : Glue f) ≤ lower u := id

@[simp] theorem upper_lt : (upper x : Glue f) < upper y ↔ x < y := by
  simp only [lt_iff_le_not_ge, upper_le]

@[simp] theorem lower_lt : (lower u : Glue f) < lower v ↔ u < v := by
  simp only [lt_iff_le_not_ge, lower_le]

@[simp] theorem cross_lt : (lower u : Glue f) < upper x ↔ u ≤ f.send x := by
  simp only [lt_iff_le_not_ge, cross_le, not_back, not_false_eq_true, and_true]

theorem upper_cov : (upper x : Glue f) ⋖ upper y ↔ x ⋖ y := by
  constructor
  · intro h
    exact ⟨upper_lt.mp h.lt, fun z hz hz' ↦ h.2 (upper_lt.mpr hz) (upper_lt.mpr hz')⟩
  intro h
  refine ⟨upper_lt.mpr h.lt, ?_⟩
  rintro (z|w) hz hz'
  · exact h.2 (upper_lt.mp hz) (upper_lt.mp hz')
  · exact not_back hz.le

theorem lower_cov : (lower u : Glue f) ⋖ lower v ↔ u ⋖ v := by
  constructor
  · intro h
    exact ⟨lower_lt.mp h.lt, fun z hz hz' ↦ h.2 (lower_lt.mpr hz) (lower_lt.mpr hz')⟩
  intro h
  refine ⟨lower_lt.mpr h.lt, ?_⟩
  rintro (z|w) hz hz'
  · exact not_back hz'.le
  · exact h.2 (lower_lt.mp hz) (lower_lt.mp hz')

theorem cross_cov : (lower u : Glue f) ⋖ upper x ↔ u = f.send x := by
  constructor
  · intro h
    exact (cross_lt.mp h.lt).eq_or_lt.resolve_right fun he ↦
      h.2 (lower_lt.mpr he) (cross_lt.mpr le_rfl)
  rintro rfl
  refine ⟨cross_lt.mpr le_rfl, ?_⟩
  rintro (y|v) h k
  · exact (f.strict (upper_lt.mp k)).not_ge (cross_lt.mp h)
  · exact (lower_lt.mp h).not_ge (cross_lt.mp k)

def partition (f : Link P Q) : Edges (Glue f) ≃ (Edges P ⊕ Edges Q) ⊕ P where
  toFun
    | ⟨(upper x, upper y), h⟩ => .inl (.inl ⟨(x, y), upper_cov.mp h⟩)
    | ⟨(lower u, lower v), h⟩ => .inl (.inr ⟨(u, v), lower_cov.mp h⟩)
    | ⟨(upper x, lower _), _⟩ => .inr x
    | ⟨(lower _, upper _), h⟩ => (not_back h.le).elim
  invFun
    | .inl (.inl ⟨(x, y), h⟩) => ⟨(upper x, upper y), upper_cov.mpr h⟩
    | .inl (.inr ⟨(u, v), h⟩) => ⟨(lower u, lower v), lower_cov.mpr h⟩
    | .inr x => ⟨(upper x, lower (f.send x)), cross_cov.mpr rfl⟩
  left_inv := by
    rintro ⟨⟨x|u, y|v⟩, h⟩
    · rfl
    · have he := cross_cov.mp h
      subst v
      rfl
    · exact (not_back h.le).elim
    · rfl
  right_inv := by rintro ((_|_)|_) <;> rfl

theorem covers (f : Link P Q) [Finite P] [Finite Q] :
    coverCount (Glue f) = coverCount P + coverCount Q + Nat.card P := by
  unfold coverCount
  rw [Nat.card_congr (partition f), Nat.card_sum, Nat.card_sum]

theorem bottom (f : Link P Q) (u : Q) (h : ∀ v, u ≤ v) : ∀ a : Glue f, lower u ≤ a := by
  rintro (x|v) <;> exact h _

theorem top (f : Link P Q) (x : P) (hx : ∀ y, y ≤ x) (h : ∀ v, v ≤ f.send x) :
    ∀ a : Glue f, a ≤ upper x := by
  rintro (y|v)
  · exact hx _
  · exact h _

end Glue

end TerminalGeometry

end Glue

section Stack

/-!
# Layered diagrams

A stack has a first layer and a distinguished top element in that layer.
The construction applies both to the unbounded binary diagrams of F4 and
to the layers indexed by p in F10.
-/

noncomputable section
namespace TerminalGeometry

structure Diagram where
  V : Type
  [order : PartialOrder V]
  [finite : Finite V]

attribute [instance] Diagram.order Diagram.finite

def Diagram.of (P : Type) [PartialOrder P] [Finite P] : Diagram := ⟨P⟩

/-- A stack whose first layer is indexed by P with top p. -/
structure Stack {P : Type} [PartialOrder P] (p : P) extends Diagram where
  first : Link P V
  top : IsTop (first.send p)
  bot : V
  bottom : IsBot bot

namespace Stack

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {p : P} {q : Q}

def prepend [Finite P] (S : Stack q) (f : Link P Q) (hp : IsTop p) (h : f.send p = q) :
    Stack p where
  V := Glue (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V)
  first := ⟨Glue.upper, fun _ _ h ↦ Glue.upper_lt.mpr h⟩
  top := Glue.top _ p hp (by
    change IsTop (S.first.send (f.send p))
    rw [h]
    exact S.top)
  bot := Glue.lower S.bot
  bottom := Glue.bottom _ _ S.bottom

theorem vertices [Finite P] (S : Stack q) (f : Link P Q) (hp : IsTop p) (h : f.send p = q) :
    Nat.card (S.prepend f hp h).V = Nat.card P + Nat.card S.V :=
  Glue.vertices (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V)

theorem covers [Finite P] (S : Stack q) (f : Link P Q) (hp : IsTop p) (h : f.send p = q) :
    coverCount (S.prepend f hp h).V = coverCount P + coverCount S.V + Nat.card P :=
  Glue.covers (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V)

def single (p : P) [Finite P] (hp : IsTop p) (b : P) (hb : IsBot b) : Stack p where
  V := P
  first := ⟨id, fun _ _ h ↦ h⟩
  top := hp
  bot := b
  bottom := hb

end Stack

namespace Binary

/-- In a row of width j+1 the displayed label k is j+1 minus the Fin index.
The specialization across rows keeps k unchanged. -/
def step (j : ℕ) : Link (Fin (j+1)) (Fin (j+2)) :=
  ⟨Fin.succ, fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h⟩

/-- The m+1 consecutive rows have widths j+1 through j+m+1. -/
def rows (j : ℕ) : (m : ℕ) → Stack (Fin.last j)
  | 0 => Stack.single (Fin.last j) Fin.le_last 0 Fin.zero_le
  | m+1 => (rows (j+1) m).prepend (step j) Fin.le_last (Fin.succ_last j)

theorem rows_vertices (j m : ℕ) :
    2 * Nat.card (rows j m).V = (m+1)*(2*(j+1)+m) := by
  induction m generalizing j with
  | zero =>
    change 2 * Nat.card (Fin (j+1)) = _
    simp
  | succ m ih =>
    rw [rows, Stack.vertices, Nat.card_fin]
    linear_combination ih (j+1)

theorem rows_covers (j m : ℕ) :
    coverCount (rows j m).V + (m+1) + (j+m+1) = 2 * Nat.card (rows j m).V := by
  induction m generalizing j with
  | zero =>
    change coverCount (Fin (j+1)) + _ + _ = 2 * Nat.card (Fin (j+1))
    rw [chain_coverCount, Nat.card_fin]
    omega
  | succ m ih =>
    rw [rows, Stack.covers, Stack.vertices, chain_coverCount, Nat.card_fin]
    have := ih (j+1)
    omega

/-- With a = t+1 copies of 2, a single final 1 gives two chains. -/
def ladder (t : ℕ) := rows t 1

theorem ladder_counts (t : ℕ) :
    Nat.card (ladder t).V = 2*(t+1)+1 ∧ coverCount (ladder t).V = 3*(t+1)-1 := by
  unfold ladder
  have hv := rows_vertices t 1
  have he := rows_covers t 1
  omega

/-- With a = t+1 copies of 2 and at least 2t final ones, use rows 1 through a. -/
def triangle (t : ℕ) := rows 1 t

theorem triangle_counts (t : ℕ) :
    Nat.card (triangle t).V = (t+1)*(t+4)/2 ∧
    coverCount (triangle t).V = (t+1)^2+(t+1)-1 := by
  unfold triangle
  have hv := rows_vertices 1 t
  have he := rows_covers 1 t
  have he' : coverCount (rows 1 t).V + 1 = (t+1)^2+(t+1) := by
    linear_combination he + hv
  rw [Nat.add_comm (2*(1+1)) t] at hv
  change 2 * Nat.card (rows 1 t).V = (t+1)*(t+4) at hv
  rw [← hv, ← he']
  omega

end Binary
end TerminalGeometry

end

end Stack

section Layers

/-!
# The F10 diagram

In each ordinary layer the labels are 22, 21, 20, 11, 10, 00.
At the transition into the last layer the four labels that split go
to their plus versions. See the table in Proposition 5.2.
-/

noncomputable section
namespace TerminalGeometry.Ternary

open Fixed

def lastIndex : Fin 6 → Fin 10 := ![0, 1, 3, 4, 5, 7]

def lastStep : Link body.Vertex terminal.Vertex where
  send x := terminal.enum (lastIndex x.idx)
  strict := by
    have hc : ∀ i j, i ∈ body.below j → lastIndex i ∈ terminal.below (lastIndex j) := by
      decide
    exact fun x y h ↦ (terminal.lt_iff _ _).mpr (hc _ _ ((body.lt_iff _ _).mp h))

def repeatStep : Link body.Vertex body.Vertex := ⟨id, fun _ _ h ↦ h⟩

def lastLayer : Stack (terminal.enum 0) :=
  Stack.single _ terminal_top _ terminal_bottom

/-- m additional ordinary layers before the last two layers, so k = m+3. -/
def layers : ℕ → Stack (body.enum 0)
  | 0 => lastLayer.prepend lastStep body_top rfl
  | m+1 => (layers m).prepend repeatStep body_top rfl

theorem counts (m : ℕ) :
    Nat.card (layers m).V = 6*(m+3)-2 ∧ coverCount (layers m).V = 12*(m+3)-11 := by
  induction m with
  | zero =>
    rw [layers, Stack.covers, Stack.vertices, body.vertices, body_covers]
    change 6 + Nat.card terminal.Vertex = _ ∧ 6 + coverCount terminal.Vertex + 6 = _
    rw [terminal.vertices, terminal_covers]
    decide
  | succ m ih =>
    rw [layers, Stack.covers, Stack.vertices, body.vertices, body_covers]
    omega

end TerminalGeometry.Ternary

end

end Layers

section Rows

/-!
# The table of Theorem 1.1

The index of a row is the Hilbert function itself. The cases refine
the companion's finite list where the diagram changes. In F4 we write
a = t+1. In F10 there are m+1 ordinary layers and k = m+3.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry

inductive Row : HF → Type where
  | field : Row [1]
  | f1 (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) : Row (fullSequence n e)
  | f2 (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) : Row ([1,n] ++ block 1 s)
  | f3 (n : ℕ) (hn : 3 ≤ n) : Row [1,n,(n+1).choose 2 - 1]
  | f4zero (t : ℕ) (ht : 1 ≤ t) : Row ([1,2] ++ block 2 t)
  | f4one (t : ℕ) (ht : 1 ≤ t) : Row ([1,2] ++ block 2 t ++ [1])
  | f4long (t s : ℕ) (ht : 1 ≤ t) (hs : 2*t ≤ s) : Row ([1,2] ++ block 2 t ++ block 1 s)
  | f5 (s : ℕ) (hs : 1 ≤ s) : Row ([1,2,3] ++ block 1 s)
  | f6 (s : ℕ) (hs : 2 ≤ s) : Row ([1,2,3,4] ++ block 1 s)
  | f7short : Row [1,2,3,2,1,1]
  | f7long (s : ℕ) (hs : 4 ≤ s) : Row ([1,2,3,2] ++ block 1 s)
  | f8a : Row [1,2,3,3]
  | f8b : Row [1,2,3,3,3]
  | f8c : Row [1,2,3,3,3,3]
  | f9zero : Row [1,3,2]
  | f9tail (s : ℕ) (hs : 1 ≤ s) : Row ([1,3,2] ++ block 1 s)
  | f10 (m : ℕ) (hm : (m+2) % 3 ≠ 1) : Row ([1,3] ++ block 2 (m+2))
  | f11a : Row [1,3,4]
  | f11b : Row [1,3,5,7]
  | f12 (s : ℕ) (hs : 2 ≤ s) : Row ([1,3,6] ++ block 1 s)

namespace Row

variable {H : HF}

theorem shape (r : Row H) : FiniteShape H := by
  cases r with
  | field => exact .field
  | f1 n e hn he => exact .f1 n e hn he
  | f2 n s hn hs => exact .f2 n s hn hs
  | f3 n hn => exact .f3 n hn
  | f4zero t ht => simpa [block] using FiniteShape.f4 t 0 ht (.inl rfl)
  | f4one t ht => exact .f4 t 1 ht (.inr (.inl rfl))
  | f4long t s ht hs => exact .f4 t s ht (.inr (.inr hs))
  | f5 s hs => exact .f5 s hs
  | f6 s hs => exact .f6 s hs
  | f7short => exact .f7 2 (.inl rfl)
  | f7long s hs => exact .f7 s (.inr hs)
  | f8a => exact .f8 1 le_rfl (by decide)
  | f8b => exact .f8 2 (by decide) (by decide)
  | f8c => exact .f8 3 (by decide) le_rfl
  | f9zero => exact .f9 0
  | f9tail s _ => exact .f9 s
  | f10 m hm => exact .f10 (m+2) (by omega) hm
  | f11a => exact .f11a
  | f11b => exact .f11b
  | f12 s hs => exact .f12 s hs

theorem complete : Nonempty (Row H) ↔ FiniteShape H := by
  refine ⟨fun ⟨r⟩ ↦ r.shape, ?_⟩
  intro h
  cases h with
  | field => exact ⟨.field⟩
  | f1 n e hn he => exact ⟨.f1 n e hn he⟩
  | f2 n s hn hs => exact ⟨.f2 n s hn hs⟩
  | f3 n hn => exact ⟨.f3 n hn⟩
  | f4 t s ht hs =>
    rcases hs with rfl | rfl | hs
    · simpa [block] using (show Nonempty (Row _) from ⟨f4zero t ht⟩)
    · exact ⟨.f4one t ht⟩
    · exact ⟨.f4long t s ht hs⟩
  | f5 s hs => exact ⟨.f5 s hs⟩
  | f6 s hs => exact ⟨.f6 s hs⟩
  | f7 s hs =>
    rcases hs with rfl | hs
    · exact ⟨.f7short⟩
    · exact ⟨.f7long s hs⟩
  | f8 u hl hu =>
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl
    · exact ⟨.f8a⟩
    · exact ⟨.f8b⟩
    · exact ⟨.f8c⟩
  | f9 s =>
    cases s
    · exact ⟨.f9zero⟩
    · exact ⟨.f9tail _ (by omega)⟩
  | f10 t ht hm =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact ⟨.f10 m hm⟩
  | f11a => exact ⟨.f11a⟩
  | f11b => exact ⟨.f11b⟩
  | f12 s hs => exact ⟨.f12 s hs⟩

def diagram : Row H → Diagram
  | .field | .f1 .. => .of (Fin 1)
  | .f2 n _ _ _ | .f3 n _ => .of (Fin n)
  | .f4zero t _ => .of (Fin (t+1))
  | .f4one t _ => (Binary.ladder t).toDiagram
  | .f4long t _ _ _ => (Binary.triangle t).toDiagram
  | .f5 .. => .of (Fin 3)
  | .f6 .. => .of Fixed.f6.Vertex
  | .f7short => .of Fixed.f7short.Vertex
  | .f7long .. => .of Fixed.f7long.Vertex
  | .f8a => .of Fixed.f8_1.Vertex
  | .f8b => .of Fixed.f8_2.Vertex
  | .f8c => .of Fixed.f8_3.Vertex
  | .f9zero | .f11a => .of Fixed.pencils.Vertex
  | .f9tail .. => .of Fixed.f9tail.Vertex
  | .f10 m _ => (Ternary.layers m).toDiagram
  | .f11b => .of (Fin 7)
  | .f12 .. => .of Fixed.f12.Vertex

/-- The two numbers in the table, defined independently of the order. -/
def numbers : Row H → ℕ × ℕ
  | .field | .f1 .. => (1, 0)
  | .f2 n _ _ _ | .f3 n _ => (n, n-1)
  | .f4zero t _ => (t+1, t)
  | .f4one t _ => (2*(t+1)+1, 3*(t+1)-1)
  | .f4long t _ _ _ => ((t+1)*(t+4)/2, (t+1)^2+(t+1)-1)
  | .f5 .. => (3, 2)
  | .f6 .. => (5, 5)
  | .f7short => (13, 22)
  | .f7long .. => (14, 24)
  | .f8a => (3, 2)
  | .f8b => (6, 6)
  | .f8c => (9, 10)
  | .f9zero | .f11a => (8, 9)
  | .f9tail .. => (18, 31)
  | .f10 m _ => (6*(m+3)-2, 12*(m+3)-11)
  | .f11b => (7, 6)
  | .f12 .. => (10, 13)

def peaks : Row H → ℕ
  | .f9tail .. => 2
  | _ => 1

end Row
/-- Statistics that are preserved by an order isomorphism. -/
structure Statistics (P : Type*) [PartialOrder P] (n : ℕ × ℕ) (k : ℕ) : Prop where
  vertices : Nat.card P = n.1
  covers : coverCount P = n.2
  minima : Nat.card {x : P // IsMin x} = 1
  maxima : Nat.card {x : P // IsMax x} = k

namespace Statistics

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {n : ℕ × ℕ} {k : ℕ}

theorem transport (e : P ≃o Q) (h : Statistics P n k) : Statistics Q n k :=
  ⟨(Nat.card_congr e.symm.toEquiv).trans h.vertices, (coverCount_congr e.symm).trans h.covers,
    (Nat.card_congr (minimaEquiv e.symm)).trans h.minima,
    (Nat.card_congr (maximaEquiv e.symm)).trans h.maxima⟩

theorem chain (a : ℕ) (h : 1 ≤ a) : Statistics (Fin a) (a, a-1) 1 := by
  cases a with
  | zero => omega
  | succ a =>
    exact ⟨Nat.card_fin _, chain_coverCount _, one_min_of_bottom 0 Fin.zero_le,
      one_max_of_top _ Fin.le_last⟩

theorem small {a b : ℕ} (D : SmallOrder a) (he : coverCount D.Vertex = b)
    {i j : Fin a} (hb : ∀ x, D.enum i ≤ x) (ht : ∀ x, x ≤ D.enum j) :
    Statistics D.Vertex (a, b) 1 :=
  ⟨D.vertices, he, one_min_of_bottom _ hb, one_max_of_top _ ht⟩

theorem stack {A : Type} [PartialOrder A] {p : A} (S : Stack p) {a b : ℕ}
    (h : Nat.card S.V = a ∧ coverCount S.V = b) : Statistics S.V (a,b) 1 :=
  ⟨h.1, h.2, one_min_of_bottom _ S.bottom, one_max_of_top _ S.top⟩

end Statistics

open Fixed Statistics in
/-- Every diagram in the table, with its exact vertex and edge counts and extrema. -/
theorem Row.statistics {H : HF} (r : Row H) : Statistics r.diagram.V r.numbers r.peaks := by
  cases r with
  | field | f1 => exact chain 1 le_rfl
  | f2 n s hn hs => exact chain n (by omega)
  | f3 n hn => exact chain n (by omega)
  | f4zero t ht => exact chain (t+1) (by omega)
  | f4one t ht => exact stack _ (Binary.ladder_counts t)
  | f4long t s ht hs => exact stack _ (Binary.triangle_counts t)
  | f5 => exact chain 3 (by decide)
  | f6 => exact small Fixed.f6 f6_covers f6_bottom f6_top
  | f7short => exact small Fixed.f7short f7short_covers f7short_bottom f7short_top
  | f7long => exact small Fixed.f7long f7long_covers f7long_bottom f7long_top
  | f8a => exact small Fixed.f8_1 f8_1_covers f8_1_bottom f8_1_top
  | f8b => exact small Fixed.f8_2 f8_2_covers f8_2_bottom f8_2_top
  | f8c => exact small Fixed.f8_3 f8_3_covers f8_3_bottom f8_3_top
  | f9zero | f11a => exact small Fixed.pencils pencils_covers pencils_bottom pencils_top
  | f9tail =>
    exact ⟨Fixed.f9tail.vertices, f9tail_covers, one_min_of_bottom _ f9tail_bottom, f9tail_maxima⟩
  | f10 m hm => exact stack _ (Ternary.counts m)
  | f11b => exact chain 7 (by decide)
  | f12 => exact small Fixed.f12 f12_covers f12_bottom f12_top

end TerminalGeometry

end

end Rows

section Realization

/-!
# From labels to isomorphism classes

The assertion Realized involves all algebras of the given Hilbert function,
and the order on the right is defined by vanishing of polynomials on orbits.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.Row

variable {H : HF} {r : Row H}

/-- The geometric assertion of Theorem 1.1 for one row. -/
def Realized (r : Row H) : Prop := Nonempty (r.diagram.V ≃o Classes H)

/-- The order isomorphism is equivalent to the asserted path criterion. -/
theorem realized_iff_paths (r : Row H) :
    r.Realized ↔ ∃ e : r.diagram.V ≃ Classes H, ∀ a b,
      Degenerates (rep (e a)).val (rep (e b)).val ↔ Relation.ReflTransGen Arrow a b := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun a b ↦ (le_iff _ _).symm.trans
      (e.le_iff_le.trans (reach_iff a b).symm)⟩
  rintro ⟨e, h⟩
  exact ⟨⟨e, fun {a b} ↦ (le_iff _ _).trans ((h b a).trans (reach_iff b a))⟩⟩

theorem Realized.counts (h : r.Realized) : Statistics (Classes H) r.numbers r.peaks :=
  h.elim fun e ↦ r.statistics.transport e

theorem Realized.closed (h : r.Realized) :
    Nat.card {a : Classes H // ClosedOrbit a} = 1 :=
  (Nat.card_congr (closedOrbitEquiv H)).trans h.counts.minima

theorem Realized.components (h : r.Realized) :
    Nat.card (Components H) = r.peaks := by
  obtain ⟨e⟩ := h
  haveI : Finite (Classes H) := Finite.of_equiv _ e.toEquiv
  exact (Nat.card_congr (componentEquiv H).symm).trans (r.statistics.transport e).maxima

theorem Realized.irreducible (h : r.Realized) :
    (equations (X H)).IsPrime ↔ r.peaks = 1 := by
  haveI : Finite (Classes H) := Finite.of_equiv _ h.some.toEquiv
  rw [irreducible_locus_iff, ← h.counts.maxima]
  constructor
  · rintro ⟨x,hx⟩
    exact one_max_of_top _ hx
  intro he
  obtain ⟨hs, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.mp he
  refine ⟨a.val, fun b ↦ ?_⟩
  obtain ⟨c, hbc, hc⟩ := Finite.exists_le_maximal (p := fun _ ↦ True) (a := b) trivial
  have hm : IsMax c := fun _ h ↦ hc.2 trivial h
  exact (hs.elim (⟨c, hm⟩ : {x : Classes H // IsMax x}) a) ▸
    (show b ≤ (⟨c, hm⟩ : {x : Classes H // IsMax x}).val from hbc)

end TerminalGeometry.Row

end

end Realization

section SmallDiagram

/-! Recognizing an orbit diagram by its edges and necessary tests. -/

noncomputable section
open HilbertModality
namespace TerminalGeometry.SmallOrder

variable {H : HF} {n : ℕ} (D : SmallOrder n)
    (r : Fin n → Law (radicalDim H))

theorem down (step : ∀ i j, j ∈ D.children i → Degenerates (r i) (r j))
    (a b : D.Vertex) (h : b ≤ a) : Degenerates (r a.idx) (r b.idx) := by
  have hp := (reach_iff a b).mpr h
  clear h
  induction hp with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (step _ _ ((D.edge_iff _ _).mp h))

def diagram (mem : ∀ i, r i ∈ X H)
    (full : ∀ β ∈ X H, ∃ i, β ∈ lawOrbit (r i))
    (step : ∀ i j, j ∈ D.children i → Degenerates (r i) (r j))
    (necessary : ∀ i j, Degenerates (r i) (r j) → j = i ∨ j ∈ D.below i) :
    D.Vertex ≃o Classes H := by
  apply labelIso (fun i ↦ ⟨r i.idx,mem _⟩)
  · intro β
    obtain ⟨i,hi⟩ := full _ β.property
    exact ⟨D.enum i,hi⟩
  exact fun a b ↦ ⟨necessary _ _,D.down r step a b⟩

end TerminalGeometry.SmallOrder

end

end SmallDiagram

section PencilOutputs

/-! Pencils of outputs as actual multiplication laws. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module TerminalGeometry.SymSq
namespace TerminalGeometry.Pencils

variable {P Q : Pair} {A B : Projection 3 2}

theorem law_curve {n q : ℕ} (A B : Projection n q) :
    PolynomialCurve (fun t ↦ law (A+t • B)) := by
  intro j
  obtain ⟨u, hu⟩ := Quad.law_poly n q j
  have he (i) : ∃ f : Polynomial ℂ, ∀ t : ℂ, entries (A+t • B) i = f.eval t := by
    refine ⟨Polynomial.C (entries A i) + Polynomial.X * Polynomial.C (entries B i), ?_⟩
    intro t
    simp [entries];exact mul_comm _ _
  obtain ⟨v, hv⟩ := eval_curve (fun t ↦ entries (A+t • B)) he u
  exact ⟨v, fun t ↦ (hu _).trans (hv t)⟩

theorem Outputs.full (h : Outputs A P) : Full P ↔ Function.Surjective A := by
  constructor
  · intro hp
    rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have hh : f.comp two.symm.toLinearMap = 0 := by
      apply hp
      intro w
      rw [← h,LinearMap.comp_apply,LinearEquiv.coe_coe,two.symm_apply_apply]
      exact DFunLike.congr_fun hf _
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,two.symm_apply_apply,
      LinearMap.zero_apply] using DFunLike.congr_fun hh (two v)
  intro hs f hf
  have hh : f.comp (two.toLinearMap.comp A) = 0 := by
    apply squares_ext
    intro x
    obtain ⟨w,rfl⟩ := coords.symm.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,h w,hf,LinearMap.zero_apply]
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := two.surjective v
  obtain ⟨x,rfl⟩ := hs y
  exact DFunLike.congr_fun hh x

theorem output_normal (hs : Function.Surjective A) :
    ∃ i P, Outputs A P ∧ EquivPair P (shape i) := by
  let L := ((mul 3).compl₁₂ coords.symm.toLinearMap coords.symm.toLinearMap).compr₂
    (two.toLinearMap.comp A)
  let P := fun w ↦ L w w
  have h (x y) : L x y = L y x := by
    simp only [L,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,LinearEquiv.coe_coe,
      mul_symm (coords.symm x)]
  have hd : Done P :=
    pencil (L.compr₂ (LinearMap.fst ℂ ℂ ℂ)) (L.compr₂ (LinearMap.snd ℂ ℂ ℂ))
      (fun x y ↦ congrArg Prod.fst (h x y)) (fun x y ↦ congrArg Prod.snd (h x y))
  have hP : Outputs A P := fun _ ↦ rfl
  obtain ⟨i,hi⟩ := normal P hd (hP.full.mpr hs)
  exact ⟨i,P,hP,hi⟩

theorem Outputs.orbit (ha : Outputs A P) (hb : Outputs B Q) (h : EquivPair P Q)
    (hq : Full Q) : law B ∈ lawOrbit (law A) := by
  have hs := ha.full.mp (h.symm.full hq)
  obtain ⟨g,k,he⟩ := h
  let G := (coords.trans g).trans coords.symm
  have hh : two.toLinearMap.comp (A.comp (act G).toLinearMap) =
      k.toLinearMap.comp (two.toLinearMap.comp B) := by
    apply squares_ext
    intro x
    obtain ⟨v,rfl⟩ := coords.symm.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul,G,LinearEquiv.trans_apply,
      coords.apply_symm_apply,ha (g v),hb v,he]
  apply lawOrbit_symm
  apply orbit_of_ker (hb.full.mp hq) hs G
  intro z
  have hz : two (A (act G z)) = k (two (B z)) := DFunLike.congr_fun hh z
  rw [← two.map_eq_zero_iff (x := A _), hz,k.map_eq_zero_iff,two.map_eq_zero_iff]

theorem Outputs.step {i j : Fin 8} (ha : Outputs A (shape i)) (hb : Outputs B (shape j))
    (h : j ∈ Fixed.pencils.children i) : Degenerates (law A) (law B) := by
  obtain ⟨b,p,q,hpq⟩ := Pencils.step i j h
  let m := basis 3 s(p,q)
  let u := if b then m else 0
  let v := if b then 0 else m
  let R := fun w ↦ (quad 3 u (coords.symm w),quad 3 v (coords.symm w))
  have hr : Forms u v R := fun _ ↦ rfl
  obtain ⟨C,hc⟩ := hr.toOutputs
  apply degenerates_of_curve (law_curve B C) _ (by simp)
  intro t ht
  apply lawOrbit_symm
  refine Outputs.orbit ?_ ha (hpq t ht) (shape_full i)
  intro w
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hb,hc]
  cases b <;> ext <;> simp [R,u,v,m,quad_basis,path,Prod.smul_mk]

open Quad in
def outputFamily (z : Law 5) (w : V) : W :=
  let x := left 3 2 (coords.symm w)
  two (back 3 2 (z x x))

theorem outputFamily_poly : PolyFamily outputFamily := by
  intro w
  let L : Law 5 →ₗ[ℂ] W :=
    { toFun z := outputFamily z w
      map_add' := by intros; simp [outputFamily]
      map_smul' := by intros; simp [outputFamily] }
  exact ⟨law_linear ((LinearMap.fst _ _ _).comp L),
    law_linear ((LinearMap.snd _ _ _).comp L)⟩

open Quad in
theorem Outputs.weak (ha : Outputs A P) {z} (hz : z ∈ lawOrbit (SymSq.law A)) :
    Weak P (outputFamily z) := by
  obtain ⟨g,hg⟩ := hz
  let G := (front 3 2).comp (g.symm.toLinearMap.comp (left 3 2))
  let K := (back 3 2).comp (g.toLinearMap.comp (right 3 2))
  refine ⟨coords.toLinearMap.comp (G.comp coords.symm.toLinearMap),
    two.toLinearMap.comp (K.comp two.symm.toLinearMap), ?_⟩
  intro w
  have he (x) : z x x = g (SymSq.law A (g.symm x) (g.symm x)) := by simp only [hg,
    LinearEquiv.apply_symm_apply]
  simp only [outputFamily,he,SymSq.law_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← ha,coords.symm_apply_apply,two.symm_apply_apply]
  rfl

theorem Outputs.approaches (ha : Outputs A P) (hb : Outputs B Q)
    (h : Degenerates (law A) (law B)) : Approaches P Q := by
  intro p hp hz
  have he : outputFamily (law B) = Q := by
    funext w
    dsimp only [outputFamily]
    rw [law_apply B,Quad.front_left,Quad.back_right,hb w]
  rw [← he]
  exact h.zero (hp.poly outputFamily_poly) fun _ h' ↦ hz _ (ha.weak h')

theorem output_models (i : Fin 8) :
    ∃ A : Projection 3 2, Function.Surjective A ∧ Outputs A (shape i) := by
  obtain ⟨u,v,h⟩ := forms_shape i
  obtain ⟨A,ha⟩ := h.toOutputs
  exact ⟨A,ha.full.mp (shape_full i),ha⟩

def outputDiagram : Fixed.pencils.Vertex ≃o Classes [1,3,2] := by
  let A := fun i ↦ (output_models i).choose
  have ha (i) : Function.Surjective (A i) := (output_models i).choose_spec.1
  have h (i) : Outputs (A i) (shape i) := (output_models i).choose_spec.2
  apply Fixed.pencils.diagram (H := [1,3,2]) (fun i ↦ law (A i))
  · exact fun i ↦ mem (by decide) (by decide) (ha i)
  · intro z hz
    obtain ⟨B,hB,hz⟩ := exists_projection (n := 3) (q := 2) hz
    obtain ⟨i,P,hP,he⟩ := output_normal hB
    exact ⟨i,lawOrbit_trans (lawOrbit_symm (hP.orbit (h i) he (shape_full i))) hz⟩
  · exact fun i j ↦ (h i).step (h j)
  exact fun i j hd ↦ necessary i j ((h i).approaches (h j) hd)

theorem output_witness (i : Fin 8) :
    ∃ A : Projection 3 2, Function.Surjective A ∧ Outputs A (shape i) ∧
      law A ∈ orbit (outputDiagram (Fixed.pencils.enum i)) := by
  obtain ⟨ha,h⟩ := (output_models i).choose_spec
  refine ⟨_,ha,h,?_⟩
  exact (eq_ofLaw_iff _ (⟨_,mem (by decide) (by decide) ha⟩ : Locus [1,3,2])).mp rfl

end TerminalGeometry.Pencils

end

end PencilOutputs
