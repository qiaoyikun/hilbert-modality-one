import HilbertModality.BinarySingleTwo

/-! Squarefree and repeated roots in the single-two case with nonzero second cubic coefficient. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {s : ℕ} {a b c d l : ℂ}
local notation (name := phiCMLead) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v g p : ℂ}

namespace Tail

namespace Middle2
variable {N : E}

theorem Rules.euler (h : Rules s l d g a b u p v N J V K L U R Z) :
    ((↑s-1)*d) • J+(↑s : ℂ) • (g • V+p • R)+u • U+((↑s+1)*v) • Z = 0 := by
  linear_combination (norm := module) h.X-h.Y

theorem Rules.erase (h : Rules s l d g a b u p v N J V K L U R Z)
    (hs : 2 ≤ s) (hz : Z = 0) : d • (V+(l-a) • R) = 0 := by
  apply vanish (subOne hs)
  linear_combination (norm := module) h.X₁-h.Y₁-(↑s*p) • hz

theorem headLine (hb : b ≠ 0)
    (hy : l • N+a • K+(2*b) • L = 0)
    (hg : (2*a*l+2*b-3*l^2) • N-(a^2+2*b) • K-(a*b) • L = 0) :
    Thin fun D ↦ D l • N+D a • K+D b • L := by
  have h₁ : a • K+(2*b) • L+l • N = 0 := by linear_combination (norm := module) hy
  by_cases hh : a^2+4*b = 0
  · have ha : a ≠ 0 := by intro hz;subst a;apply hb;linear_combination 1/4*hh
    refine ⟨N,fun D hD ↦ ⟨D l-rate a D*l,?_⟩⟩
    have he := congrArg D hh
    rw [sq,map_add,hD,hD,show D 4 = 0 from ShortPair.natZero hD 4,map_zero] at he
    have h₂ : D b = 2*b*rate a D := by
      linear_combination 1/4*he+a/2*recover D a-rate a D/2*hh
    linear_combination (norm := module) rate a D • hy-(recover D a) • K+h₂ • L
  have h₂ : (-(a^2+2*b)) • K+(-(a*b)) • L+(2*a*l+2*b-3*l^2) • N = 0 := by
    linear_combination (norm := module) hg
  have he : a*(-(a*b))-2*b*(-(a^2+2*b)) ≠ 0 := by
    convert mul_ne_zero hb hh using 1;ring
  apply (triple he h₁ h₂ (fun D ↦ D a) (fun D ↦ D b) (fun D ↦ D l)).congr
  intro D _;module

theorem vanRate (he : d • J = 0) (D : ℂ →+ ℂ) : D d • J = 0 := by
  rw [← recover D d,mul_smul,he,smul_zero]

theorem away (hb : b ≠ 0) (ht : l • V+b • R = 0) (hp : g • V+p • R = 0)
    (hy : l • N+(2*g) • V+a • K+(2*b) • L+(3*p) • R = 0)
    (hg : (2*a*l+2*b-3*l^2) • N+((2*a-3*l)*g+2*p) • V-(a^2+2*b) • K-
      (a*b) • L-(a*p) • R = 0) :
    Thin (fun D ↦ D l • N+D g • V+D a • K+D b • L+D p • R) := by
  by_cases he : b*g = l*p
  · let X := N+(p/b) • V
    let Y := L-(g/b) • V
    have h₁ : l • X+a • K+(2*b) • Y = 0 := by
      apply vanish hb
      unfold X Y
      linear_combination (norm := module) b • hy-(3*b) • hp+
        (l*div_mul_cancel₀ p hb-2*b*div_mul_cancel₀ g hb-he) • V
    have h₂ : (2*a*l+2*b-3*l^2) • X-(a^2+2*b) • K-(a*b) • Y = 0 := by
      apply vanish hb
      unfold X Y
      linear_combination (norm := module) b • hg+(a*b) • hp+
        ((2*a*l+2*b-3*l^2)*div_mul_cancel₀ p hb+a*b*div_mul_cancel₀ g hb-
          (2*a-3*l)*he) • V
    apply (headLine hb h₁ h₂).congr
    intro D hD
    have hh := congrArg D he
    rw [hD,hD] at hh
    apply cancel hb
    unfold X Y
    linear_combination (norm := module) -(D p) • ht+
      (D l*div_mul_cancel₀ p hb-D b*div_mul_cancel₀ g hb-hh) • V
  have h₀ : l*p-b*g ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  obtain ⟨hV,hR⟩ := zeroPair h₀ ht hp
  subst V R
  simp only [smul_zero,add_zero,sub_zero] at hy hg
  apply (headLine hb hy hg).congr
  intro D _;simp

theorem openCase (hs : 2 ≤ s) (hb : b ≠ 0) (hc : b+l*(a-l) ≠ 0)
    (h : Rules s l d g a b u p v N J V K L U R Z) :
    Thin (read l d g a b u p v N J V K L U R Z) := by
  have hz := vanish hb h.T₂
  subst Z
  have ht : l • V+b • R = 0 := by simpa using h.T
  have ⟨hv,hr⟩ : d • V = 0 ∧ d • R = 0 := by
    have h₁ : (1:ℂ) • (d • V)+(l-a) • (d • R) = 0 := by
      linear_combination (norm := module) h.erase hs rfl
    have h₂ : l • (d • V)+b • (d • R) = 0 := by linear_combination (norm := module) d • ht
    exact zeroPair (by convert hc using 1;ring) h₁ h₂
  have hU : U = 0 := by
    have ha : (a*l+2*b) • U = 0 := by
      linear_combination (norm := module) h.Y₁-(2:ℂ) • hv-(3*l-2*a) • hr
    have hd : ((a^2+2*b)*l+a*b) • U = 0 := by
      linear_combination (norm := module) h.W-l • hv-(a*l+2*b) • hr
    by_contra hu
    have hx := (smul_eq_zero.mp ha).resolve_right hu
    have hy := (smul_eq_zero.mp hd).resolve_right hu
    apply hc
    apply mul_left_cancel₀ hb
    linear_combination b/2*hx-l/2*(hy-a*hx)
  subst U
  have h₁ : g • V+p • R = 0 := by
    apply vanish (pos hs)
    by_cases hh : d = 0
    · subst d;simpa using h.euler
    rw [vanish hh hv,vanish hh hr]
    simp
  have hJ : d • J = 0 := by
    apply vanish (subOne hs)
    linear_combination (norm := module) h.euler-(↑s:ℂ) • h₁
  have hy := h.Y
  have hg := h.G
  simp only [smul_zero,add_zero,sub_zero] at hy hg
  apply (away (a := a) (N := N) (K := K) (L := L) hb ht h₁
    (by linear_combination (norm := module) hy-(2:ℂ) • hJ)
    (by linear_combination (norm := module) hg-(3*l) • hJ-(u-12*eta s*d) • hr)).congr
  intro D _;simp [read,vanRate hJ]

theorem onTwo (hx : On Z (a • P+b • Q)) (hy : On Z (c • P+d • Q))
    (he : a*d-b*c ≠ 0) : On Z P ∧ On Z Q := by
  refine ⟨((hx.smul d).sub (hy.smul b)).solve he ?_,((hy.smul a).sub (hx.smul c)).solve he ?_⟩
  all_goals module

theorem onRate (h : On Z (d • J)) (D : ℂ →+ ℂ) : On Z (D d • J) := by
  rw [← recover D d,mul_smul]
  exact h.smul _

theorem Rules.link (hs : 2 ≤ s) (h : Rules s l d g a b u p v N J V K L U R Z)
    (hu : On W (u • U)) (hv : On W (g • V+p • R)) (hz : On W (v • Z)) :
    On W (d • J) := by
  apply (((hv.smul (-(↑s:ℂ))).sub hu).sub (hz.smul (↑s+1))).solve (subOne hs)
  linear_combination (norm := module) h.euler

theorem distinct (hs : 2 ≤ s) (hb : l*(l-a) ≠ 0) (ha : 2*l-a ≠ 0)
    (h : Rules s l d g a (l*(l-a)) u p v N J V K L U R Z) :
    Thin (read l d g a (l*(l-a)) u p v N J V K L U R Z) := by
  have hz := vanish hb h.T₂
  subst Z
  have hR : On V R := ((On.self V).smul (-l)).solve hb (by
    linear_combination (norm := module) h.T)
  have hl : l ≠ 0 := left_ne_zero_of_mul hb
  have hU : On V U := (((On.self V).smul (-2*d)).sub (hR.smul ((3*l-2*a)*d))).solve
    (mul_ne_zero hl ha) (by linear_combination (norm := module) h.Y₁)
  have hJ := h.link hs (hU.smul u) (((On.self V).smul g).add (hR.smul p))
    (by rw [smul_zero];exact On.zero _)
  let N' := N+(2*l-a) • L
  let K' := K-l • L
  have hy : On V (l • N'+a • K') := by
    apply (((((hJ.smul (-2)).sub ((On.self V).smul (2*g))).sub (hU.smul (2*u))).sub
      (hR.smul (3*p)))).solve one_ne_zero
    unfold N' K'
    linear_combination (norm := module) h.Y
  have hg : On V ((-l^2) • N'+(-(a^2+2*(l*(l-a)))) • K') := by
    apply ((((hJ.smul (-3*l)).sub ((On.self V).smul ((2*a-3*l)*g+2*p))).sub
      (hU.smul (-(a+3*l)*u+((↑s+2)*(a-l)+8*a-12*l)*d*eta s))).sub
      (hR.smul (-a*p+u*d-12*eta s*d^2))).solve one_ne_zero
    unfold N' K'
    linear_combination (norm := module) h.G
  have ⟨hN,hK⟩ := onTwo hy hg (by convert mul_ne_zero (neg_ne_zero.mpr hb) ha using 1;ring)
  refine ⟨V,fun D hD ↦ ?_⟩
  have hh := (((((hN.smul (D l)).add (onRate hJ D)).add
    ((On.self V).smul (D g))).add (hK.smul (D a))).add (hU.smul (D u))).add (hR.smul (D p))
  apply hh.solve one_ne_zero
  unfold read N' K'
  rw [hD l (l-a),map_sub];module

theorem doubleRoot (hs : 2 ≤ s) (hl : l ≠ 0)
    (h : Rules s l d g (2*l) (-(l^2)) u p v N J V K L U R Z) :
    Thin (read l d g (2*l) (-(l^2)) u p v N J V K L U R Z) := by
  have hz := vanish (neg_ne_zero.mpr (pow_ne_zero 2 hl)) h.T₂
  subst Z
  have hv : V = l • R := by
    apply cancel hl
    linear_combination (norm := module) h.T
  subst V
  have hr : d • R = 0 := by
    apply vanish hl
    linear_combination (norm := module) h.Y₁
  suffices hh : Thin (fun D ↦
      (D d-2*rate l D*d) • J+(D u-2*rate l D*u) • U+
      ((D g-2*rate l D*g)*l+D p-3*rate l D*p) • R) by
    apply hh.congr
    intro D hD
    unfold read
    rw [map_neg,sq l,hD l l,hD 2 l,show D 2 = 0 from ShortPair.natZero hD 2]
    linear_combination (norm := module) -rate l D • h.Y+
      (recover D l) • (N+(2:ℂ) • K-(2*l) • L)
  by_cases hd : d = 0
  · subst d
    have he : u • U+(↑s*(l*g+p)) • R = 0 := by
      linear_combination (norm := module) h.euler
    by_cases hu : u = 0
    · subst u
      exact ⟨R,fun D _ ↦ by dsimp only;simp;exact ⟨_,rfl⟩⟩
    obtain ⟨Z,hU,hR⟩ := On.of_pair (.inl hu) he
    refine ⟨Z,fun D _ ↦ ?_⟩
    simp only [map_zero,mul_zero,sub_zero,zero_smul,zero_add]
    exact (hU.smul _).add (hR.smul _)
  have : R = 0 := vanish hd hr
  subst R
  have he : ((↑s-1)*d) • J+u • U = 0 := by simpa using h.euler
  obtain ⟨Z,hJ,hU⟩ := On.of_pair (.inl (mul_ne_zero (subOne hs) hd)) he
  refine ⟨Z,fun D _ ↦ ?_⟩
  simp only [smul_zero,add_zero]
  exact (hJ.smul _).add (hU.smul _)

theorem withB (hs : 2 ≤ s) (hb : b ≠ 0)
    (h : Rules s l d g a b u p v N J V K L U R Z) :
    Thin (read l d g a b u p v N J V K L U R Z) := by
  by_cases hc : b+l*(a-l) = 0
  · have he : b = l*(l-a) := by linear_combination hc
    subst b
    by_cases ha : 2*l-a = 0
    · have he : a = 2*l := by linear_combination -ha
      subst a
      rw [show l*(l-2*l) = -l^2 by ring] at h ⊢
      exact doubleRoot hs (left_ne_zero_of_mul hb) h
    exact distinct hs hb ha h
  exact openCase hs hb hc h
end Middle2
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
