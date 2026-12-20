import HilbertModality.BinaryDirectEquations
import HilbertModality.BinaryObstructionRank

/-! Cubic types in the direct drop and the upper bound for two consecutive threes. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {a b c d : ℂ}
local notation (name := phiCDScale) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}

variable {u v t g p q : ℂ}

namespace Tail
variable {m : ℕ}

theorem Drop.scaled (f : Drop A x y m s d) (hc : c ≠ 0) (g : ℂ) :
    Drop A x ((φ c+x*φ g)*y) m s (c^2*d) := by
  let V := φ c+x*φ g
  have hv : IsUnit V := by
    simpa only [pow_one] using unit_add f.gen.left ((isUnit_iff_ne_zero.mpr hc).map φ)
      (by decide : 0 < 1) (φ g)
  refine ⟨f.gen.scale hv,f.long,f.small,f.cut,f.dim,by linear_combination V*f.cross,?_⟩
  rw [map_mul,map_pow]
  linear_combination (φ c+x*φ g)^2*f.top+(2*φ c+x*φ g)*φ g*φ d*f.stop

set_option maxHeartbeats 2100000 in
theorem Direct.scaled (f : Direct A x y m s d a b t u q p v)
    (hc : c ≠ 0) (hg : c*t+g*a = 0) :
    Direct A x ((φ c+x*φ g)*y) m s (c^2*d) (c*a) (c^2*b) 0 (c^2*u+2*c*g*b)
      (c^3*q) (c^3*p+3*c^2*g*q) (c^3*v+3*c^2*g*p+3*c*g^2*q+g*t*c^2*d) := by
  refine ⟨f.toDrop.scaled hc g,?_⟩
  let V := φ c+x*φ g
  have he := f.eq
  have hh := congrArg φ hg
  have ht : x^3*(V*y)^2 = φ (c^2*d)*x^(s+4) := by
    rw [map_mul,map_pow]
    unfold V
    linear_combination (φ c+x*φ g)^2*f.band.top+(2*φ c+x*φ g)*φ g*φ d*f.band.cut
  simp only [poly,map_add,map_mul,map_zero,map_pow,map_ofNat] at he hh ht ⊢
  let R := (φ g^2*φ b+2*φ c*φ g*φ u+x*φ g^2*φ u)
  let Z := (φ g^3*φ q+(3*φ c*φ g^2+x*φ g^3)*φ p+
    (3*φ c^2*φ g+3*x*φ c*φ g^2+x^2*φ g^3)*φ v)
  linear_combination V^3*he+x^2*V^2*y^2*hh+φ g*φ t*ht+R*V*f.band.xy+Z*f.band.cut

theorem subOne (hs : 2 ≤ s) : (↑s-1 : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (by omega : s ≠ 1))

theorem pos (hs : 2 ≤ s) : (↑s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)

theorem inc (s : ℕ) : (↑s+1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero s)

namespace Laws
variable (h : Laws m s d a b t u q p v J K L M U Q R Z)
include h

theorem euler :
    (↑s-1 : ℂ) • (d • J+q • Q)+t • M+u • U+(↑s*p) • R+((↑s+1)*v) • Z = 0 := by
  linear_combination (norm := module) h.X-h.Y

theorem endQ (hs : 2 ≤ s) (hq : q ≠ 0) : R = 0 ∧ Z = 0 := by
  have he := mul_ne_zero (subOne hs) hq
  have hz : Z = 0 := by
    apply vanish he
    linear_combination (norm := module) h.X₂-h.Y₂
  refine ⟨?_,hz⟩
  apply vanish he
  linear_combination (norm := module) h.X₁-h.Y₁-(↑s*p+d*t) • hz

theorem endB (hb : b ≠ 0) : R = 0 ∧ Z = 0 := by
  have hz := vanish hb h.T₂
  refine ⟨?_,hz⟩
  apply vanish hb
  linear_combination (norm := module) h.T₁-(u-3*d*eta s) • hz

theorem simple (hs : 2 ≤ s) (hb : b ≠ 0) (he : a^2+4*b ≠ 0) :
    Thin (reading d a b t u q p v J K L M U Q R Z) := by
  obtain ⟨rfl',rfl''⟩ := h.endB hb
  subst R Z
  have hm := h.Y₁
  have hw := h.W
  simp only [smul_zero,add_zero] at hm hw
  obtain ⟨hM,hU⟩ := zeroPair (by
    convert mul_ne_zero (neg_ne_zero.mpr hb) he using 1;ring) hm hw
  subst M U
  have hz : d • J+q • Q = 0 := by
    apply vanish (subOne hs)
    simpa using h.euler
  have hy := h.Y
  have hg := h.G
  simp only [smul_zero,add_zero,sub_zero,zero_sub] at hy hg
  have ht (D : ℂ →+ ℂ) : ∃ x y : ℂ,
      reading d a b t u q p v J K L 0 0 Q 0 0 D = x • J+y • Q := by
    obtain ⟨c,g,hc,hg'⟩ := ShortPair.cramer (a := a) (b := -(a^2+2*b))
      (c := 2*b) (d := -(a*b)) (by convert mul_ne_zero hb he using 1;ring) (D a) (D b)
    refine ⟨D d-c*(2*d)-g*(m*(a*d+q)),D q-c*(3*q)-g*(-a*q+(↑m+1)*d*b),?_⟩
    unfold reading
    linear_combination (norm := module) c • hy+g • hg-hc • K-hg' • L
  by_cases h0 : d = 0 ∧ q = 0
  · obtain ⟨rfl,rfl⟩ := h0
    simp only [mul_zero,zero_mul,zero_add,add_zero,zero_smul,smul_zero,sub_zero,zero_sub] at hy hg
    have he' : -(a^2+2*b) • K+(-(a*b)) • L = 0 := by
      linear_combination (norm := module) hg
    obtain ⟨hk,hl⟩ := zeroPair (by convert mul_ne_zero hb he using 1;ring) hy he'
    exact ⟨0,fun D _ ↦ ⟨0,by simp [reading,hk,hl]⟩⟩
  obtain ⟨T,hT⟩ := single (by tauto) hz
  refine ⟨T,fun D _ ↦ ?_⟩
  obtain ⟨x,y,h⟩ := ht D
  rw [h]
  exact hT _ _

end Laws

def Together (a b : ℂ) : Prop :=
  ∀ D : ℂ →+ ℂ, Leibniz D → ∃ c : ℂ, D a = c*a ∧ D b = c*b

theorem together (hc : c ≠ 0) (hc' : ∀ D, Leibniz D → D c = 0)
    (hd : ∀ D, Leibniz D → D d = 0) (he : c*b+d*a = 0) : Together a b := by
  intro D hD
  refine ⟨rate a D,(recover D a).symm,?_⟩
  have hh := congrArg D he
  rw [map_add,hD,hD,hc' D hD,hd D hD,map_zero] at hh
  apply mul_left_cancel₀ hc
  linear_combination hh+d*recover D a-rate a D*he

theorem simultaneous (hs : 2 ≤ s) (he : (↑s-1 : ℂ) • (d • J+q • Q)+u • U = 0)
    (hg : a • J+b • Q+c • U = 0)
    (hd : (↑s-1)*d*b-(↑s-1)*q*a = 0 → Together d q) :
    Thin (fun D ↦ D d • J+D q • Q+D u • U) := by
  by_cases hh : (↑s-1)*d*b-(↑s-1)*q*a = 0
  · refine ⟨U,fun D hD ↦ ?_⟩
    obtain ⟨F,h₁,h₂⟩ := hd hh D hD
    dsimp only
    rw [h₁,h₂]
    refine ⟨D u-(F/(↑s-1))*u,?_⟩
    have hf := div_mul_cancel₀ F (subOne hs)
    linear_combination (norm := module) (F/(↑s-1)) • he-hf • (d • J+q • Q)
  rw [smul_add,← mul_smul,← mul_smul] at he
  exact triple hh he hg _ _ _

theorem simultaneous₁ (hs : 2 ≤ s) (hm : 2 ≤ m) (hq : q ≠ 0)
    (h : Laws m s d 1 0 0 u q p v J K L M U Q R Z) :
    Thin (reading d 1 0 0 u q p v J K L M U Q R Z) := by
  obtain ⟨hr,hz⟩ := h.endQ hs hq
  subst R Z
  have hh := h.Y₁
  simp only [one_smul,mul_zero,zero_smul,smul_zero,add_zero] at hh
  subst M
  have he : (↑s-1 : ℂ) • (d • J+q • Q)+u • U = 0 := by
    simpa using h.euler
  have hg : (2*d+↑m*(d+q)) • J+(2*q) • Q+
      (u-(↑s+2)*q*eta s+2*(↑m+1)*d*eta s) • U = 0 := by
    linear_combination (norm := module) h.Y+h.G
  apply (simultaneous hs he hg ?_).congr
  · intro D hD
    simp only [reading,hD.one,map_zero];module
  intro hd
  have he' : (1:ℂ)*q+1*d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (subOne hs) (pos hm)) hq)
    linear_combination -hd
  exact together one_ne_zero (fun _ hD ↦ hD.one) (fun _ hD ↦ hD.one) he'

theorem simultaneous₂ (hs : 2 ≤ s) (hm : 2 ≤ m)
    (h : Laws m s d 2 (-1) 0 u q p v J K L M U Q R Z) :
    Thin (reading d 2 (-1) 0 u q p v J K L M U Q R Z) := by
  obtain ⟨hr,hz⟩ := h.endB (by norm_num)
  subst R Z
  have hh : M = U := by
    apply cancel (two_ne_zero : (2:ℂ) ≠ 0)
    linear_combination (norm := module) h.Y₁
  subst M
  have he : (↑s-1 : ℂ) • (d • J+q • Q)+u • U = 0 := by
    simpa using h.euler
  have hg : (2*d+↑m*(2*d+q)) • J+(q-(↑m+1)*d) • Q+
      (-3*u-(↑s+2)*q*eta s+(↑m+1)*d*eta s) • U = 0 := by
    linear_combination (norm := module) h.Y+h.G
  apply (simultaneous hs he hg ?_).congr
  · intro D hD
    simp only [reading,map_neg,hD.one,map_zero,show D 2 = 0 from ShortPair.natZero hD 2]
    module
  intro hd
  have he' : ((1:ℂ)*q+1*d)*(↑m*q+(↑m+1)*d) = 0 := by
    apply mul_left_cancel₀ (subOne hs)
    linear_combination -hd
  rcases mul_eq_zero.mp he' with he|he
  · exact together one_ne_zero (fun _ hD ↦ hD.one) (fun _ hD ↦ hD.one) he
  exact together (pos hm) (fun _ hD ↦ ShortPair.natZero hD _) (fun D hD ↦ by
    rw [map_add,ShortPair.natZero hD,hD.one,add_zero]) he

theorem normalized (f : Direct A x y m s d a b t u q p v)
    (ht : m = 2 → t = 0 ∧ u = 0)
    (double : ∀ {x y : A.carrier} {d u p v}, Direct A x y m s d 1 0 0 u 0 p v →
      (m = 2 → u = 0) → OneDirection A)
    (triple : a = 0 → b = 0 → OneDirection A) : OneDirection A := by
  have hm : 2 ≤ m := by have := f.small;omega
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · exact triple ha hb
    subst b
    let c := a⁻¹
    let g := -(c*t)/a
    have hg : c*t+g*a = 0 := by unfold g;field_simp
    have h := f.scaled (inv_ne_zero ha) hg
    rw [show c*a = 1 from inv_mul_cancel₀ ha,mul_zero] at h
    by_cases hq : c^3*q = 0
    · rw [hq] at h
      apply double h
      intro h₂
      rw [(ht h₂).2];ring
    apply h.test
    intro E _ _ F G H hk
    exact simultaneous₁ f.long hm hq (h.laws hk)
  by_cases he : a^2+4*b = 0
  · have ha : a ≠ 0 := by intro hz;rw [hz] at he;apply hb;linear_combination 1/4*he
    let c := 2/a
    let g := -(c*t)/a
    have hc : c ≠ 0 := by unfold c;exact div_ne_zero two_ne_zero ha
    have hg : c*t+g*a = 0 := by unfold g;rw [div_mul_cancel₀ _ ha];ring
    have h := f.scaled hc hg
    rw [show c*a = 2 from div_mul_cancel₀ _ ha,show c^2*b = -1 by
      unfold c;field_simp;linear_combination he] at h
    apply h.test
    intro E _ _ F G H hk
    exact simultaneous₂ f.long hm (h.laws hk)
  apply f.test
  intro E _ _ F G H hk
  exact (f.laws hk).simple f.long hb he

theorem upperTwo (s : ℕ) (hs : 2 ≤ s) :
    ModalityAtMost ([1,2] ++ block 3 2 ++ block 1 s) 1 := by
  apply intrinsic
  intro A ha
  obtain ⟨x,y,d,a,b,q,p,f⟩ := direct2 ha hs
  apply normalized f (by simp)
  · intro x y d u p v h hu
    have := hu rfl
    subst u
    apply h.test
    intro E _ _ F G H hk
    have hz : x^(s+4) = 0 := h.toDrop.stop
    have he := (h.laws hk).euler
    rw [hz,map_zero] at he ⊢
    have hh := weighted (subOne hs) (pos hs) (u := d) (v := p)
      (P := G (x^(s+3))) (Q := H (x^(s+3))) (by linear_combination (norm := module) he)
    apply hh.congr
    intro D hD
    simp only [reading,map_zero,hD.one,zero_smul,smul_zero,add_zero]
  rintro rfl rfl
  apply f.test
  intro E _ _ F G H hk
  have h := f.laws hk
  have he := h.euler
  by_cases hq : q = 0
  · subst q
    have hh := weighted (subOne hs) (pos hs) (u := d) (v := p)
      (P := G (x^(s+3))) (Q := H (x^(s+3))) (by linear_combination (norm := module) he)
    apply hh.congr
    intro D _;simp [reading]
  have hr := (h.endQ hs hq).1
  have hh := weighted (subOne hs) (subOne hs) (u := d) (v := q)
    (P := G (x^(s+3))) (Q := H (x^(s+2))) (by
      linear_combination (norm := module) he-(↑s*p) • hr)
  apply hh.congr
  intro D _;simp [reading,hr]

theorem byProduct (hs : 2 ≤ s)
    (he : ((↑s-1)*d) • J+u • U+(↑s*p) • R = 0)
    (hz : (3*↑s+2)*p = 4*(↑s-1)*d*u) :
    Thin (fun D ↦ D d • J+D u • U+D p • R) := by
  let c : ℂ := 4*(↑s-1)/(3*↑s+2)
  have hc : (3*↑s+2 : ℂ) ≠ 0 := by exact_mod_cast (show 3*s+2 ≠ 0 by omega)
  have hp : p = c*d*u := by
    unfold c;field_simp;linear_combination hz
  have hd (D : ℂ →+ ℂ) (hD : Leibniz D) : D c = 0 := by
    have h := congrArg D (show c*(3*↑s+2) = 4*(↑s-1) from div_mul_cancel₀ _ hc)
    rw [hD,hD 4,map_add,map_sub,hD 3,ShortPair.natZero hD,hD.one,
      show D 3 = 0 from ShortPair.natZero hD 3,show D 2 = 0 from ShortPair.natZero hD 2,
      show D 4 = 0 from ShortPair.natZero hD 4] at h
    apply mul_right_cancel₀ hc
    linear_combination h
  have hh := weighted (subOne hs) one_ne_zero (u := d) (v := u)
    (P := J+(c*u) • R) (Q := U+(c*d) • R) (by
      rw [hp] at he;linear_combination (norm := module) he)
  apply hh.congr
  intro D hD
  rw [hp,hD,hD c,hd D hD]
  module

theorem doubleResidual (hs : 2 ≤ s) (hd : d ≠ 0)
    (he : ((↑s-1)*d) • J+u • U+(↑s*p) • R = 0)
    (hg : (5*d) • J+(u+8*d*eta s) • U+(2*p+4*d*u) • R = 0) :
    Thin (fun D ↦ D d • J+D u • U+D p • R) := by
  by_cases hh : (3*↑s+2)*p = 4*(↑s-1)*d*u
  · exact byProduct hs he hh
  have h₀ : ((↑s-1)*d)*(2*p+4*d*u)-(↑s*p)*(5*d) ≠ 0 := by
    convert mul_ne_zero (neg_ne_zero.mpr hd) (sub_ne_zero.mpr hh) using 1
    ring
  have he' := he
  rw [add_right_comm] at he'
  rw [add_right_comm] at hg
  exact ⟨U,fun D _ ↦ by
    dsimp only
    rw [add_right_comm]
    exact span3 h₀ he' hg _ _ _⟩

theorem finishDouble (hs : 2 ≤ s)
    (h : Laws 3 s d 1 0 0 u 0 p v J K L M U Q R Z) :
    Thin (reading d 1 0 0 u 0 p v J K L M U Q R Z) := by
  by_cases hd : d = 0
  · subst d
    by_cases hp : p = 0
    · subst p
      apply (weighted (u := u) (v := v) (P := U) (Q := Z) one_ne_zero (inc s)
        (by simpa using h.euler)).congr
      intro D hD
      simp [reading,hD.one]
    have hz : Z = 0 := by
      apply vanish (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp)
      linear_combination (norm := module) h.Y₁-h.W
    subst Z
    apply (weighted (u := u) (v := p) (P := U) (Q := R) one_ne_zero (pos hs)
      (by simpa using h.euler)).congr
    intro D hD
    simp [reading,hD.one]
  have hz : Z = 0 := vanish hd (by simpa using h.Y₂)
  subst Z
  have hm : M = 0 := by simpa using h.Y₁
  subst M
  have he : ((↑s-1)*d) • J+u • U+(↑s*p) • R = 0 := by
    linear_combination (norm := module) h.euler
  have hg : (5*d) • J+(u+8*d*eta s) • U+(2*p+4*d*u) • R = 0 := by
    linear_combination (norm := module) h.Y+h.G
  apply (doubleResidual hs hd he hg).congr
  intro D hD;simp [reading,hD.one]
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
