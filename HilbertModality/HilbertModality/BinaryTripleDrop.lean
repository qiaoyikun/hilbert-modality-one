import HilbertModality.BinarySimpleCubic

/-! The triple cubic and all the direct scalar drops in row C. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {s : ℕ} {a b c d : ℂ}
local notation (name := phiCDTriQ) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E}
variable {u v t p q : ℂ}

namespace Tail

namespace Triple
theorem genericQ (hq : q ≠ 0)
    (hy : (2*d) • J+t • M+(2*u) • U+(3*q) • Q = 0)
    (hg : (3*q) • J-(3*(u+4*d*eta s)) • M-((↑s+2)*q*eta s) • U = 0)
    (h : a ≠ 0 ∨ b ≠ 0) (he : a • M+b • U = 0) :
    Thin (fun D ↦ D d • J+D t • M+D u • U+D q • Q) := by
  obtain ⟨Z,hM,hU⟩ := On.of_pair h he
  have hc := mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hq
  have hJ := ((hM.smul (3*(u+4*d*eta s))).add
    (hU.smul ((↑s+2)*q*eta s))).solve (P := J) hc (by linear_combination (norm := module) hg)
  have hQ := (((hJ.smul (-2*d)).add (hM.smul (-t))).add
    (hU.smul (-2*u))).solve (P := Q) hc (by linear_combination (norm := module) hy)
  exact ⟨Z,fun D _ ↦ (((hJ.smul (D d)).add (hM.smul (D t))).add (hU.smul (D u))).add
    (hQ.smul (D q))⟩

theorem constantQ (hq : q ≠ 0) (hu : u = a*d) (ht : t*q = b*d^2)
    (ha : ∀ D, Leibniz D → D a = 0) (hb : ∀ D, Leibniz D → D b = 0)
    (hy : (2*d) • J+t • M+(2*u) • U+(3*q) • Q = 0) :
    Thin (fun D ↦ D d • J+D t • M+D u • U+D q • Q) := by
  subst u
  let X := J+(2*b*d/q) • M+a • U
  let Y := Q-(t/q) • M
  have he : (2*d) • X+(3*q) • Y = 0 := by
    unfold X Y
    apply vanish hq
    linear_combination (norm := module) q • hy+(-4*ht+2*d*(div_mul_cancel₀ (2*b*d) hq)-
      3*q*(div_mul_cancel₀ t hq)) • M
  apply (weighted (by norm_num : (2:ℂ) ≠ 0) (by norm_num : (3:ℂ) ≠ 0) he).congr
  intro D hD
  have hh := congrArg D ht
  rw [hD,hD,sq,hD,hb D hD] at hh
  unfold X Y
  rw [hD a d,ha D hD]
  apply cancel hq
  linear_combination (norm := module) (-hh+D d*(div_mul_cancel₀ (2*b*d) hq)-
    D q*(div_mul_cancel₀ t hq)) • M

theorem mainQ (hs : 2 ≤ s) (hq : q ≠ 0)
    (h : Laws 3 s d 0 0 t u q p v J K L M U Q R Z) :
    Thin (reading d 0 0 t u q p v J K L M U Q R Z) := by
  obtain ⟨hr,hz⟩ := h.endQ hs hq
  subst R Z
  have hy : (2*d) • J+t • M+(2*u) • U+(3*q) • Q = 0 := by
    linear_combination (norm := module) h.Y
  have hg : (3*q) • J-(3*(u+4*d*eta s)) • M-((↑s+2)*q*eta s) • U = 0 := by
    linear_combination (norm := module) h.G
  let A := 3*((↑s-1)*d*(u+4*eta s*d)+(4-↑s)*t*q)
  let B := ((↑s-1)*(↑s+2)*eta s*d+3*(5-2*↑s)*u)*q
  have he : A • M+B • U = 0 := by
    unfold A B
    linear_combination (norm := module) (3*q) • (3 • h.X-(↑s+2) • h.Y)-
      ((↑s-1)*d) • hg
  suffices hh : Thin (fun D ↦ D d • J+D t • M+D u • U+D q • Q) by
    apply hh.congr
    intro D _;simp [reading]
  by_cases hh : A ≠ 0 ∨ B ≠ 0
  · exact genericQ hq hy hg hh he
  push_neg at hh
  obtain ⟨hA,hB⟩ := hh
  unfold A at hA
  unfold B at hB
  have hu := (mul_eq_zero.mp hB).resolve_right hq
  by_cases hi : s = 2
  · subst s
    norm_num [eta] at hu hA
    have hx : u = (-4/3)*d := by linear_combination 1/3*hu
    have ht : t*q = (-4/3)*d^2 := by linear_combination 1/2*hA-d/2*hx
    have hd (D : ℂ →+ ℂ) (hD : Leibniz D) : D (-4/3) = 0 := by
      have hh := hD 3 (-4/3)
      rw [show (3:ℂ)*(-4/3) = -4 by norm_num,map_neg,
        show D 4 = 0 from ShortPair.natZero hD 4,show D 3 = 0 from ShortPair.natZero hD 3] at hh
      linear_combination -1/3*hh
    exact constantQ hq hx ht hd hd hy
  have h₀ : (5-2*↑s : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : 5 ≠ 2*s))
  have hu' : u = 0 := by
    rw [show eta s = 0 by simp [eta,hi]] at hu
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) h₀)
    linear_combination hu
  subst u
  have hj : J = 0 := by
    apply vanish (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hq)
    simpa [eta,hi] using hg
  subst J
  apply (weighted one_ne_zero (by norm_num : (3:ℂ) ≠ 0)
    (by simpa using hy : (1*t) • M+(3*q) • Q = 0)).congr
  intro D _;simp

theorem dependent (hd : d ≠ 0) (hu : u ≠ 0) (hp : p ≠ 0)
    (hy : (2*d) • J+t • M+(2*u) • U+(3*p) • R = 0)
    (he : t • M+p • R = 0) (h : 4*d*u*t+3*p*(u+4*d) = 0) :
    Thin (fun D ↦ D d • J+D t • M+D u • U+D p • R) := by
  let X := (4*d*u) • J-(4*u*t+12*p) • M
  let Y := (4*d*u) • U-(4*d*t+3*p) • M
  have hh : d • X+u • Y = 0 := by
    unfold X Y
    linear_combination (norm := module) (2*d*u) • hy-(6*d*u) • he-h • M
  have hw := pair (Or.inl hd) hh (fun D ↦ D d/(4*d*u)) (fun D ↦ D u/(4*d*u))
  apply hw.congr
  intro D hD
  have hz := congrArg D h
  simp only [map_add,map_zero,hD _ _,show D 4 = 0 from ShortPair.natZero hD 4,
    show D 3 = 0 from ShortPair.natZero hD 3] at hz
  have h₀ : 4*d*u ≠ 0 := by simp [hd,hu]
  apply cancel h₀
  apply cancel hp
  linear_combination (norm := module)
    p • ((div_mul_cancel₀ (D d) h₀) • X+(div_mul_cancel₀ (D u) h₀) • Y)-
    (4*d*u*D p) • he+(D p*h-p*hz) • M

theorem genericP (hs : 2 ≤ s) (hd : d ≠ 0) (hu : u ≠ 0) (hp : p ≠ 0)
    (hx : ((↑s+1)*d) • J+(2*t) • M+(3*u) • U+((↑s+3)*p) • R = 0)
    (hy : (2*d) • J+t • M+(2*u) • U+(3*p) • R = 0)
    (hg : (-3*(u+4*d*eta s)) • M+(4*d*u) • R = 0) :
    Thin (fun D ↦ D d • J+D t • M+D u • U+D p • R) := by
  have he : ((3-↑s)*t) • M+((4-2*↑s)*u) • U+((3-↑s)*p) • R = 0 := by
    linear_combination (norm := module) (2:ℂ) • hx-(↑s+1) • hy
  have h₀ : 4*d*u ≠ 0 := by simp [hd,hu]
  have hn : 2*d ≠ 0 := by simp [hd]
  by_cases hx' : s = 2 ∧ 4*d*u*t+3*p*(u+4*d) = 0
  · obtain ⟨rfl,ht⟩ := hx'
    have hh : t • M+p • R = 0 := by norm_num at he;simpa using he
    exact dependent hd hu hp hy hh ht
  suffices h : ∃ Z, On Z M ∧ On Z U ∧ On Z R by
    obtain ⟨Z,hm,hu,hr⟩ := h
    have hj := (((hm.smul (-t)).add (hu.smul (-2*u))).add
      (hr.smul (-3*p))).solve (P := J) hn (by linear_combination (norm := module) hy)
    exact ⟨Z,fun D _ ↦ (((hj.smul (D d)).add (hm.smul (D t))).add (hu.smul (D u))).add
      (hr.smul (D p))⟩
  by_cases h₂ : s = 2
  · subst s
    have ht : t • M+p • R = 0 := by norm_num at he;simpa using he
    have h := zeroPair (a := t) (b := p) (c := -3*(u+4*d*eta 2)) (d := 4*d*u)
      (P := M) (Q := R)
    have hm : 4*d*u*t+3*p*(u+4*d) ≠ 0 := fun h ↦ hx' ⟨rfl,h⟩
    obtain ⟨rfl,rfl⟩ := h (by rw [show eta 2 = 1 by simp [eta]];convert hm using 1;ring)
      ht hg
    exact ⟨U,On.zero _,On.self _,On.zero _⟩
  have hr := ((On.self M).smul (3*(u+4*d*eta s))).solve (P := R) h₀
    (by linear_combination (norm := module) hg)
  have ht : (4-2*↑s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 4 ≠ 2*s))
  have hU := (((On.self M).smul (-(3-↑s)*t)).add
    (hr.smul (-(3-↑s)*p))).solve (P := U) (mul_ne_zero ht hu)
      (by linear_combination (norm := module) he)
  exact ⟨M,On.self _,hU,hr⟩

theorem tdu (hx : ((↑s+1)*d) • J+(2*t) • M+(3*u) • U = 0)
    (hy : (2*d) • J+t • M+(2*u) • U = 0) :
    Thin (fun D ↦ D d • J+D t • M+D u • U) := by
  have h₁ : (2*t) • M+(3*u) • U+((↑s+1)*d) • J = 0 := by
    linear_combination (norm := module) hx
  have h₂ : (1*t) • M+(2*u) • U+(2*d) • J = 0 := by
    linear_combination (norm := module) hy
  apply (triWeight one_ne_zero two_ne_zero two_ne_zero (by norm_num) h₁ h₂).congr
  intro D _;module

theorem txz (hn : s ≠ 3) (hd : d = 0 ∨ u = 0)
    (hx : ((↑s+1)*d) • J+(2*t) • M+(3*u) • U+(c*v) • Z = 0)
    (hy : (2*d) • J+t • M+(2*u) • U+(3*v) • Z = 0) :
    Thin (fun D ↦ D d • J+D t • M+D u • U+D v • Z) := by
  have h₃ : (3:ℂ) ≠ 0 := by norm_num
  rcases hd with rfl|rfl
  · have h₁ : (2*t) • M+(3*u) • U+(c*v) • Z = 0 := by simpa using hx
    have h₂ : (1*t) • M+(2*u) • U+(3*v) • Z = 0 := by simpa using hy
    simpa using triWeight one_ne_zero two_ne_zero h₃ (by norm_num) h₁ h₂
  have h₁ : ((↑s+1)*d) • J+(2*t) • M+(c*v) • Z = 0 := by simpa using hx
  have h₂ : (2*d) • J+(1*t) • M+(3*v) • Z = 0 := by simpa using hy
  have he : (↑s+1 : ℂ)*1-2*2 ≠ (0:ℂ) := by
    convert sub_ne_zero.mpr (show (↑s:ℂ) ≠ 3 by exact_mod_cast hn) using 1;ring
  simpa using triWeight two_ne_zero one_ne_zero h₃ he h₁ h₂

theorem zeroQ (hs : 2 ≤ s) (hn : s ≠ 3) (h : Laws 3 s d 0 0 t u 0 p v J K L M U Q R Z) :
    Thin (reading d 0 0 t u 0 p v J K L M U Q R Z) := by
  by_cases hp : p = 0
  · subst p
    by_cases hd : d = 0 ∨ u = 0
    · have hx : ((↑s+1)*d) • J+(2*t) • M+(3*u) • U+((↑s+4)*v) • Z = 0 := by
        simpa using h.X
      have hy : (2*d) • J+t • M+(2*u) • U+(3*v) • Z = 0 := by simpa using h.Y
      apply (txz hn hd hx hy).congr
      intro D _;simp [reading]
    push_neg at hd
    have hz : Z = 0 := by
      apply vanish (mul_ne_zero (mul_ne_zero two_ne_zero hd.2) hd.1)
      linear_combination (norm := module) h.W
    subst Z
    apply (tdu (J := J) (M := M) (U := U) (s := s) (d := d) (t := t) (u := u)
      (by simpa using h.X) (by simpa using h.Y)).congr
    intro D _;simp [reading]
  have hz : Z = 0 := by
    apply vanish (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn : (↑s:ℂ) ≠ 3)) hp)
    linear_combination (norm := module) h.X₁-(2:ℂ) • h.Y₁
  subst Z
  have hx : ((↑s+1)*d) • J+(2*t) • M+(3*u) • U+((↑s+3)*p) • R = 0 := by simpa using h.X
  have hy : (2*d) • J+t • M+(2*u) • U+(3*p) • R = 0 := by simpa using h.Y
  by_cases hd : d = 0 ∨ u = 0
  · apply (txz hn hd hx hy).congr
    intro D _;simp [reading]
  push_neg at hd
  have hg : (-3*(u+4*d*eta s)) • M+(4*d*u) • R = 0 := by
    linear_combination (norm := module) h.G
  apply (genericP hs hd.1 hd.2 hp hx hy hg).congr
  intro D _;simp [reading]
end Triple

theorem upperThree (s : ℕ) (hs : 2 ≤ s) (hn : s ≠ 3) :
    ModalityAtMost ([1,2] ++ block 3 3 ++ block 1 s) 1 := by
  apply intrinsic
  intro A ha
  obtain ⟨x,y,d,a,b,t,u,q,p,v,f⟩ := direct3 ha hs
  apply normalized f (by simp)
  · intro x y d u p v g _
    apply g.test
    intro E _ _ F G H hk
    exact finishDouble hs (g.laws hk)
  rintro rfl rfl
  apply f.test
  intro E _ _ F G H hk
  by_cases hq : q = 0
  · subst q
    exact Triple.zeroQ hs hn (f.laws hk)
  exact Triple.mainQ hs hq (f.laws hk)
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
