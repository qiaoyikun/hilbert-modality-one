import HilbertModality.BinarySingleRoots

/-! A nonzero quartic coefficient when the cubic has a repeated factor. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {a b c d l : ℂ}
local notation (name := phiCMScale) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v g p : ℂ}

namespace Tail

namespace Middle2
variable {N : E}

theorem Main.scale (f : Main A x y s l d g a b u p v) (hc : c ≠ 0) :
    Main A x (φ c*y) s (c*l) (c^2*d) (c^2*g) (c*a) (c^2*b) (c^2*u) (c^3*p) (c^3*v) := by
  refine ⟨⟨f.band.gen.scale ((isUnit_iff_ne_zero.mpr hc).map φ),f.band.long,
    f.band.cut,?_,?_,?_⟩,f.cut,f.dim,?_⟩
  · linear_combination φ c*f.band.xy
  · simp only [map_mul,map_pow];linear_combination (φ c)^2*f.band.top
  · have he := f.band.eq
    simp only [poly,map_mul,map_pow,map_sub,map_zero] at he ⊢
    linear_combination (φ c)^3*he
  simp only [map_mul,map_pow]
  linear_combination (φ c)^2*f.rel

theorem Rules.degrees (hs : 2 ≤ s) (hl : l ≠ 0)
    (h : Rules s l d g a 0 u p v N J V K L U R Z) :
    d • Z = 0 ∧ On Z V ∧ p • Z = 0 := by
  have hz : d • Z = 0 := by
    apply vanish (mul_ne_zero (subOne hs) hl)
    linear_combination (norm := module) ((↑s:ℂ)+1) • h.Y₂-(2:ℂ) • h.X₂
  have hv : On Z V := ((On.self Z).smul (3*d*eta s-u)).solve hl
    (by linear_combination (norm := module) h.T)
  have hp : p • Z = 0 := by
    apply vanish (pos hs)
    by_cases hd : d = 0
    · subst d
      linear_combination (norm := module) h.X₁-h.Y₁
    rw [vanish hd hz]
    simp
  exact ⟨hz,hv,hp⟩

theorem onZero (h : On (0:E) P) : P = 0 := by
  obtain ⟨c,hc⟩ := h
  simpa using hc

theorem simpleZero (hs : 2 ≤ s) (hl : l ≠ 0)
    (h : Rules s l d g 1 0 u p v N J V K L U R 0) :
    Thin (read l d g 1 0 u p v N J V K L U R 0) := by
  have hv := onZero (h.degrees hs hl).2.1
  subst V
  have hu : On R U := ((On.self R).smul (-(3*l-2)*d)).solve hl
    (by linear_combination (norm := module) h.Y₁)
  by_cases he : l = 1
  · subst l
    have hj := h.link hs (hu.smul u) (by simpa using (On.self R).smul p)
      (by simp only [smul_zero];exact On.zero _)
    refine ⟨R,fun D hD ↦ ?_⟩
    simp only [read,hD.one,map_zero,smul_zero,zero_smul,zero_add,add_zero]
    exact ((onRate hj D).add (hu.smul (D u))).add ((On.self R).smul (D p))
  have hr : d • R = 0 := by
    apply vanish (sub_ne_zero.mpr he)
    linear_combination (norm := module) h.erase hs rfl
  have hU : U = 0 := by
    apply vanish hl
    linear_combination (norm := module) h.Y₁-(3*l-2) • hr
  subst U
  have hp : p • R = 0 := by
    by_cases hd : d = 0
    · subst d
      apply vanish (pos hs)
      simpa using h.euler
    rw [vanish hd hr];simp
  have hj : d • J = 0 := by
    apply vanish (subOne hs)
    linear_combination (norm := module) h.euler-(↑s:ℂ) • hp
  refine ⟨N,fun D hD ↦ ⟨D l,?_⟩⟩
  simp [read,hD.one,vanRate hp,vanRate hj]

theorem simpleOne (hs : 2 ≤ s) (hl : l ≠ 0)
    (h : Rules s l d g 1 0 u p v N J V K L U R Z) :
    Thin (read l d g 1 0 u p v N J V K L U R Z) := by
  by_cases hz : Z = 0
  · subst Z;exact simpleZero hs hl h
  obtain ⟨hd,hv,hp⟩ := h.degrees hs hl
  have h₀ := (smul_eq_zero.mp hd).resolve_right hz
  have h₁ := (smul_eq_zero.mp hp).resolve_right hz
  subst d p
  have hu : On Z U := ((On.self Z).smul (-g)).solve hl
    (by linear_combination (norm := module) h.Y₁)
  refine ⟨Z,fun D hD ↦ ?_⟩
  have hn : On Z (D l • N) := by
    by_cases he : l = 1
    · rw [he,hD.one,zero_smul];exact On.zero _
    have hh : 3*l*(1-l) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hl)
      (sub_ne_zero.mpr (Ne.symm he))
    have hn : On Z N := by
      apply (((hv.smul ((3*l-4)*g)).add (hu.smul ((3*l-1)*u))).add
        ((On.self Z).smul (3*u*g-2*v))).solve hh
      linear_combination (norm := module) h.Y+h.G
    exact hn.smul _
  simp only [read,map_zero,hD.one,zero_smul,add_zero]
  exact ((hn.add (hv.smul (D g))).add (hu.smul (D u))).add ((On.self Z).smul (D v))

theorem tripleOne (hs : 2 ≤ s) (hl : l ≠ 0)
    (h : Rules s l d g 0 0 u p v N J V K L U R Z) :
    Thin (read l d g 0 0 u p v N J V K L U R Z) := by
  obtain ⟨hd,hv,hp⟩ := h.degrees hs hl
  have hn : -3*l^2 ≠ 0 := by simp [hl]
  by_cases h₀ : d = 0
  · subst d
    by_cases h₁ : p = 0
    · subst p
      have hu' : On Z (u • U) := by
        apply ((hv.smul (-↑s*g)).add ((On.self Z).smul (-((↑s+1)*v)))).solve one_ne_zero
        linear_combination (norm := module) h.euler
      have hN : On Z N := by
        apply (((hv.smul (3*l*g)).add (hu'.smul (3*l))).add
          ((On.self Z).smul (3*u*g))).solve hn
        linear_combination (norm := module) h.G
      refine ⟨Z,fun D _ ↦ ?_⟩
      simp only [read,map_zero,zero_smul,add_zero]
      exact (((hN.smul _).add (hv.smul _)).add (onRate hu' D)).add ((On.self Z).smul _)
    have := vanish h₁ hp
    subst Z
    have := onZero hv
    subst V
    obtain ⟨W,hu,hr⟩ := On.of_pair (.inr (mul_ne_zero (pos hs) h₁))
      (show u • U+(↑s*p) • R = 0 by linear_combination (norm := module) h.euler)
    have hN : On W N := (hu.smul (3*l*u)).solve hn
      (by linear_combination (norm := module) h.G)
    refine ⟨W,fun D _ ↦ ?_⟩
    simp only [read,map_zero,zero_smul,smul_zero,add_zero]
    exact ((hN.smul _).add (hu.smul _)).add (hr.smul _)
  have := vanish h₀ hd
  subst Z
  have := onZero hv
  subst V
  have hr : R = 0 := by
    apply vanish (mul_ne_zero hl h₀)
    linear_combination (norm := module) h.erase hs rfl
  subst R
  have hj : On U J := ((On.self U).smul (-u)).solve (mul_ne_zero (subOne hs) h₀)
    (by linear_combination (norm := module) h.euler)
  have hN : On U N := ((hj.smul (-(3*l*d))).add
    ((On.self U).smul (3*l*u+((↑s+2)*l+12*l)*d*eta s))).solve hn
      (by linear_combination (norm := module) h.G)
  refine ⟨U,fun D _ ↦ ?_⟩
  simp only [read,map_zero,zero_smul,smul_zero,add_zero]
  exact ((hN.smul _).add (hj.smul _)).add ((On.self U).smul _)
end Middle2
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
