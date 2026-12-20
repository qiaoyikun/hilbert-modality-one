import HilbertModality.BinarySingleLine

/-! All positive scalar tails after one two-dimensional layer in row C. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {s : ℕ} {a b d l : ℂ}
local notation (name := phiCMJoint) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v g p : ℂ}

namespace Tail

namespace Middle2

section
variable {N : E}

theorem jointProduct (hs : 2 ≤ s) (hd : d ≠ 0)
    (he : ((↑s-1)*d) • J+u • U+(↑s*p) • R = 0)
    (hg : (2*d) • J+(u+12*eta s*d) • U+(4*p+u*d-12*eta s*d^2) • R = 0) :
    Thin (fun D ↦ D d • J+D u • U+D p • R) := by
  by_cases hh : s = 2
  · subst s
    by_cases hu : u = 12*d
    · subst u
      have he' : (1*d) • (J+(12:ℂ) • U)+(2*p) • R = 0 := by
        linear_combination (norm := module) he
      apply (weighted one_ne_zero two_ne_zero he').congr
      intro D hD
      rw [hD 12 d,show D 12 = 0 from ShortPair.natZero hD 12]
      module
    apply triple _ he hg
    rw [show eta 2 = 1 by simp [eta]]
    convert mul_ne_zero (neg_ne_zero.mpr hd) (sub_ne_zero.mpr hu) using 1
    push_cast;ring
  rw [show eta s = 0 by simp [eta,hh]] at hg
  by_cases ht : (2*↑s-4)*p+(↑s-1)*u*d = 0
  · have h₀ : (2*↑s-4:ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : 2*s ≠ 4))
    let c : ℂ := -(↑s-1)/(2*↑s-4)
    have hp : p = c*d*u := by
      unfold c;field_simp;linear_combination ht
    have hc (D : ℂ →+ ℂ) (hD : Leibniz D) : D c = 0 := by
      have hh := congrArg D (show c*(2*↑s-4) = -(↑s-1) from div_mul_cancel₀ _ h₀)
      simp only [hD _ _,map_sub,map_neg,hD.one,ShortPair.natZero hD,
        show D 2 = 0 from ShortPair.natZero hD 2,show D 4 = 0 from ShortPair.natZero hD 4] at hh
      apply mul_right_cancel₀ h₀
      linear_combination hh
    have hh := weighted (subOne hs) one_ne_zero (u := d) (v := u)
      (P := J+(c*u) • R) (Q := U+(c*d) • R) (by
        rw [hp] at he;linear_combination (norm := module) he)
    apply hh.congr
    intro D hD
    rw [hp,hD,hD c,hc D hD]
    module
  refine ⟨U,fun D _ ↦ ?_⟩
  rw [add_right_comm] at he hg
  dsimp only
  rw [add_right_comm]
  apply span3 _ he hg
  convert mul_ne_zero hd ht using 1;ring

theorem jointZero (hs : 2 ≤ s)
    (h : Rules s 0 0 g 1 0 u p v N J V K L U R Z) :
    Thin (read 0 0 g 1 0 u p v N J V K L U R Z) := by
  by_cases hz : Z = 0
  · subst Z
    have hx : (↑s*(g+p)) • V+(↑s*p) • (R-V)+(1*u) • U = 0 := by
      linear_combination (norm := module) h.euler
    have hy : (4*(g+p)) • V+(2*p) • (R-V)+(1*u) • U = 0 := by
      linear_combination (norm := module) h.Y+h.G
    have he : (↑s:ℂ)*2-↑s*4 ≠ 0 := by
      convert mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pos hs) using 1;ring
    apply (triWeight (by norm_num) two_ne_zero one_ne_zero he hx hy).congr
    intro D hD
    simp only [read,map_add,map_zero,hD.one];module
  have hp : p = 0 := by
    apply (smul_eq_zero.mp (show p • Z = 0 from ?_)).resolve_right hz
    apply vanish (pos hs)
    linear_combination (norm := module) h.X₁-h.Y₁
  have hu := (smul_eq_zero.mp (show u • Z = 0 by simpa using h.T)).resolve_right hz
  subst p u
  have hg := (smul_eq_zero.mp (show g • Z = 0 by simpa using h.Y₁)).resolve_right hz
  subst g
  exact ⟨Z,fun D hD ↦ ⟨D v,by simp [read,hD.one]⟩⟩

theorem jointCase (hs : 2 ≤ s)
    (h : Rules s 0 d g 1 0 u p v N J V K L U R Z) :
    Thin (read 0 d g 1 0 u p v N J V K L U R Z) := by
  by_cases hd : d = 0
  · subst d;exact jointZero hs h
  have hz : Z = 0 := by
    apply vanish (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) hd)
    linear_combination (norm := module) h.Y₂
  subst Z
  have hv : V = R := by
    apply cancel (mul_ne_zero two_ne_zero hd)
    linear_combination (norm := module) h.Y₁
  subst V
  have he : ((↑s-1)*d) • J+u • U+(↑s*(g+p)) • R = 0 := by
    linear_combination (norm := module) h.euler
  have hg : (2*d) • J+(u+12*eta s*d) • U+(4*(g+p)+u*d-12*eta s*d^2) • R = 0 := by
    have hh : (↑s-2 : ℂ)*eta s = 0 := by unfold eta;split_ifs with hi <;> simp [*]
    linear_combination (norm := module) h.G+h.Y-(d*hh) • U
  apply (jointProduct hs hd he hg).congr
  intro D hD
  simp only [read,map_add,map_zero,hD.one];module

theorem closedZero (hs : 2 ≤ s)
    (h : Rules s 0 0 g 0 0 u p v N J V K L U R Z) :
    Thin (read 0 0 g 0 0 u p v N J V K L U R Z) := by
  by_cases hp : p = 0
  · subst p
    by_cases hu : u = 0
    · subst u
      have he : (↑s*g) • V+((↑s+1)*v) • Z = 0 := by linear_combination (norm := module) h.euler
      apply (weighted (pos hs) (inc s) he).congr
      intro D _;simp [read]
    have hz : Z = 0 := vanish hu (by simpa using h.T)
    subst Z
    have he : (↑s*g) • V+(1*u) • U = 0 := by linear_combination (norm := module) h.euler
    apply (weighted (pos hs) one_ne_zero he).congr
    intro D _;simp [read]
  have hz : Z = 0 := by
    apply vanish (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hp)
    simpa using h.Y₁
  subst Z
  have hv : V = 0 := by
    apply vanish (mul_ne_zero two_ne_zero hp)
    simpa using h.G
  subst V
  have he : (1*u) • U+(↑s*p) • R = 0 := by linear_combination (norm := module) h.euler
  apply (weighted one_ne_zero (pos hs) he).congr
  intro D _;simp [read]

theorem closedMixed (hd : d ≠ 0) (hu : u ≠ 0)
    (h : Rules s 0 d g 0 0 u p v N J V K L U R Z) :
    Thin (read 0 d g 0 0 u p v N J V K L U R Z) := by
  have hz : Z = 0 := by
    apply vanish (mul_ne_zero (mul_ne_zero two_ne_zero hu) hd)
    simpa using h.W
  subst Z
  have hv : V = 0 := vanish (mul_ne_zero two_ne_zero hd) (by simpa using h.Y₁)
  subst V
  have hx : ((↑s+1)*d) • J+(3*u) • U+((↑s+3)*p) • R = 0 := by simpa using h.X
  have hy : (2*d) • J+(2*u) • U+(3*p) • R = 0 := by simpa using h.Y
  have ht : (3:ℂ) ≠ 0 := by norm_num
  by_cases hs : s = 2
  · subst s
    rw [add_right_comm] at hx hy
    apply (triWeight two_ne_zero ht two_ne_zero (by norm_num) hx hy).congr
    intro D _;simp [read];module
  have he : (↑s+1:ℂ)*2-3*2 ≠ 0 := by
    convert mul_ne_zero two_ne_zero (sub_ne_zero.mpr (show (↑s:ℂ) ≠ 2 by exact_mod_cast hs))
      using 1;ring
  apply (triWeight two_ne_zero two_ne_zero ht he hx hy).congr
  intro D _;simp [read]

theorem special (hd : d ≠ 0) (hp : p ≠ 0)
    (h : Rules 3 0 d g 0 0 0 p v N J V K L U R Z)
    (he : p^2+4*d^3 = 0) :
    Thin (read 0 d g 0 0 0 p v N J V K L U R Z) := by
  have hv : On Z V := ((On.self Z).smul (-3*p)).solve (mul_ne_zero two_ne_zero hd)
    (by linear_combination (norm := module) h.Y₁)
  have hh : On Z ((2*d) • J+(3*p) • R) := by
    apply ((hv.smul (-3*g)).add ((On.self Z).smul (-4*v))).solve one_ne_zero
    linear_combination (norm := module) h.euler
  refine ⟨Z,fun D hD ↦ ?_⟩
  have he' := congrArg D he
  rw [sq,pow_succ,sq,map_add,hD,hD,hD (d*d),hD d d,map_zero,
    show D 4 = 0 from ShortPair.natZero hD 4] at he'
  have ht : 2*d*D p = 3*p*D d := by
    apply mul_left_cancel₀ hp
    linear_combination d*he'-3*D d*he
  have hj : On Z (D d • J+D p • R) := by
    apply (hh.smul (D d)).solve (mul_ne_zero two_ne_zero hd)
    linear_combination (norm := module) ht • R
  apply ((hj.add (hv.smul (D g))).add ((On.self Z).smul (D v))).solve one_ne_zero
  simp only [read,map_zero];module

theorem closed (hs : 2 ≤ s) (h : Rules s 0 d g 0 0 u p v N J V K L U R Z) :
    Thin (read 0 d g 0 0 u p v N J V K L U R Z) := by
  by_cases hd : d = 0
  · subst d;exact closedZero hs h
  by_cases hu : u = 0
  · subst u
    by_cases hp : p = 0
    · subst p
      have hv := vanish (mul_ne_zero two_ne_zero hd) (by simpa using h.Y₁ : (2*d) • V = 0)
      subst V
      have he : ((↑s-1)*d) • J+((↑s+1)*v) • Z = 0 := by simpa using h.euler
      apply (weighted (subOne hs) (inc s) he).congr
      intro D _;simp [read]
    have hh : (V = 0 ∧ Z = 0) ∨ s = 3 ∧ p^2+4*d^3 = 0 := by
      have hy : (2*d) • V+(3*p) • Z = 0 := by simpa using h.Y₁
      by_cases ht : s = 3
      · subst s
        by_cases he : p^2+4*d^3 = 0
        · exact .inr ⟨rfl,he⟩
        have hg : (2*p) • V+(-12*d^2) • Z = 0 := by
          simpa [eta,theta] using h.G
        left
        apply zeroPair _ hy hg
        convert mul_ne_zero (by norm_num : (-6:ℂ) ≠ 0) he using 1;ring
      have hx : ((↑s+1)*d) • V+((↑s+3)*p) • Z = 0 := by simpa using h.X₁
      left
      apply zeroPair _ hx hy
      convert mul_ne_zero (mul_ne_zero hd hp)
        (sub_ne_zero.mpr (show (↑s:ℂ) ≠ 3 by exact_mod_cast ht)) using 1;ring
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,he⟩
    · have he : ((↑s-1)*d) • J+(↑s*p) • R = 0 := by
        linear_combination (norm := module) h.euler
      apply (weighted (subOne hs) (pos hs) he).congr
      intro D _;simp [read]
    exact special hd hp h he
  exact closedMixed hd hu h

end

theorem Main.finish (f : Main A x y s l d g a b u p v) : OneDirection A := by
  have hs := f.band.long
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      apply f.test
      intro E _ _ F G H hk
      by_cases hl : l = 0
      · subst l;exact closed hs (f.rules hk)
      exact tripleOne hs hl (f.rules hk)
    have h := f.scale (inv_ne_zero ha)
    rw [inv_mul_cancel₀ ha,mul_zero] at h
    apply h.test
    intro E _ _ F G H hk
    have hh := h.rules hk
    by_cases hl : a⁻¹*l = 0
    · rw [hl] at hh ⊢
      exact jointCase hs hh
    exact simpleOne hs hl hh
  apply f.test
  intro E _ _ F G H hk
  exact withB hs hb (f.rules hk)

theorem upper (s : ℕ) (hs : 2 ≤ s) :
    ModalityAtMost ([1,2] ++ block 3 2 ++ block 2 1 ++ block 1 s) 1 := by
  apply intrinsic
  intro A ha
  have hr : layerRank A 4 = 2 := by rw [ha.2.2.2];rfl
  have h₃ : layerRank A 3 ≤ 3 := by rw [ha.2.2.2];exact le_rfl
  have h₅ : layerRank A 5 = 1 := by
    rw [ha.2.2.2,← List.append_nil ([1,2] ++ _ ++ _ ++ _)]
    apply Adapt.segment (k := s) _ _ (by decide)
    simp [block];omega
  have hd : lastDegree ([1,2] ++ block 3 2 ++ block 2 1 ++ block 1 s) = s+4 := by
    simp [lastDegree,block]
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [hd] at he hn
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,f⟩ := prepare h he hn h₃ (by decide : 0 < 4) (by omega) hr (fun _ ↦ h₅)
  have hdim : finrank ℂ A.carrier = s+11 := by
    rw [ha.finrank_sum];simp [block,List.sum_replicate];omega
  obtain ⟨_,_,_,_,_,_,_,_,f⟩ := obtainMain f hs hr hdim
  exact f.finish
end Middle2
end Tail
end Obstruction
end HilbertModality.Binary.Lifting
