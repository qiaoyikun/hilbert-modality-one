import HilbertModality.BinaryCompleteSquare
import HilbertModality.BinaryShortRates

/-! Normalize the pure term and treat the vanishing discriminant. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n e s : ℕ} {a b d : ℂ}
local notation (name := phiBFSqrt) "φ" => algebraMap ℂ A.carrier

namespace Adapt
open Pivot
variable {j i r : ℕ} {U V Q T : A.carrier}

theorem nearSqrt (hn : maximal A^(e+1) = ⊥) (hv : V ∈ series A x) (i : ℕ)
    (hu : IsUnit (1+x^i*V)) :
    ∃ W ∈ series A x, (1+x^i*W)^2 = 1+x^i*V := by
  have hs := series_x A x
  obtain ⟨t,ht,_,he⟩ := series_root hn
    (add_mem (one_mem _) (mul_mem (pow_mem hs _) hv)) hu (by decide : 0 < 2)
  obtain ⟨t,ht,he,hp⟩ : ∃ t ∈ series A x, t^2 = 1+x^i*V ∧ IsUnit (t+1) := by
    have hh : IsUnit (t+1+(-t+1)) := by rw [show t+1+(-t+1) = 2 by ring];exact unit_two A
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh with hh|hh
    · exact ⟨t,ht,he,hh⟩
    exact ⟨-t,neg_mem ht,by rw [neg_sq,he],hh⟩
  obtain ⟨U,hU,_,hu⟩ := inverse (add_mem ht (one_mem _)) hp
  refine ⟨V*U,mul_mem hv hU,?_⟩
  rw [show 1+x^i*(V*U) = t by linear_combination -U*he+(t-1)*hu,he]

theorem powCompare (hn : maximal A^(e+1) = ⊥) (hv : V ∈ series A x) (hu : IsUnit V)
    (h : i ≠ j) : ∃ U ∈ series A x, IsUnit U ∧ U^i = U^j*V := by
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨W,hW,hW',he⟩ := inverse hv hu
    obtain ⟨U,hU,hU',hh⟩ := series_root hn hW hW' (by omega : 0 < j-i)
    refine ⟨U,hU,hU',?_⟩
    calc
      _ = U^i*(U^(j-i)*V) := by rw [hh,mul_comm W,he,mul_one]
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]
  obtain ⟨U,hU,hU',hh⟩ := series_root hn hv hu (by omega : 0 < i-j)
  exact ⟨U,hU,hU',by rw [← hh,← pow_add,Nat.add_sub_of_le h.le]⟩

theorem flatten (hn : maximal A^(e+1) = ⊥) (hx : x ∈ maximal A)
    (hd : d ≠ 0) (hi : 0 < i) (hu : U ∈ series A x) :
    ∃ V ∈ series A x, (1+x^i*V)^2*(φ d+x^i*U) = φ d := by
  let W := φ (d⁻¹)*U
  have hw : W ∈ series A x := mul_mem ((series A x).algebraMap_mem _) hu
  obtain ⟨Q,hq,hQ,he⟩ := inverse (add_mem (one_mem _) (mul_mem (pow_mem (series_x A x) i) hw))
    (unit_add hx isUnit_one hi W)
  have hh : 1+x^i*(-(W*Q)) = Q := by linear_combination -he
  obtain ⟨V,hv,ht⟩ := nearSqrt hn (neg_mem (mul_mem hw hq)) i (by rwa [hh])
  refine ⟨V,hv,?_⟩
  rw [ht,hh]
  have hd' : φ d*W = U := by
    unfold W
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hd,map_one,one_mul]
  linear_combination φ d*he-Q*x^i*hd'
end Adapt

namespace Strip
open Adapt
variable {w U V Q T : A.carrier} {p i j r : ℕ} {t : ℂ}

theorem adjust (f : Base A x y w n s a b) (hr : r ≤ s)
    (hy : y^2 = w+x^r*y+Q) (ht : Res A x T t) :
    let V := 1+x^(s+1-r)*(-2*T)
    let Y := V*y+x^(s+1)*T
    Base A x Y (V^2*w) n s a (b-a*t) ∧
      Y^2 = V^2*w+x^r*Y+(V^2*Q+x^(s+1+r)*(x^(s+1-r)*T^2-T)) := by
  intro V Y
  have hi : 0 < s+1-r := by omega
  refine ⟨f.move (unit_add f.gen.left isUnit_one hi _) (Res.one.sum (Res.vanish _ hi _)) ht,?_⟩
  have hh : x^(s+1) = x^r*x^(s+1-r) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  unfold Y V
  rw [pow_add x (s+1) r,hh]
  linear_combination (1+x^(s+1-r)*(-2*T))^2*hy

theorem monomial (f : Base A x y w n s a b) (h : a = 0 ∨ b = 0)
    (hu : IsUnit U) (hs : U ∈ series A x) (hp : p ≠ 2*r)
    (hd : ∀ D, Leibniz D → D d = 0)
    (hy : y^2 = w+x^r*y+φ d*x^(2*r)+x^p*U) : OneDirection A := by
  obtain ⟨L,hL,hL',he⟩ := powCompare f.cut hs hu hp
  obtain ⟨c,b,f,h⟩ := f.both hL hL' r h
  apply f.rigid h (r := r) (p := 2*r) (j := p) (l := 1) _ hd (fun _ h ↦ h.one)
  rw [mul_pow L x r,mul_pow L x (2*r),mul_pow L x p,he,map_one,
    show L^(2*r) = (L^r)^2 by rw [mul_comm 2,pow_mul]]
  linear_combination (L^r)^2*hy

theorem unequal (f : Base A x y w n s a b) (hr : r ≤ s)
    (hu : IsUnit U) (hs : U ∈ series A x) (hp : p ≠ 2*r) (hl : p < s+1+r)
    (hy : y^2 = w+x^r*y+x^p*U) : OneDirection A := by
  obtain ⟨t,h⟩ := prune a b
  obtain ⟨g,he⟩ := adjust f hr hy (Res.const t)
  let V := 1+x^(s+1-r)*(-2*φ t)
  have hh : 0 < s+1-r := by omega
  have hv : V ∈ series A x := add_mem (one_mem _) (mul_mem (pow_mem (series_x _ _) _)
    (mul_mem (neg_mem (by simpa only [map_ofNat] using (series A x).algebraMap_mem 2))
      ((series A x).algebraMap_mem _)))
  have hV : IsUnit V := unit_add f.gen.left isUnit_one hh _
  let H := x^(s+1-r)*(φ t)^2-φ t
  have hH : H ∈ series A x := sub_mem
    (mul_mem (pow_mem (series_x _ _) _) (pow_mem ((series A x).algebraMap_mem _) _))
    ((series A x).algebraMap_mem _)
  apply monomial g h (unit_add f.gen.left ((hV.pow 2).mul hu) (by omega : 0 < s+1+r-p) H)
    (add_mem (mul_mem (pow_mem hv 2) hs) (mul_mem (pow_mem (series_x _ _) _) hH)) hp
    (d := 0) (fun D _ ↦ map_zero D)
  rw [map_zero,zero_mul,add_zero,mul_add (x^p),← mul_assoc (x^p) (x^(s+1+r-p)),
    ← pow_add,Nat.add_sub_of_le hl.le]
  unfold V H
  linear_combination he

theorem adjustSquare (f : Base A x y w n s a b) (hr : r ≤ s)
    (hy : y^2 = w+x^r*y+Q) (ht : Res A x T t) :
    let V := 1+x^(s+1-r)*(-2*T)
    let Y := V*y+x^(s+1)*T
    Base A x Y (V^2*w) n s a (b-a*t) ∧
      Y^2 = V^2*w+x^r*Y+φ (-1/4)*x^(2*r)+V^2*(Q-φ (-1/4)*x^(2*r)) := by
  obtain ⟨g,he⟩ := adjust f hr hy ht
  refine ⟨g,?_⟩
  have hh : x^(s+1+r) = (x^r)^2*x^(s+1-r) := by
    rw [← pow_mul,← pow_add]
    congr 1;omega
  have hc : 4*φ (-1/4) = -1 := by
    rw [← map_ofNat φ 4,← map_mul,show (4:ℂ)*(-1/4) = -1 by norm_num,map_neg,map_one]
  rw [hh] at he
  rw [show x^(2*r) = (x^r)^2 by rw [mul_comm 2,pow_mul]]
  linear_combination he+(x^(s+1-r)*T-1)*x^(s+1-r)*T*(x^r)^2*hc

theorem discr (f : Base A x y w n s a b) (hr : r ≤ s)
    (hs : U ∈ series A x)
    (hy : y^2 = w+x^r*y+x^(2*r)*(φ (-1/4)+x*U)) : OneDirection A := by
  obtain ⟨t,h⟩ := prune a b
  obtain ⟨g,he⟩ := adjustSquare f hr hy (Res.const t)
  let V := 1+x^(s+1-r)*(-2*φ t)
  have hh : 0 < s+1-r := by omega
  have hv : V ∈ series A x := add_mem (one_mem _) (mul_mem (pow_mem (series_x _ _) _)
    (mul_mem (neg_mem (by simpa only [map_ofNat] using (series A x).algebraMap_mem 2))
      ((series A x).algebraMap_mem _)))
  obtain ⟨i,W,hw,hW,hh⟩ := series_term f.gen.left f.vanish (mul_mem (pow_mem hv 2) hs)
  have hc (D : ℂ →+ ℂ) (hD : Leibniz D) : D (-1/4) = 0 := by
    have he := hD 4 (-1/4)
    rw [show (4:ℂ)*(-1/4) = -1 by norm_num,map_neg,hD.one,show D 4 = 0 from
      ShortPair.natZero hD 4] at he
    linear_combination -1/4*he
  apply monomial g h hw hW (by omega : 2*r+1+i ≠ 2*r) hc (r := r)
  rw [pow_add x (2*r+1),pow_succ x (2*r)]
  unfold V at hh
  linear_combination he+x^(2*r)*x*hh

theorem thin (f : Base A x y w n s a b) (hr : r ≤ s)
    (hd : d-(-1/4) ≠ 0) (hs : U ∈ series A x)
    (hy : y^2 = w+x^r*y+(φ d*x^(2*r)+x^(s+1+r)*U)) :
    ∃ y w b, Base A x y w n s a b ∧ y^2 = w+x^r*y+φ d*x^(2*r) := by
  obtain ⟨V,hv,hh⟩ := flatten f.cut f.gen.left hd (by omega : 0 < s+1-r) hs
  let T := φ (-1/2)*V
  have ht : -2*T = V := by
    unfold T
    rw [← mul_assoc,← map_ofNat φ 2,← map_neg,← map_mul,
      show (-2:ℂ)*(-1/2) = 1 by norm_num,map_one,one_mul]
  obtain ⟨t,W,_,hw⟩ := split_series (show T ∈ series A x from
    mul_mem ((series A x).algebraMap_mem _) hv)
  obtain ⟨g,he⟩ := adjustSquare f hr hy (t := t) (T := T) (by
    intro z hz;rw [hw];linear_combination W*hz)
  rw [ht] at g he
  rw [map_sub] at hh
  rw [show x^(s+1+r) = x^(2*r)*x^(s+1-r) by rw [← pow_add];congr 1;omega] at he
  exact ⟨_,_,_,g,by linear_combination he+x^(2*r)*hh⟩

theorem Base.trivial (f : Base A x y w n s a b)
    (hy : y^2 = w+x^r*y) (hr : r ≤ s) : OneDirection A := by
  have hh : (2*↑r-↑n : ℂ) ≠ 0 ∨ (3*↑r-(↑n+s+1) : ℂ) ≠ 0 := by
    contrapose! hr
    obtain ⟨h₁,h₂⟩ := hr
    have : (r : ℂ) = ↑s+1 := by linear_combination -h₁+h₂
    have : r = s+1 := by exact_mod_cast this
    omega
  apply twoWeights a b _ _ hh
  intro D hD F ha hb
  apply f.diagonal (r := r) (c := 1) (d := 0) (p := 0) (l := 0) (j := 0)
    (by simpa using hy) hD F (r*F)
  · linear_combination ha
  · linear_combination hb
  all_goals simp [hD.one]

theorem high (f : Base A x y w n s a b) (hr : r ≤ s)
    (hs : U ∈ series A x) (hp : s+1+r ≤ p)
    (hy : y^2 = w+x^r*y+x^p*U) : OneDirection A := by
  obtain ⟨y,w,b,h,he⟩ := thin f hr (d := 0) (by norm_num)
    (mul_mem (pow_mem (series_x A x) (p-(s+1+r))) hs) (by
      rw [← mul_assoc (x^(s+1+r)),← pow_add,Nat.add_sub_of_le hp,map_zero,zero_mul,
        zero_add];exact hy)
  exact h.trivial (r := r) (by simpa using he) hr
end Strip
end HilbertModality.Binary.Lifting
