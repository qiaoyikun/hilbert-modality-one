import HilbertModality.BinaryMixedTerm

/-! Endpoint weights and changes at the last mixed power. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n s : ℕ} {a b d : ℂ}
local notation (name := phiBTRange) "φ" => algebraMap ℂ A.carrier

namespace Strip
open Adapt
variable {w U V P Q : A.carrier} {r : ℕ} {u v : ℂ}

theorem noResonance (h : bRange (n+1) s = true) (hn : 3 ≤ n) : n ≠ 2*s+2 := by
  simp only [bRange,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false,beq_iff_eq,beq_eq_false_iff_ne,decide_eq_true_eq] at h
  omega

structure Branch (n s r : ℕ) : Prop where
  tests : bRange (n+1) s = true
  large : 3 ≤ n
  pos : 1 ≤ r
  short : r < n
  least : r ≤ s
  most : s+1 ≤ 2*r

theorem Branch.split (h : Branch n s r) :
    (n = r+1 ∧ 2 ≤ r) ∨ (s = r ∧ (r = 1 ∨ r = 2 ∧ 5 ≤ n)) ∨
    (3 ≤ r ∧ n = r+2 ∧ s+1 = 2*r) := by
  obtain ⟨h,_,_,_,_,_⟩ := h
  simp only [bRange,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false,beq_iff_eq,beq_eq_false_iff_ne,decide_eq_true_eq] at h
  omega

theorem Branch.first (h : Branch n s r) : (2*↑r-↑n : ℂ) ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (by have := h.split;obtain ⟨_,_,_,_,_,_⟩ := h;omega : 2*r ≠ n)

theorem Branch.second (h : Branch n s r) : (3*↑r-(↑n+s+1) : ℂ) ≠ 0 := by
  apply sub_ne_zero.mpr
  obtain ⟨h,_,_,_,_,_⟩ := h
  simp only [bRange,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false,beq_iff_eq,beq_eq_false_iff_ne,decide_eq_true_eq] at h
  exact_mod_cast (by omega : 3*r ≠ n+s+1)

theorem choice (ha : (2*↑r-↑n : ℂ) ≠ 0) (hb : (3*↑r-(↑n+s+1) : ℂ) ≠ 0)
    (h : a = 0 ∨ b = 0 ∨ u ≠ 0) (D : ℂ →+ ℂ) :
    ∃ F t : ℂ, D a = (2*(↑r*F)-↑n*F)*a ∧
      D b = (3*(↑r*F)-(↑n+s+1)*F)*b+u*t := by
  by_cases ha' : a = 0
  · refine ⟨rate b D/(3*↑r-(↑n+s+1)),0,by simp [ha'],?_⟩
    rw [show ∀ F : ℂ, 3*(↑r*F)-(↑n+s+1)*F = (3*↑r-(↑n+s+1))*F by intro;ring,
      mul_div_cancel₀ _ hb,recover,mul_zero,add_zero]
  let F := rate a D/(2*↑r-↑n)
  have hh : D a = (2*(↑r*F)-↑n*F)*a := by
    rw [show 2*(↑r*F)-↑n*F = (2*↑r-↑n)*F by ring]
    unfold F
    rw [mul_div_cancel₀ _ ha,recover]
  rcases h.resolve_left ha' with rfl|hu
  · exact ⟨F,0,hh,by simp⟩
  exact ⟨F,(D b-(3*(↑r*F)-(↑n+s+1)*F)*b)/u,hh,by rw [mul_div_cancel₀ _ hu];ring⟩

theorem homogeneous (f : Base A x y w n s a b) (h : Branch n s r)
    (hy : y^2 = w+x^r*y+φ d*x^(2*r)) (u : ℂ) (hu : a = 0 ∨ b = 0 ∨ u ≠ 0)
    (step : ∀ t : ℂ, ∃ S T W : A.carrier, x^(n+s)*S = 0 ∧
      x^(n+1)*T+(↑n+1)*x^n*S*y = 0 ∧ x*W+S*w = 0 ∧
      y*W+T*w = φ a*(x^n*T+vel x S n*y)+φ (u*t)*x^(n+s+1) ∧
      2*y*T = W+(x^r*T+vel x S r*y)+φ d*vel x S (2*r)) :
    OneDirection A := by
  apply oneParameter d
  intro D hD hd
  obtain ⟨F,t,ha,hb⟩ := choice h.first h.second hu D
  obtain ⟨S,T,W,hz,h₁,h₂,h₃,h₄⟩ := step t
  apply f.lift (c := 1) (d := d) (r := r) (p := 2*r) (l := 0) (j := 0)
    (by simpa using hy) hD F (r*F) (u*t) 0 ha hb _ _ _ S T W hz h₁ h₂ h₃
  · simpa using h₄
  · simp [hD.one]
  · rw [hd,Nat.cast_mul,Nat.cast_ofNat];ring
  simp

theorem tip (f : Base A x y w n s a b) (h : Branch n s r)
    (hy : y^2 = w+x^r*y+φ d*x^(2*r)) (he : s+1 = 2*r)
    (hd : d ≠ 0) : OneDirection A := by
  apply homogeneous f h hy (3*a*d) (by simp [hd];tauto)
  intro t
  have hw := f.out (by have := f.big;omega : 0 < n)
  have hr := f.out h.pos
  have hm : x^n*y^2 = φ d*x^(n+s+1) := f.squareEnd (U := 1) h.pos (by
    rw [he,mul_one,mul_comm (x^(2*r))];exact hy)
  have hl : y*(y*w) = φ a*φ d*x^(n+s+1) := by
    linear_combination y*f.prod+φ a*hm+φ b*f.mix (i := n+s+1) (by omega)
  have hh : w^2 = φ a*φ d*x^(n+s+1) := by
    linear_combination hl-w*hy-y*hr-φ d*f.out (by have := h.pos;omega : 0 < 2*r)
  refine ⟨0,φ t*w,2*φ t*y*w,by simp,?_,?_,?_,?_⟩
  · simp only [mul_zero,zero_mul,add_zero]
    linear_combination φ t*f.out (i := n+1) (by omega)
  · linear_combination 2*φ t*y*f.kill
  · simp only [map_mul,map_ofNat,vel_zero]
    linear_combination 2*φ t*hl+φ t*hh-φ a*φ t*hw
  simp only [vel_zero]
  linear_combination -φ t*hr

theorem last (f : Base A x y w n s a b) (h : Branch n s r)
    (hy : y^2 = w+x^r*y+φ d*x^(2*r)) (he : s+1 < 2*r)
    (hn : n = r+1) (hd : d ≠ 0) : OneDirection A := by
  apply homogeneous f h hy (-a) (by simp;tauto)
  intro t
  let q := t/(2*d)
  let L := φ q*x^(s+1-r)
  let P := φ t*x^(s+1)
  let W := (2*φ t+φ q)*(x^(s+1)*y)
  have hs := h.least
  have hp := h.pos
  have hq : 2*φ d*φ q = φ t := by
    rw [← map_ofNat φ 2,← map_mul,← map_mul,mul_div_cancel₀ _ (by simp [hd] : 2*d ≠ 0)]
  have hL : x^r*L = φ q*x^(s+1) := by
    unfold L;rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)]
  have hW : x*W = 0 := by
    unfold W;rw [mul_left_comm,← mul_assoc x,← pow_succ',f.mix (by omega),mul_zero]
  have hz : x^(s+1)*y^2 = 0 := by
    have hh := f.mix (by omega : n < s+1+r)
    have hv := f.pure (by omega : n+s+2 ≤ s+1+2*r)
    rw [pow_add] at hh hv
    linear_combination x^(s+1)*hy+f.out (i := s+1) (by omega)+hh+φ d*hv
  have hw : L*w = 0 := by
    unfold L;rw [mul_assoc,f.out (by omega),mul_zero]
  have hn' : x^n*(L*y+P) = φ t*x^(n+s+1) := by
    unfold L P
    rw [mul_add,mul_left_comm _ (φ t),← pow_add,show n+(s+1) = n+s+1 by omega]
    have hh := f.mix (by omega : n < n+(s+1-r))
    rw [pow_add] at hh
    linear_combination φ q*hh
  refine ⟨0,L*y+P,W,by simp,?_,by simp [hW],?_,?_⟩
  · rw [pow_succ',mul_assoc x,hn',mul_left_comm,← pow_succ',f.vanish];ring
  · rw [hn',vel_zero,map_mul,map_neg]
    unfold W P
    linear_combination (2*φ t+φ q)*hz+y*hw+φ t*f.out (i := s+1) (by omega)
  rw [vel_zero,vel_zero]
  rw [show x^(2*r) = (x^r)^2 by rw [mul_comm 2,pow_mul]] at hy
  unfold P W
  linear_combination 2*L*hy+2*hw+(y+2*φ d*x^r)*hL+x^r*x^(s+1)*hq

theorem discard (f : Base A x y w n s a b) (h : Branch n s r)
    (hv : Res A x V v) (he : x^n*y^2 = φ u*x^(n+s+1))
    (hy : y^2 = w+x^r*y+Q) :
    let L := 1+x^(n-r)*V
    ∃ W, Base A x (L*y) W n s a (b+v*u) ∧ (L*y)^2 = W+x^r*(L*y)+L^2*Q := by
  intro L
  have hr := h.short
  have hl : IsUnit L := unit_add f.gen.left isUnit_one (by omega) V
  have hl' : Res A x L 1 := Res.one.sum (Res.vanish _ (by omega) V)
  have g : Base A x (L*y) (L^2*w) n s a b := by
    simpa using f.move hl hl' Res.zero
  have hh : x^n*(L*y)^2 = φ u*x^(n+s+1) := by
    rw [mul_pow,mul_left_comm,he,mul_left_comm,f.top (hl'.pow 2),one_pow,map_one,one_mul]
  refine ⟨_,g.absorb hv hh,?_⟩
  have ht : x^r*(L-1) = x^n*V := by
    unfold L;rw [add_sub_cancel_left,← mul_assoc,← pow_add,Nat.add_sub_of_le hr.le]
  linear_combination L^2*hy+L*y*ht

theorem normalizeLast (f : Base A x y w n s a b) (h : Branch n s r)
    (hn : n = r+1) (hd : d ≠ 0) (hu : U ∈ series A x)
    (hy : y^2 = w+x^r*y+x^(2*r)*(φ d+x*U)) : OneDirection A := by
  have hs := h.most
  let P := x^(2*r-(s+1))*(φ d+x*U)
  have hp : P ∈ series A x := mul_mem (pow_mem (series_x _ _) _)
    (add_mem ((series A x).algebraMap_mem _) (mul_mem (series_x _ _) hu))
  have hh := f.squareEnd (U := 1) (V := P) h.pos (by
    unfold P
    rw [mul_one,← mul_assoc (x^(s+1)),← pow_add,Nat.add_sub_of_le hs];exact hy)
  obtain ⟨u,T,_,ht⟩ := split_series hp
  have ht' : Res A x P u := by intro z hz;rw [ht];linear_combination T*hz
  rw [f.top ht'] at hh
  obtain ⟨V,hv,he⟩ := flatten f.cut f.gen.left hd (by decide : 0 < 1) hu
  obtain ⟨v,R,_,hr⟩ := split_series hv
  have hv' : Res A x V v := by intro z hz;rw [hr];linear_combination R*hz
  obtain ⟨W,g,hw⟩ := discard f h hv' hh hy
  rw [pow_one] at he
  rw [show (1+x^(n-r)*V)^2*(x^(2*r)*(φ d+x*U)) = φ d*x^(2*r) by
    rw [show n-r = 1 by omega,mul_left_comm,pow_one,he,mul_comm]] at hw
  rcases eq_or_lt_of_le hs with he|he
  · exact tip g h hw he hd
  exact last g h hw he hn hd
end Strip
end HilbertModality.Binary.Lifting
