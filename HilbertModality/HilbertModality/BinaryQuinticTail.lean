import HilbertModality.BinaryPowersChoice
import HilbertModality.BinaryQuarticTop

/-! The five degree-five relations and a lift for every repeated scalar tail. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e s : ℕ} {D : ℂ →+ ℂ} {a b c d l : ℂ}
local notation (name := phiUDFive) "φ" => algebraMap ℂ A.carrier

structure Fifth (A : LocalModel) (x y : A.carrier) (e : ℕ) (l a b c d : ℂ) : Prop where
  gen : Gen A x y
  cut : maximal A^(e+1) = ⊥
  large : 6 ≤ e
  dim : finrank ℂ A.carrier = (e+1)+10
  h₀ : x^4*y = algebraMap ℂ A.carrier l*x^e
  h₁ : x^3*y^2 = algebraMap ℂ A.carrier a*x^e
  h₂ : x^2*y^3 = algebraMap ℂ A.carrier b*x^e
  h₃ : x*y^4 = algebraMap ℂ A.carrier c*x^e
  h₄ : y^5 = algebraMap ℂ A.carrier d*x^e

abbrev Long (s : ℕ) := [1,2,3,4,5] ++ block 1 (s+2)

theorem fifth (ha : HasHilbert A (Long s)) : ∃ x y a b c d, Fifth A x y (s+6) 0 a b c d := by
  have hd : lastDegree (Long s) = s+6 := by simp [Long,lastDegree,block]
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [hd] at hn he
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨t,_,ht⟩ := choosePower h he 1 one_ne_zero
  let u := y+φ t*x
  have hu := genAdd h.swap (φ t)
  have hv : u^5 ∉ maximal A^6 := by
    intro h
    apply ht
    rw [show s+6 = 5+(s+1) by omega,pow_add]
    have hh : u^5*u^(s+1) ∈ maximal A^(s+6+1) := by
      rw [show s+6+1 = 6+(s+1) by omega,pow_add]
      exact Ideal.mul_mem_mul h (Ideal.pow_mem_pow hu.left _)
    rwa [hn,Ideal.mem_bot] at hh
  have hp := Scalar.principal (d := 4) hu.left hn (show layerRank A 5 = 1 by
    rw [ha.2.2.2];rfl) hv
  obtain ⟨v,hg,hm⟩ := Scalar.shear (d := 4) hu hp
  have hr : finrank ℂ (powerSpace A (s+6)) = 1 := by
    rw [ha.power_rank]
    rw [show s+6 = ([1,2,3,4,5] : HF).length+(s+1) by simp;omega,Long,List.drop_append]
    simp [block,List.drop_replicate,List.sum_replicate]
  have mon {w} (hw : w ∈ maximal A^5) (hz : u*w = 0) : ∃ a : ℂ, w = φ a*u^(s+6) := by
    obtain ⟨a,ha⟩ := proportional hr (Ideal.pow_mem_pow hu.left _) ht
      (Scalar.in_top (d := 4) hu.left (by omega) (Scalar.powers hg hp hm) ht hw hz)
    exact ⟨a,ha.symm⟩
  have hy := (hg.vanish hn).2
  obtain ⟨a,ha'⟩ := mon (mixed hg 3 2) (by linear_combination v*hm)
  obtain ⟨b,hb⟩ := mon (mixed hg 2 3) (by linear_combination v*ha'+φ a*hy)
  obtain ⟨c,hc⟩ := mon (show u*v^4 ∈ maximal A^5 by simpa using mixed hg 1 4)
    (by linear_combination v*hb+φ b*hy)
  obtain ⟨d,hh⟩ := mon (Ideal.pow_mem_pow hg.right 5) (by linear_combination v*hc+φ c*hy)
  refine ⟨_,_,a,b,c,d,hg,hn,by omega,?_,by simpa using hm,ha',hb,hc,hh⟩
  rw [ha.finrank_sum]
  simp [Long,block,List.sum_replicate]
  omega

namespace Fifth
variable (h : Fifth A x y e l a b c d)
include h

theorem higher :
    x^5*y = 0 ∧ x^4*y^2 = 0 ∧ x^3*y^3 = 0 ∧ x^2*y^4 = 0 ∧ x*y^5 = 0 ∧ y^6 = 0 := by
  have hx := (h.gen.vanish h.cut).1
  have hy := (h.gen.vanish h.cut).2
  rw [pow_succ] at hx
  exact ⟨by linear_combination x*h.h₀+φ l*hx,
    by linear_combination y*h.h₀+φ l*hy,
    by linear_combination y*h.h₁+φ a*hy,
    by linear_combination y*h.h₂+φ b*hy,
    by linear_combination y*h.h₃+φ c*hy,
    by linear_combination y*h.h₄+φ d*hy⟩

theorem same (t : ℂ) : (x+φ t*y)^e = x^e := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.higher
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.large
  rw [hk]
  clear hk
  induction k with
  | zero =>
    linear_combination 6*φ t*h₁ + 15*φ t^2*h₂ + 20*φ t^3*h₃ + 15*φ t^4*h₄ +
      6*φ t^5*h₅ + φ t^6*h₆
  | succ k ih =>
    have hv : x^(6+k)*y = 0 := by
      rw [show 6+k = k+1+5 by omega,pow_add,mul_assoc,h₁,mul_zero]
    rw [← Nat.add_assoc,pow_succ,pow_succ,ih]
    linear_combination φ t*hv

theorem shear (t : ℂ) :
    Fifth A (x+φ t*y) y e (l+4*t*a+6*t^2*b+4*t^3*c+t^4*d)
      (a+3*t*b+3*t^2*c+t^3*d) (b+2*t*c+t^2*d) (c+t*d) d := by
  refine ⟨genAdd h.gen _,h.cut,h.large,h.dim,?_,?_,?_,?_,?_⟩
  all_goals rw [h.same];try simp only [map_add,map_mul,map_pow,map_ofNat]
  · linear_combination h.h₀+4*φ t*h.h₁+6*φ t^2*h.h₂+4*φ t^3*h.h₃+φ t^4*h.h₄
  · linear_combination h.h₁+3*φ t*h.h₂+3*φ t^2*h.h₃+φ t^3*h.h₄
  · linear_combination h.h₂+2*φ t*h.h₃+φ t^2*h.h₄
  · linear_combination h.h₃+φ t*h.h₄
  exact h.h₄

end Fifth

theorem size5 {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y : R}
    (hn : X^(e+1) = 0) (h₀ : X^4*Y = ψ l*X^e) (h₁ : X^3*Y^2 = ψ a*X^e)
    (h₂ : X^2*Y^3 = ψ b*X^e) (h₃ : X*Y^4 = ψ c*X^e) (h₄ : Y^5 = ψ d*X^e) :
    BoundSize ψ {X,Y} ((e+1)+10) := by
  let len : Fin 5 → ℕ := ![e+1,4,3,2,1]
  let col : Fin 5 → R := ![1,Y,Y^2,Y^3,Y^4]
  have hh : Known ψ X len col (X^e) := .pure 0 rfl (Nat.lt_succ_self _)
  refine columns ψ X Y len col (by simp [Fin.sum_univ_succ,len])
    (.start 0 (Nat.succ_pos _)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^(e+1)*1)
      rw [hn,zero_mul];exact .zero
    · change Known _ _ _ _ (X^4*Y)
      rw [h₀];exact .mul _ hh
    · change Known _ _ _ _ (X^3*Y^2)
      rw [h₁];exact .mul _ hh
    · change Known _ _ _ _ (X^2*Y^3)
      rw [h₂];exact .mul _ hh
    change Known _ _ _ _ (X^1*Y^4)
    rw [pow_one,h₃];exact .mul _ hh
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1)
    rw [mul_one];exact .start 1 (by simp [len])
  · change Known _ _ _ _ (Y*Y)
    rw [← sq];exact .start 2 (by simp [len])
  · change Known _ _ _ _ (Y*Y^2)
    rw [← pow_succ'];exact .start 3 (by simp [len])
  · change Known _ _ _ _ (Y*Y^3)
    rw [← pow_succ'];exact .start 4 (by simp [len])
  change Known _ _ _ _ (Y*Y^4)
  rw [← pow_succ',h₄];exact .mul _ hh

theorem ignore {p u v : A.carrier} {i j : ℕ} (h : x^i*y^j*p = 0) :
    (tau A x u)^i*(tau A y (v+p))^(j+1) = (tau A x u)^i*(tau A y v)^(j+1) := by
  apply TrivSqZeroExt.ext
  · simp
  simp only [snd_mul,snd_pow,fst_pow,tau_fst,tau_snd,smul_eq_mul,nsmul_eq_mul,
    Nat.pred_succ]
  linear_combination ↑(j+1)*h

theorem shifted (hD : Leibniz D) (u v : ℂ) {i j : ℕ} {p : A.carrier}
    (h : x^i*y^(j+1) = φ a*x^e) (hd : D a = (i*u+(↑j+1)*v-e*u)*a)
    (hp : x^i*y^j*p = 0) :
    (tau A x (φ u*x))^i*(tau A y (φ v*y+p))^(j+1) = twisted A hD a*(tau A x (φ u*x))^e := by
  rw [ignore hp,rad x u e]
  exact liftProduct hD _ _ _ h (by simpa using hd)

theorem Fifth.finish (h : Fifth A x y e l a b c d) (hh : c = 0 ∨ d = 0) :
    OneDirection A := by
  apply four_rates a b c d hh
  intro D hD p q ha hb hc hd
  have hn : (5:ℂ)-e ≠ 0 := by
    have hi := h.large
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : 5 ≠ e))
  let u := (p-2*q)/(5-e)
  let v := u+q
  have hu : 5*u-e*u = p-2*q := by rw [← sub_mul,mul_comm];exact div_mul_cancel₀ _ hn
  let r := D l - (4*u+v-e*u)*l
  let P := φ r*x^(e-4)
  have hp : x^4*P = φ r*x^e := by
    rw [show P = φ r*x^(e-4) from rfl,mul_left_comm,← pow_add,Nat.add_sub_of_le
      (show 4 ≤ e from le_trans (by decide) h.large)]
  obtain ⟨w,hw⟩ : ∃ w, P = w*x^2 := by
    refine ⟨φ r*x^(e-6),?_⟩
    rw [mul_assoc,← pow_add,show e-6+2 = e-4 by have := h.large;omega]
  obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := h.higher
  apply binary h.gen h.cut h.dim hD (φ u*x) (φ v*y+P)
  refine size5 _ (l := l) (a := a) (b := b) (c := c) (d := d) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [rad,(h.gen.vanish h.cut).1,mul_zero];rfl
  · rw [rad,rad x u e]
    refine TrivSqZeroExt.ext h.h₀ ?_
    change x^4*(φ v*y+P)+φ (↑(4:ℕ)*u)*x^4*y = φ l*(φ (e*u)*x^e)+φ (D l)*x^e
    unfold r at hp
    simp only [map_mul,map_add,map_sub,map_natCast,map_ofNat,Nat.cast_ofNat] at hp ⊢
    linear_combination (4*φ u+φ v)*h.h₀+hp
  · apply shifted (j := 1) hD _ _ h.h₁
    · norm_num;rw [ha];unfold v;linear_combination -a*hu
    rw [hw];linear_combination w*h₁
  · apply shifted (j := 2) hD _ _ h.h₂
    · norm_num;rw [hb];unfold v;linear_combination -b*hu
    rw [hw];linear_combination w*h₂
  · have hr := shifted (x := x) (y := y) (i := 1) (j := 3) (a := c) (p := P) (e := e)
      hD u v (by simpa using h.h₃) (by norm_num;rw [hc];unfold v;linear_combination -c*hu)
      (by rw [hw];linear_combination w*h₃)
    simpa only [pow_one] using hr
  have hr := shifted (x := x) (y := y) (i := 0) (j := 4) (a := d) (p := P) (e := e)
    hD u v (by simpa using h.h₄) (by norm_num;rw [hd];unfold v;linear_combination -d*hu)
    (by rw [hw];linear_combination w*h₄)
  simpa only [pow_zero,one_mul] using hr

theorem long (s : ℕ) : ModalityAtMost (Long s) 1 := by
  apply intrinsic
  intro A ha
  obtain ⟨x,y,a,b,c,d,h⟩ := fifth ha
  by_cases hd : d = 0
  · exact h.finish (.inr hd)
  exact (h.shear (-c/d)).finish (.inl (by field_simp))
end HilbertModality.Binary.Lifting
