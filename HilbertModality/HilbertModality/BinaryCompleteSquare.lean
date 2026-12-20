import HilbertModality.BinaryStringLift

/-! Complete the square where possible and normalize the remaining mixed term. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n s : ℕ} {a b : ℂ}
local notation (name := phiBTRates) "φ" => algebraMap ℂ A.carrier

namespace Strip
open Adapt
variable {w U V C T : A.carrier} {p r : ℕ} {v t : ℂ}

theorem twoWeights (a b α β : ℂ) (h : α ≠ 0 ∨ β ≠ 0)
    (step : ∀ D, Leibniz D → ∀ F : ℂ, D a = α*F*a → D b = β*F*b → Lifts A D) :
    OneDirection A := by
  by_cases ha : a = 0
  · apply oneParameter b
    intro D hD hb
    apply step D hD 0 <;> simp [ha,hb]
  by_cases hb : b = 0
  · apply oneParameter a
    intro D hD ha
    apply step D hD 0 <;> simp [ha,hb]
  apply twoRates (atRate a) (atRate b) (α*a) (β*b) (by simpa [ha,hb] using h)
  intro D hD F h₁ h₂
  rw [atRate_apply] at h₁ h₂
  exact step D hD F (by linear_combination h₁) (by linear_combination h₂)

theorem weights (p n s : ℕ) (hs : n ≠ 2*s+2) :
    (↑p-↑n : ℂ) ≠ 0 ∨ (3*(↑p/2)-(↑n+s+1) : ℂ) ≠ 0 := by
  by_cases h : p = n
  · subst p
    right
    intro he
    apply hs
    have : (n : ℂ) = 2*↑s+2 := by linear_combination 2*he
    exact_mod_cast this
  left
  exact sub_ne_zero.mpr (by exact_mod_cast h)

theorem Base.noCross (f : Base A x y w n s a b) (hs : n ≠ 2*s+2)
    (hv : V ∈ series A x) (hy : y^2 = w+x^p*V) : OneDirection A := by
  obtain ⟨i,U,hu,hU,rfl⟩ := series_term f.gen.left f.vanish hv
  obtain ⟨Q,hq,hq',hh⟩ := inverse hU hu
  obtain ⟨t,ht,ht',ht''⟩ := series_root f.cut hq hq' (by decide : 0 < 2)
  obtain ⟨a,b,f⟩ := f.scale ht ht'
  have he : (t*y)^2 = t^2*w+φ 0*(x^0*(t*y))+φ 1*x^(p+i)+φ 0*x^0 := by
    rw [mul_pow,hy,ht'',map_zero,map_one,pow_add]
    linear_combination x^p*x^i*hh
  apply twoWeights a b _ _ (weights (p+i) n s hs)
  intro D hD F ha hb
  apply f.diagonal he hD F (↑(p+i)*F/2)
  · linear_combination ha
  · linear_combination hb
  · simp
  · rw [hD.one];ring
  simp

theorem Base.squareEnd (f : Base A x y w n s a b) (hr : 1 ≤ r)
    (hy : y^2 = w+x^r*U*y+x^(s+1)*V) : x^n*y^2 = V*x^(n+s+1) := by
  have hh := f.mix (by omega : n < n+r)
  rw [pow_add] at hh
  rw [pow_succ x (n+s),pow_add x n s]
  linear_combination x^n*hy+f.out (by have := f.big;omega : 0 < n)+U*hh

theorem Base.absorb (f : Base A x y w n s a b) (ht : Res A x T t)
    (hh : x^n*y^2 = φ v*x^(n+s+1)) :
    Base A x y (w+x^n*T*y) n s a (b+t*v) := by
  refine ⟨f.gen,f.big,f.cut,f.dim,f.cross,?_,?_⟩
  · have h := f.cross
    rw [pow_succ] at h
    linear_combination f.kill+T*h
  rw [map_add,map_mul]
  linear_combination f.prod+T*hh+φ v*f.top ht

theorem Base.late (f : Base A x y w n s a b) (hs : n ≠ 2*s+2)
    (hu : U ∈ series A x) (hv : V ∈ series A x)
    (hy : y^2 = w+x^n*U*y+x^(s+1)*V) : OneDirection A := by
  obtain ⟨u,W,_,he⟩ := split_series hu
  obtain ⟨v,T,_,hh⟩ := split_series hv
  have hU : Res A x U u := by intro z hz;rw [he];linear_combination W*hz
  have hV : Res A x V v := by intro z hz;rw [hh];linear_combination T*hz
  have ht := f.squareEnd (by have := f.big;omega) hy
  rw [f.top hV] at ht
  exact (f.absorb hU ht).noCross hs hv hy

theorem Base.complete (f : Base A x y w n s a b) (hs : n ≠ 2*s+2)
    (hu : U ∈ series A x) (hv : V ∈ series A x)
    (hy : y^2 = w+x^(s+1)*U*y+x^(s+1)*V) : OneDirection A := by
  let T := φ (-1/2)*U
  have ht : T ∈ series A x := mul_mem ((series A x).algebraMap_mem _) hu
  have he : 2*T = -U := by
    unfold T
    rw [← mul_assoc,← map_ofNat φ 2,← map_mul,show (2:ℂ)*(-1/2) = -1 by norm_num,
      map_neg,map_one,neg_one_mul]
  obtain ⟨_,h⟩ := f.shear ht
  apply h.noCross (p := s+1) hs (add_mem hv (mul_mem (pow_mem (series_x _ _) (s+1)) (pow_mem ht 2)))
  linear_combination hy+x^(s+1)*y*he

theorem reduce (f : Base A x y w n s a b) (hs : n ≠ 2*s+2)
    (hc : C ∈ series A x) (hv : V ∈ series A x)
    (hy : y^2 = w+x*C*y+x^max 2 (s+1)*V)
    (step : ∀ {x y w a b r U}, Base A x y w n s a b → 1 ≤ r → r ≤ s → r < n →
      U ∈ series A x → y^2 = w+x^r*y+x^(s+1)*U → OneDirection A) : OneDirection A := by
  obtain ⟨i,U,hU,hu,rfl⟩ := series_term f.gen.left f.vanish hc
  let r := i+1
  let T := x^(max 2 (s+1)-(s+1))*V
  have ht : T ∈ series A x := mul_mem (pow_mem (series_x _ _) _) hv
  have he : y^2 = w+x^r*U*y+x^(s+1)*T := by
    unfold r T
    rw [← mul_assoc (x^(s+1)),← pow_add,Nat.add_sub_of_le (le_max_right _ _),pow_succ x i]
    linear_combination hy
  by_cases hl : s < r
  · apply f.complete hs (mul_mem (pow_mem (series_x _ _) (r-(s+1))) hu) ht
    rw [← mul_assoc (x^(s+1)),← pow_add,Nat.add_sub_of_le hl]
    exact he
  by_cases hn : n ≤ r
  · apply f.late hs (mul_mem (pow_mem (series_x _ _) (r-n)) hu) ht
    rw [← mul_assoc (x^n),← pow_add,Nat.add_sub_of_le hn]
    exact he
  obtain ⟨Q,hq,hQ,h₀⟩ := inverse hu hU
  obtain ⟨a,b,g⟩ := f.scale hq hQ
  apply step g (r := r) (by unfold r;omega) (by omega) (by omega) (mul_mem (pow_mem hq 2) ht)
  linear_combination Q^2*he+x^r*Q*y*h₀
end Strip
end HilbertModality.Binary.Lifting
