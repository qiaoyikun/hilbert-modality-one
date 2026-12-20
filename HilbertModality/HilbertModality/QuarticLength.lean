import HilbertModality.QuarticPair
import HilbertModality.BinaryStaircase

/-! Lift derivations in the simple and double factor cases at all lengths. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {D : ℂ →+ ℂ} {a : ℂ}
local notation (name := phiUTLengths) "φ" => algebraMap ℂ A.carrier

theorem stops {X Y : Thick A} (hn : maximal A^(e+1) = ⊥) (hx : Deep A 1 X) (hy : Deep A 1 Y) :
    Stops X Y e := by
  intro i j hij
  have hv := (hx.pow i).mul (hy.pow j)
  have hh : maximal A^(i+j) = ⊥ := bot_unique ((Ideal.pow_le_pow_right hij).trans hn.le)
  rw [Deep,hh,Ideal.mem_bot,Ideal.mem_bot] at hv
  exact TrivSqZeroExt.ext hv.1 hv.2

def idle (A : LocalModel) : A.carrier →+* Thick A where
  toFun x := tau A x 0
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := TrivSqZeroExt.ext rfl (by simp)
  map_mul' x y := TrivSqZeroExt.ext rfl (by simp)

theorem scalar (hD : Leibniz D) (ha : D a = 0) : idle A (φ a) = twisted A hD a := by
  change tau A _ _ = tau A _ (φ (D a))
  rw [ha,map_zero]

structure Length (A : LocalModel) (e : ℕ) : Prop where
  cut : maximal A^(e+1) = ⊥
  large : 4 ≤ e
  dim : finrank ℂ A.carrier = 4*e-2

theorem simple (h : Gen A x y) (hr : Simple A x y) (he : Length A e) : OneDirection A := by
  obtain ⟨x,y,p,q,k,a,h,hh⟩ := simpleNormal h hr he.cut
  apply oneParameter a
  intro D hD ha
  have hd : finrank ℂ A.carrier = cardinal e 1 3 := by
    rw [he.dim]
    simp [cardinal,Fin.sum_univ_succ]
    have := he.large
    omega
  apply binary h he.cut hd hD 0 0
  let X := idle A x
  let Y := idle A y
  refine bounded (C := fun _ j ↦ j)
    (stops he.cut (Deep.start h.left (Ideal.zero_mem _))
      (Deep.start h.right (Ideal.zero_mem _))) ?_
  let K := Descending (twisted A hD) X Y 1 3 e (fun _ j ↦ j)
  have ht (i j : ℕ) (hj : j < 3) : K (X^(i+1)*Y^j) :=
    .term _ _ (by intros;omega)
  have hl (i : ℕ) : K (X^(i+1)) := by simpa only [pow_zero,mul_one] using ht i 0 (by decide)
  have hv : K (X^(p+1)*Y) := by simpa only [pow_one] using ht p 1 (by decide)
  have hw := congrArg (idle A) hh
  simp only [map_mul,map_add,map_pow,scalar hD ha] at hw
  change K (X^1*Y^3)
  have hs : X^1*Y^3 = X^(p+1)*Y+X^(q+1)+twisted A hD a*X^(k+1) := by
    unfold X Y
    simp only [pow_succ]
    linear_combination hw
  rw [hs]
  exact .add (.add hv (hl q)) (.mul _ (hl k))

theorem double (h : Gen A x y) (hr : x^2*y^2 ∈ maximal A^5)
    (he : Length A e) : OneDirection A := by
  obtain ⟨x,y,p,q,h,hp,hq,hh⟩ := pair h he.cut hr
  apply oneParameter 0
  intro D hD _
  have hd : finrank ℂ A.carrier = cardinal e 2 2 := by
    rw [he.dim]
    simp [cardinal,Fin.sum_univ_succ]
    have := he.large
    omega
  apply binary h he.cut hd hD 0 0
  let X := idle A x
  let Y := idle A y
  refine bounded (C := fun i j ↦ e+1-(i+j))
    (stops he.cut (Deep.start h.left (Ideal.zero_mem _))
      (Deep.start h.right (Ideal.zero_mem _))) ?_
  let K := Descending (twisted A hD) X Y 2 2 e (fun i j ↦ e+1-(i+j))
  have hx : K (X^p*Y^0) := .term _ _ (by intros;omega)
  have hy : K (X^0*Y^q) := .term _ _ (by intros;omega)
  have hw := congrArg (idle A) hh
  simp only [map_mul,map_add,map_pow] at hw
  change K (X^2*Y^2)
  rw [show X^2*Y^2 = X^p+Y^q from hw]
  simpa using hx.add hy
end HilbertModality.Binary.Four
