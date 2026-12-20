import HilbertModality.FourScalarGenerator

/-! A spanning set for checking lifts in a presentation with four generators. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUFSize) "φ" => algebraMap ℂ A.carrier

inductive Inside {R : Type} [CommRing R] (ψ : ℂ →+* R) (X W : R) : R → Prop
| zero : Inside ψ X W 0
| out : Inside ψ X W W
| pow (n : ℕ) : Inside ψ X W (X^n)
| add {u v} : Inside ψ X W u → Inside ψ X W v → Inside ψ X W (u+v)
| mul (a : ℂ) {u} : Inside ψ X W u → Inside ψ X W (ψ a*u)

theorem bound {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y Z V W : R}
    (hx : X^(e+1) = 0) (hw : X*W = 0)
    (hy : ∃ a, X*Y = ψ a*W) (hz : ∃ b, X*Z = ψ b*W) (hv : ∃ c, X*V = ψ c*W)
    (h₁ : Inside ψ X W (Y*W)) (h₂ : Inside ψ X W (Z*W)) (h₃ : Inside ψ X W (V*W))
    (h₄ : Inside ψ X W (Y*Y)) (h₅ : Inside ψ X W (Y*Z)) (h₆ : Inside ψ X W (Y*V))
    (h₇ : Inside ψ X W (Z*Z)) (h₈ : Inside ψ X W (Z*V)) (h₉ : Inside ψ X W (V*V)) :
    BoundSize ψ {X,Y,Z,V} (e+1+4) := by
  letI := ψ.toAlgebra
  let f : Fin (e+1) ⊕ Fin 4 → R :=
    Sum.elim (fun i ↦ X^i.val) ![Y,Z,V,W]
  let S := Submodule.span ℂ (Set.range f)
  have pure (i : ℕ) : X^i ∈ S := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
    rw [pow_eq_zero_of_le (not_lt.mp hi) hx]
    exact S.zero_mem
  have bas (i : Fin 4) : ![Y,Z,V,W] i ∈ S := Submodule.subset_span ⟨.inr i,rfl⟩
  have wo : W ∈ S := bas 3
  have mem {u} (h : Inside ψ X W u) : u ∈ S := by
    induction h with
    | zero => exact S.zero_mem
    | out => exact wo
    | pow => exact pure _
    | add _ _ a b => exact S.add_mem a b
    | mul a _ h => exact S.smul_mem a h
  have mid {T} (ht : T ∈ S) (hh : ∃ a, X*T = ψ a*W) (i : ℕ) : T*X^i ∈ S := by
    obtain ⟨a,ha⟩ := hh
    match i with
    | 0 => rwa [pow_zero,mul_one]
    | 1 => rw [pow_one,mul_comm,ha];exact S.smul_mem a wo
    | i+2 =>
      rw [mul_comm,pow_succ,mul_assoc,ha,mul_left_comm,pow_succ,mul_assoc,hw,
        mul_zero,mul_zero]
      exact S.zero_mem
  apply size f (by simp) (by simpa using pure 0)
  rintro u (hu|hu|hu|hu) (i|i) <;> subst u
  · change X*X^i.val ∈ S
    rw [← pow_succ'];exact pure _
  · fin_cases i
    · obtain ⟨a,ha⟩ := hy;exact ha.symm ▸ (show ψ a*W ∈ S from S.smul_mem a wo)
    · obtain ⟨b,hb⟩ := hz;exact hb.symm ▸ (show ψ b*W ∈ S from S.smul_mem b wo)
    · obtain ⟨c,hc⟩ := hv;exact hc.symm ▸ (show ψ c*W ∈ S from S.smul_mem c wo)
    exact hw.symm ▸ S.zero_mem
  · exact mid (bas 0) hy i.val
  · fin_cases i
    · exact mem h₄
    · exact mem h₅
    · exact mem h₆
    exact mem h₁
  · exact mid (bas 1) hz i.val
  · fin_cases i
    · exact mem (mul_comm Y Z ▸ h₅)
    · exact mem h₇
    · exact mem h₈
    exact mem h₂
  · exact mid (bas 2) hv i.val
  fin_cases i
  · exact mem (mul_comm Y V ▸ h₆)
  · exact mem (mul_comm Z V ▸ h₈)
  · exact mem h₉
  exact mem h₃

open TrivSqZeroExt
structure Frame (A : LocalModel) (e : ℕ) (x y z v w : A.carrier) : Prop where
  gen : Gen A x y z v
  dim : finrank ℂ A.carrier = e+1+4
  cut : maximal A^(e+1) = ⊥
  len : 3 ≤ e
  xw : x*w = 0

theorem Frame.lift (h : Frame A e x y z v w) (hD : Leibniz D) (u l r s t : A.carrier)
    (hx : x^e*u = 0) (hw : x*t+u*w = 0)
    (h₀ : let X := tau A x u
          let Y := tau A y l
          let Z := tau A z r
          let V := tau A v s
          let W := tau A w t
          let ψ := twisted A hD
          (∃ a, X*Y = ψ a*W) ∧ (∃ a, X*Z = ψ a*W) ∧ (∃ a, X*V = ψ a*W) ∧
          Inside ψ X W (Y*W) ∧ Inside ψ X W (Z*W) ∧ Inside ψ X W (V*W) ∧
          Inside ψ X W (Y*Y) ∧ Inside ψ X W (Y*Z) ∧ Inside ψ X W (Y*V) ∧
          Inside ψ X W (Z*Z) ∧ Inside ψ X W (Z*V) ∧ Inside ψ X W (V*V)) :
    Lifts A D := by
  have hg : Generates A {x,y,z,v} := by
    apply generates_of_radical
    intro S hs
    apply h.gen.span h.cut _ (hs (by simp)) (hs (by simp)) (hs (by simp)) (hs (by simp))
    exact fun _ hu _ hv ↦ S.mul_mem hu hv
  apply lifts hD (s := {tau A x u,tau A y l,tau A z r,tau A v s}) h.dim hg
  · rintro a (ha|ha|ha|ha)
    · exact ⟨tau A x u,by simp,ha.symm⟩
    · exact ⟨tau A y l,by simp,ha.symm⟩
    · exact ⟨tau A z r,by simp,ha.symm⟩
    exact ⟨tau A v s,by simp,ha.symm⟩
  obtain ⟨hy,hz,hv,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h₀
  refine bound _ ?_ ?_ hy hz hv h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  · apply TrivSqZeroExt.ext
    · rw [fst_pow,tau_fst,fst_zero]
      have he := Ideal.pow_mem_pow h.gen.left (e+1)
      rwa [h.cut,Ideal.mem_bot] at he
    rw [snd_pow,tau_fst,tau_snd,Nat.pred_succ,smul_eq_mul,hx,smul_zero,snd_zero]
  exact TrivSqZeroExt.ext h.xw hw

theorem tau_mul {u l : A.carrier} : tau A x u*tau A y l = tau A (x*y) (x*l+u*y) :=
  TrivSqZeroExt.ext rfl rfl

theorem tau_pow {u : A.carrier} (h : x^(e-1)*u = 0) : (tau A x u)^e = tau A (x^e) 0 := by
  apply TrivSqZeroExt.ext
  · rw [fst_pow,tau_fst,tau_fst]
  rw [snd_pow,tau_fst,tau_snd,Nat.pred_eq_sub_one,smul_eq_mul,h,smul_zero,tau_snd]
end HilbertModality.Quartet.Tail
