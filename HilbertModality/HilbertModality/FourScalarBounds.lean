import HilbertModality.FourScalarNull

/-! Lifting the selected pencil direction and completing the four-generator row. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x w : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUFMove) "φ" => algebraMap ℂ A.carrier

section
variable {Q T : Mat} {a : Vec 3} {α : ℂ}

namespace Passive
variable {Y : Fin 3 → A.carrier}
open TrivSqZeroExt

variable (h : Passive A e x Y w a Q T)
include h

theorem power (u : Vec 3) (s : ℂ) :
    (tau A x (φ s*x+shear Y u))^e = tau A (x^e) (φ (e*s)*x^e) := by
  apply TrivSqZeroExt.ext
  · rw [fst_pow,tau_fst,tau_fst]
  have he := Narrow.Drop.radial (A := A) x s e
  rw [Narrow.Drop.Power,snd_pow,tau_fst,tau_snd,smul_eq_mul] at he
  rw [snd_pow,tau_fst,tau_snd,smul_eq_mul,mul_add,Nat.pred_eq_sub_one,h.shear_high,add_zero,
    tau_snd]
  exact he

theorem move (hD : Leibniz D) (u : Vec 3) (s b g l : ℂ)
    (ha : ∀ i, D (a i) = (s+b-g)*a i+Q.mulVecLin u i)
    (hq : ∀ i j, D (Q i j) = (2*b-g)*Q i j)
    (ht : ∀ i j, D (T i j) = -l*Q i j+(2*b-e*s)*T i j) :
    Lifts A D := by
  let r (i) := l*a i - T.transpose.mulVecLin u i
  let U := φ s*x+shear Y u
  let W := φ g*w+φ l*x^e
  let F (i) := φ b*Y i + φ (r i)*x^(e-1)
  have hf := h.len
  have hx : x^e*U = 0 := by
    have hs := Narrow.Drop.product_shift (h.shear_high u) (by omega : e-1 ≤ e)
    unfold U;linear_combination φ s*h.nil + hs
  have hw : x*W+U*w = 0 := by
    unfold U W;linear_combination (φ s+φ g)*h.xw + φ l*h.nil + h.shear_w u
  have eq (i) : tau A x U*tau A (Y i) (F i) = twisted A hD (a i)*tau A w W := by
    apply tau_coeff hD (h.xy i)
    unfold F U W r
    have hp : x*x^(e-1) = x^e := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    rw [ha]
    simp only [map_mul,map_add,map_sub]
    linear_combination (φ b+φ s)*h.xy i + h.shear_y u i +
      (φ l*φ (a i)-φ (T.transpose.mulVecLin u i))*hp
  have we (i) : Inside (twisted A hD) (tau A x U) (tau A w W)
      (tau A (Y i) (F i)*tau A w W) := by
    have hh : x^(e-1)*w = 0 := Narrow.Drop.pow_shift h.xw (by omega)
    rw [tau_zero (h.yw i) (by unfold F W
                              linear_combination (φ b+φ g)*h.yw i+φ l*h.top i+φ (r i)*hh)]
    exact .zero
  have yy (i j) : Inside (twisted A hD) (tau A x U) (tau A w W)
      (tau A (Y i) (F i)*tau A (Y j) (F j)) := by
    have he : tau A (Y i) (F i)*tau A (Y j) (F j) =
        twisted A hD (Q i j)*tau A w W + twisted A hD (T i j)*(tau A x U)^e := by
      unfold U
      rw [h.power]
      apply TrivSqZeroExt.ext
      · exact h.yy i j
      change Y i*F j+F i*Y j = φ (Q i j)*W+φ (D (Q i j))*w+
        (φ (T i j)*(φ (e*s)*x^e)+φ (D (T i j))*x^e)
      unfold F W
      rw [hq,ht]
      simp only [map_mul,map_add,map_sub,map_neg,map_ofNat]
      linear_combination 2*φ b*h.yy i j + φ (r j)*h.lower i + φ (r i)*h.lower j
    rw [he]
    exact .add (.mul _ .out) (.mul _ (.pow _))
  exact h.toFrame.lift hD U (F 0) (F 1) (F 2) W hx hw
    ⟨⟨_,eq 0⟩,⟨_,eq 1⟩,⟨_,eq 2⟩,we 0,we 1,we 2,yy 0 0,yy 0 1,yy 0 2,
      yy 1 1,yy 1 2,yy 2 2⟩

end Passive

end

section
variable {Q T : Mat} {a : Vec 3} {α : ℂ}

namespace Passive
variable {Y : Fin 3 → A.carrier}
open TrivSqZeroExt

variable (h : Passive A e x Y w a Q T)
include h

theorem lifts (hD : Leibniz D) (hf : FittedPair Q T a D) : Lifts A D := by
  obtain ⟨⟨α,γ,δ,hq,ht⟩,d,u,ha⟩ := hf
  have he : (e:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by have := h.len;omega : e ≠ 2))
  let s := (2*α-2*d-δ)/(e-2)
  let b := s+α-d
  have hb : 2*b-e*s = δ := by
    have hs : s*(e-2) = 2*α-2*d-δ := div_mul_cancel₀ _ he
    unfold b;linear_combination -hs
  apply h.move hD u s b (2*b-α) (-γ)
  · intro i;rw [ha];unfold b;ring
  · intro i j;rw [hq];ring
  intro i j;rw [ht,hb,neg_neg]

theorem finish : OneDirection A := by
  by_cases hQ : Q = 0
  · exact h.zero hQ
  intro D E hD hE
  obtain ⟨b,c,hb,hc⟩ := h.stable.select hQ h.symm a hD hE
  exact ⟨b,c,hb,h.lifts (hD.linear hE b c) hc⟩

end Passive

end

theorem one (s : ℕ) : ModalityAtMost ([1,4,2] ++ block 1 (s+1)) 1 := by
  apply intrinsic
  intro A ha
  have h2 : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have h3 : layerRank A 3 = 1 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  have hd : lastDegree ([1,4,2] ++ block 1 (s+1)) = s+3 := by
    simp [block,lastDegree]
  rw [hd] at hn he
  have ht : finrank ℂ (powerSpace A (s+3)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+3) ([1,4,2] ++ List.replicate (s+1) 1)).sum = 1
    rw [show s+3 = ([1,4,2] : HF).length+s by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  have hi : finrank ℂ A.carrier = s+3+1+4 := by
    rw [size_of_hilbert ha];simp [block,List.sum_replicate];omega
  obtain ⟨_,_,_,_,hg⟩ := generators ha
  obtain ⟨x,_,_,_,_,h⟩ := stem hg hn he (by omega) h2 h3 ht
  obtain ⟨y,z,v,w,a,b,c,h,hz,hv,hy,h₁,h₂,h₃⟩ := h.ready
  rcases hy with hy|hy
  · obtain ⟨_,_,_,_,p⟩ := passive h hi hy hz hv h₁ h₂ h₃
    exact p.finish
  exact h.active hi hy hz hv h₁ h₂ h₃

theorem upperRowF {H : HF} (h : rowF H = true) : ModalityAtMost H 1 := by
  unfold rowF at h
  generalize (H.drop 2).count 2 = t at h
  generalize (H.drop 2).count 1 = s at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨ht,hs⟩,rfl⟩ := h
  cases s with
  | zero => simpa [block] using Pencil4.plateau t ht
  | succ s =>
    rw [hs.resolve_right (by omega)]
    exact one s
end HilbertModality.Quartet.Tail
