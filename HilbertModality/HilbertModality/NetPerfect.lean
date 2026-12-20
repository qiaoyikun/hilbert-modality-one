import HilbertModality.NetLifts

/-! The nondegenerate transverse pairing lifts any direction fixing its cubic data. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGSec) "φ" => algebraMap ℂ A.carrier

namespace Base
variable (h : Base A e x y z)
include h

theorem pred_mem : x^(e-1) ∈ maximal A^2 :=
  Ideal.pow_le_pow_right (by have := h.len;omega : 2 ≤ e-1) (Ideal.pow_mem_pow h.gen.left _)

theorem sec (k : Ends A e x w v) {u : A.carrier} {t : ℂ} (hu : u ∈ maximal A^2)
    (hx : x*u = φ t*x^e) : ∃ a b c : ℂ, u = φ a*w+φ b*v+φ c*x^e+φ t*x^(e-1) := by
  obtain ⟨a,b,c,he⟩ := k.write (u-φ t*x^(e-1))
    (Submodule.sub_mem _ hu (Ideal.mul_mem_left _ _ h.pred_mem))
    (by linear_combination hx - φ t*h.pred)
  exact ⟨a,b,c,by linear_combination he⟩

theorem perfectRead (k : Ends A e x w v)
    (h₁ : y*w = x^e) (h₂ : y*v = 0) (h₃ : z*w = 0) (h₄ : z*v = x^e)
    {u : A.carrier} {t p q : ℂ} (hu : u ∈ maximal A^2)
    (hx : x*u = φ t*x^e) (hy : y*u = φ p*x^e) (hz : z*u = φ q*x^e) :
    ∃ c : ℂ, u = φ p*w+φ q*v+φ c*x^e+φ t*x^(e-1) := by
  obtain ⟨a,b,c,he⟩ := h.sec k hu hx
  have ha : p = a := h.read (by
    linear_combination y*he - hy + φ a*h₁ + φ b*h₂ + φ c*h.socle h.gen.mid + φ t*h.low)
  have hb : q = b := h.read (by
    linear_combination z*he - hz + φ a*h₃ + φ b*h₄ + φ c*h.socle h.gen.right + φ t*h.flip.low)
  exact ⟨c,by rw [ha,hb,he]⟩

theorem perfectMid (k : Ends A e x w v)
    (h₁ : y*w = x^e) (h₂ : y*v = 0) (h₃ : z*w = 0) (h₄ : z*v = x^e)
    {u : A.carrier} {p q : ℂ} (hu : u ∈ maximal A^2)
    (hx : x*u = 0) (hy : y*u = φ p*x^e) (hz : z*u = φ q*x^e) :
    ∃ c : ℂ, u = φ p*w+φ q*v+φ c*x^e := by
  simpa using h.perfectRead k h₁ h₂ h₃ h₄ hu (t := 0) (by simpa) hy hz

open Quartet.Tail

set_option maxHeartbeats 600000 in
theorem perfect {a b c d i j l : ℂ} (m : Table A e x y z a b c d i j l)
    (hp : Perfect A e x y z) (hD : Leibniz D)
    (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
    (hi : D i = 0) (hj : D j = 0) (hl : D l = 0) : Lifts A D := by
  obtain ⟨w,v,k,hw,hv,hz,ht⟩ := hp
  obtain ⟨p,hp⟩ := h.perfectMid k hw hv hz ht
    (show x*y ∈ maximal A^2 by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.mid)
    (by linear_combination h.xy) (p := i) (q := j)
    (by linear_combination m.xyy) (by linear_combination m.xyz)
  obtain ⟨q,hq⟩ := h.perfectMid k hw hv hz ht
    (show x*z ∈ maximal A^2 by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.right)
    (by linear_combination h.xz) (p := j) (q := l)
    (by linear_combination m.xyz) (by linear_combination m.xzz)
  obtain ⟨f,hf⟩ := h.perfectRead k hw hv hz ht (Ideal.pow_mem_pow h.gen.mid 2)
    m.xyy (p := a) (q := b) (by linear_combination m.yyy) (by linear_combination m.yyz)
  obtain ⟨g,hg⟩ := h.perfectRead k hw hv hz ht
    (show y*z ∈ maximal A^2 by rw [sq];exact Ideal.mul_mem_mul h.gen.mid h.gen.right)
    (t := j) (p := b) (q := c) (by linear_combination m.xyz)
    (by linear_combination m.yyz) (by linear_combination m.yzz)
  obtain ⟨r,hr⟩ := h.perfectRead k hw hv hz ht (Ideal.pow_mem_pow h.gen.right 2)
    m.xzz (p := c) (q := d) (by linear_combination m.yzz) (by linear_combination m.zzz)
  let F := φ (D f/2)
  let R := φ (D r/2)
  have hF : 2*F = φ (D f) := by unfold F;rw [← map_ofNat φ 2,← map_mul];congr 1;ring
  have hR : 2*R = φ (D r) := by unfold R;rw [← map_ofNat φ 2,← map_mul];congr 1;ring
  let Y := F*w+φ (D g)*v+φ (D p)*x^(e-1)
  let Z := R*v+φ (D q)*x^(e-1)
  have my : Y ∈ maximal A^2 := Submodule.add_mem _ (Submodule.add_mem _
    (Ideal.mul_mem_left _ _ k.wm) (Ideal.mul_mem_left _ _ k.vm))
    (Ideal.mul_mem_left _ _ h.pred_mem)
  have mz : Z ∈ maximal A^2 := Submodule.add_mem _ (Ideal.mul_mem_left _ _ k.vm)
    (Ideal.mul_mem_left _ _ h.pred_mem)
  let t := tau_static x e
  let t' := tau_static x (e-1)
  rw [sq] at hf hr
  refine h.lift hD (u := 0) (p := Y) (q := Z) (r := 0) (t := 0) k (mul_zero _)
    (by simp) (by simp) ⟨pair hD t hp ?_,pair hD t hq ?_,top hD t hw ?_,zero hD hv ?_,
      zero hD hz ?_,top hD t ht ?_,full hD t t' hf ?_,full hD t t' hg ?_,full hD t t' hr ?_⟩
  · simp only [Y,hi,hj,map_zero,zero_mul,mul_zero,zero_add]
    linear_combination F*k.xw + φ (D g)*k.xv + φ (D p)*h.pred
  · simp only [Z,hj,hl,map_zero,zero_mul,mul_zero,zero_add]
    linear_combination R*k.xv + φ (D q)*h.pred
  · rw [mul_zero,zero_add,mul_comm];exact h.free k.wm k.xw _ my
  · rw [mul_zero,zero_add,mul_comm];exact h.free k.vm k.xv _ my
  · rw [mul_zero,zero_add,mul_comm];exact h.free k.wm k.xw _ mz
  · rw [mul_zero,zero_add,mul_comm];exact h.free k.vm k.xv _ mz
  · simp only [Y,ha,hb,hi,map_zero,zero_mul,mul_zero,zero_add,add_zero,← hF]
    linear_combination 2*F*hw + 2*φ (D g)*hv + 2*φ (D p)*h.low
  · simp only [Y,Z,hb,hc,hj,map_zero,zero_mul,mul_zero,zero_add,add_zero]
    linear_combination R*hv + φ (D q)*h.low + F*hz + φ (D g)*ht + φ (D p)*h.flip.low
  simp only [Z,hc,hd,hl,map_zero,zero_mul,mul_zero,zero_add,add_zero,← hR]
  linear_combination 2*R*ht + 2*φ (D q)*h.flip.low
end Base
end HilbertModality.Ternary.Net
