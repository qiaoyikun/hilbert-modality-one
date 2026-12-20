import HilbertModality.NetWeights

/-! Lifts for rank one with the quadratic correction at the cubic cutoff. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e s : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGPred) "φ" => algebraMap ℂ A.carrier
variable {a b c d l m p q i j f g : ℂ}

namespace One
variable (h : One A e x y z w v p q a b c d l m i j f g)
include h

section
open TrivSqZeroExt

theorem low (s r : ℂ) :
    (tau A x (φ s*x+φ r*z))^(e-1) = tau A (x^(e-1))
      (φ (((e:ℂ)-1)*s)*x^(e-1)+φ (edge e 1*r)*(φ b*v+φ j*x^e)) := by
  apply TrivSqZeroExt.ext
  · rw [fst_pow,tau_fst,tau_fst]
  rw [snd_pow,tau_fst,tau_snd,smul_eq_mul,mul_add,smul_add,tau_snd]
  have hi := h.len
  have hh := Narrow.Drop.radial (A := A) x s (e-1)
  rw [Narrow.Drop.Power,snd_pow,tau_fst,tau_snd,smul_eq_mul,Nat.cast_sub (by omega),
    Nat.cast_one] at hh
  rw [hh]
  congr 1
  by_cases he : e = 3
  · subst e
    simp only [edge,if_true,mul_one,show Nat.pred (3-1) = 1 from rfl,pow_one,
      show (3:ℕ)-1 = 2 from rfl,nsmul_eq_mul,Nat.cast_ofNat,map_mul,map_ofNat]
    linear_combination 2*φ r*h.side
  rw [edge,if_neg he,zero_mul,map_zero,zero_mul,mul_left_comm,
    Narrow.Drop.product_shift h.xz (by rw [Nat.pred_eq_sub_one];omega),mul_zero,smul_zero]

end

theorem square (hD : Leibniz D) {s t r F G K I L H : ℂ}
    (hp : D p = (3*t-e*s)*p) (hq : D q = (2*t-((e:ℂ)-1)*s)*q)
    (hc : D c = (2*t-K)*c+2*F*d-p*G-edge e q*r*b)
    (hf : D f = 2*t*f+2*F*g+2*H-c*I-e*s*f-edge e q*r*j) :
    Ok hD x w v (φ s*x+φ r*z) (φ (e*s-t)*w+φ G*v) (φ K*v+φ I*x^e)
      (tau A y (φ t*y+φ F*z+φ L*x^(e-1)+φ H*w)*
        tau A y (φ t*y+φ F*z+φ L*x^(e-1)+φ H*w)) := by
  have ht := h.toBase.high (d := s) (u := φ r*z) (by rw [mul_left_comm,h.flip.low,mul_zero])
  have hu : φ (edge e q) = φ q*φ (edge e 1) := by
    rw [← map_mul];congr 1;unfold edge;split <;> ring
  have hh := h.sq
  rw [pow_two] at hh
  apply full hD ht (h.low s r) hh
  rw [hp,hq,hc,hf]
  simp only [map_mul,map_add,map_sub,map_ofNat,map_one,hu]
  linear_combination 2*φ t*hh+2*φ F*h.yz+2*φ L*h.toBase.low+2*φ H*h.yw

set_option maxHeartbeats 850000 in
theorem move (hD : Leibniz D) (hh : Weights e p q a b c d l m D 0 0 0) :
    Lifts A D := by
  obtain ⟨s,t,u,r,F,G,K,I,hp,hq,ha,hb,hc,hd,hl,hm⟩ := hh
  simp only [add_zero] at ha hb hc
  let L := D i+e*s*i+a*I-(s+t)*i-r*g-F*j
  let M := D j+e*s*j+b*I-(s+u)*j-r*m
  let N := D g+e*s*g+d*I-(t+u)*g-F*m
  let H := (D f-2*t*f-2*F*g+c*I+e*s*f+edge e q*r*j)/2
  have hf : D f = 2*t*f+2*F*g+2*H-c*I-e*s*f-edge e q*r*j := by unfold H;ring
  let X := φ s*x+φ r*z
  let Y := φ t*y+φ F*z+φ L*x^(e-1)+φ H*w
  let Z := φ u*z+φ M*x^(e-1)+φ N*w
  let W := φ (e*s-t)*w+φ G*v
  let V := φ K*v+φ I*x^e
  have ht := h.toBase.high (d := s) (u := φ r*z) (by rw [mul_left_comm,h.flip.low,mul_zero])
  have zw := h.silent _ h.ends.wm
  have zv := h.silent _ h.ends.vm
  have ww := h.free h.ends.wm h.ends.xw _ h.ends.wm
  have wv := h.free h.ends.wm h.ends.xw _ h.ends.vm
  have pw := h.free h.ends.wm h.ends.xw _ h.pred_mem
  have pv := h.free h.ends.vm h.ends.xv _ h.pred_mem
  have tz := h.socle h.gen.right
  have ty := h.socle h.gen.mid
  have h₁ : x*z = φ 0*w+φ b*v+φ j*x^e := by simp [h.side]
  have h₂ : y*z = φ 0*w+φ d*v+φ g*x^e := by simp [h.yz]
  have h₃ : z*z = φ 0*w+φ l*v+φ m*x^e := by rw [← pow_two,h.zz];simp
  refine h.toBase.lift hD (u := X) (p := Y) (q := Z) (r := W) (t := V) h.ends ?_ ?_ ?_
    ⟨pair hD ht h.mid ?_,pair hD ht h₁ ?_,top hD ht h.yw ?_,zero hD h.yv ?_,
      zero hD zw ?_,zero hD zv ?_,h.square hD hp hq hc hf,
      pair hD ht h₂ ?_,pair hD ht h₃ ?_⟩
  · unfold X;linear_combination φ s*h.nil+φ r*tz
  · unfold X W;linear_combination (φ (e*s-t)+φ s)*h.ends.xw+φ G*h.ends.xv+φ r*zw
  · unfold X V;linear_combination (φ K+φ s)*h.ends.xv+φ I*h.nil+φ r*zv
  · unfold X Y W V L
    rw [hq,ha]
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat]
    linear_combination (φ s+φ t)*h.mid+φ F*h.side+φ r*h.yz+φ H*h.ends.xw+
      (φ (D i)+φ e*φ s*φ i+φ a*φ I-(φ s+φ t)*φ i-φ r*φ g-φ F*φ j)*h.pred
  · unfold X Z W V M
    rw [hb]
    simp only [map_mul,map_add,map_sub,map_zero,zero_mul]
    linear_combination (φ s+φ u)*h.side+φ r*h.zz+φ N*h.ends.xw+
      (φ (D j)+φ e*φ s*φ j+φ b*φ I-(φ s+φ u)*φ j-φ r*φ m)*h.pred
  · unfold Y W
    rw [map_sub]
    linear_combination φ (e*s)*h.yw+φ G*h.yv+φ F*zw+φ L*pw+φ H*ww
  · unfold Y V
    linear_combination (φ K+φ t)*h.yv+φ I*ty+φ F*zv+φ L*pv+φ H*wv
  · unfold Z W
    linear_combination (φ (e*s-t)+φ u)*zw+φ G*zv+φ M*pw+φ N*ww
  · unfold Z V
    linear_combination (φ K+φ u)*zv+φ I*tz+φ M*pv+φ N*wv
  · unfold Y Z W V
    rw [hd]
    simp only [map_mul,map_add,map_sub,map_zero,zero_mul]
    have hn : φ N = φ (D g)+φ e*φ s*φ g+φ d*φ I-(φ t+φ u)*φ g-φ F*φ m := by
      unfold N;simp only [map_mul,map_add,map_sub]
    linear_combination (φ t+φ u)*h.yz+φ F*h.zz+φ M*h.toBase.low+φ N*h.yw+
      φ L*h.flip.low+φ H*zw+x^e*hn
  unfold Z W V
  rw [hl,hm]
  simp only [map_mul,map_add,map_sub,map_zero,zero_mul,map_ofNat]
  linear_combination 2*φ u*h.zz+2*φ M*h.flip.low+2*φ N*zw

theorem finish : OneDirection A := by
  have hh : Almost e p q a b c d l m := by
    by_cases hl : l = 0
    · by_cases hd : d = 0
      · by_cases hb : b = 0
        · exact h.basic (.inr ⟨hb,hd⟩)
        exact h.simple hl hd hb
      by_cases he : 2*d^2+edge e q*b^2 = 0
      · exact h.singular hl hd he
      exact h.regular hl hd he
    exact h.basic (.inl hl)
  intro D E hD hE
  obtain ⟨s,t,hst,hf⟩ := hh.fix hD hE
  exact ⟨s,t,hst,h.move (hD.linear hE s t) hf⟩
end One
end HilbertModality.Ternary.Net
