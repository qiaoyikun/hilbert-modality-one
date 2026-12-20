import HilbertModality.BinaryTwoDirections
import HilbertModality.TernaryUpper

/-! Generator equations for the two shortest binary rows with a two-dimensional cubic layer. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {D : ℂ →+ ℂ} {a b c d : ℂ}
local notation (name := phiBGTools) "φ" => algebraMap ℂ A.carrier

theorem twF (hD : Leibniz D) (a : ℂ) : (twisted A hD a).fst = φ a := rfl

theorem twS (hD : Leibniz D) (a : ℂ) : (twisted A hD a).snd = φ (D a) := rfl

def atRate (a : ℂ) : Constraint where
  toFun D := D a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem atRate_apply (a : ℂ) (D : ℂ →+ ℂ) : atRate a D = D a := rfl

theorem twoRates (P Q : Constraint) (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0)
    (step : ∀ D : ℂ →+ ℂ, Leibniz D → ∀ t : ℂ, P D = a*t → Q D = b*t → Lifts A D) :
    OneDirection A := by
  apply equation (a • Q - b • P)
  intro D hD h0
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h0
  rcases h with ha|hb
  · apply step D hD (P D/a)
    · field_simp
    field_simp
    linear_combination h0
  apply step D hD (Q D/b)
  · field_simp
    linear_combination -h0
  field_simp

namespace ShortPair
open Pivot
variable {u v : ℂ}

structure Form (A : LocalModel) (x y : A.carrier) (a b c d u v : ℂ) : Prop where
  gen : Gen A x y
  cross : x^3*y = 0
  first : x*y^2 = algebraMap ℂ A.carrier a*(x^2*y)+algebraMap ℂ A.carrier b*x^3+
    algebraMap ℂ A.carrier u*x^4
  second : y^3 = algebraMap ℂ A.carrier c*(x^2*y)+algebraMap ℂ A.carrier d*x^3+
    algebraMap ℂ A.carrier v*x^4

theorem short (ha : HasHilbert A [1,2,3,2]) :
    ∃ x y b c d, Form A x y 0 b c d 0 0 := by
  obtain ⟨x,y,h⟩ := generators ha
  have hr : layerRank A 3 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  have he : maximal A^3 ≠ ⊥ := ha.2.1
  obtain ⟨x,y,h,_,hx,hw⟩ := Pivot.find h he hn (n := 2) (hr.trans_le (by decide))
    (by decide) le_rfl hr
  have hp := alive h hn hx (le_refl 3)
  obtain ⟨a,b,hb⟩ := Middle.plane hr (Ideal.pow_mem_pow h.left 3)
    (show x^2*y ∈ maximal A^3 by simpa using mixed h 2 1) hp hw
    (show x*y^2 ∈ maximal A^3 by simpa using mixed h 1 2)
  rw [hn,Ideal.mem_bot,sub_eq_zero] at hb
  let t := a/2
  have ht : φ a = 2*φ t := by rw [← map_ofNat φ 2,← map_mul];unfold t;congr 1;ring
  have hg := h.shear (φ t)
  have hi := hw.shear h (by decide) (φ t)
  obtain ⟨c,d,hd⟩ := Middle.plane hr (Ideal.pow_mem_pow h.left 3)
    (show x^2*(y-φ t*x) ∈ maximal A^3 by simpa using mixed hg 2 1) hp hi
    (Ideal.pow_mem_pow hg.right 3)
  rw [hn,Ideal.mem_bot,sub_eq_zero] at hd
  refine ⟨_,_,b+t^2,c,d,hg,(hg.vanish hn).2,?_,by simp [hd]⟩
  simp only [map_zero,map_add,map_pow,zero_mul,zero_add,add_zero]
  linear_combination hb + x^2*y*ht

theorem long (ha : HasHilbert A [1,2,3,2,1]) :
    ∃ x y a b c d u v, Form A x y a b c d u v ∧ x^4 ≠ 0 := by
  obtain ⟨x,y,h⟩ := generators ha
  have hr : layerRank A 3 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^5 = ⊥ := ha.2.2.1
  have he : maximal A^4 ≠ ⊥ := ha.2.1
  obtain ⟨x,y,h,_,hx,hw⟩ := Pivot.find h he hn (n := 2) (hr.trans_le (by decide))
    (by decide : 0 < 3) (by decide) hr
  have hp := alive h hn hx (by decide : 3 ≤ 4)
  obtain ⟨t,ht'⟩ := proportional (ha.power_rank 4) (Ideal.pow_mem_pow h.left 4) hx
    (show x^3*y ∈ maximal A^4 by simpa using mixed h 3 1)
  have hg := h.shear (φ t)
  have hi := hw.shear h (by decide) (φ t)
  let z := y-φ t*x
  have hm {w : A.carrier} := Middle.plane (z := w) hr (Ideal.pow_mem_pow h.left 3)
    (show x^2*z ∈ maximal A^3 by simpa [z] using mixed hg 2 1) hp hi
  obtain ⟨a,b,hb⟩ := hm (show x*z^2 ∈ maximal A^3 by simpa [z] using mixed hg 1 2)
  obtain ⟨c,d,hd⟩ := hm (Ideal.pow_mem_pow hg.right 3)
  have hl {w : A.carrier} := proportional (ha.power_rank 4) (Ideal.pow_mem_pow h.left 4) hx
    (y := w)
  obtain ⟨u,hu⟩ := hl hb
  obtain ⟨v,hv⟩ := hl hd
  refine ⟨x,z,a,b,c,d,u,v,⟨hg,?_,?_,?_⟩,hx⟩
  · unfold z;linear_combination -ht'
  · linear_combination -hu
  unfold z;linear_combination -hv

theorem size {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y : R}
    (he : 3 ≤ e) (hx : X^(e+1) = 0) (hz : X^3*Y = 0)
    (hy : X*Y^2 = ψ a*(X^2*Y)+ψ b*X^3+ψ u*X^4)
    (hw : Y^3 = ψ c*(X^2*Y)+ψ d*X^3+ψ v*X^4) :
    BoundSize ψ {X,Y} (e+5) := by
  let len : Fin 3 → ℕ := ![e+1,3,1]
  let col : Fin 3 → R := ![1,Y,Y^2]
  have hh : Known ψ X len col (X^2*Y) := .word 1 _ (by simp [len])
  have hg : Known ψ X len col (X^3) := .pure 0 rfl (by simp [len];omega)
  have ht : Known ψ X len col (X^4) := by
    by_cases hk : 4 < e+1
    · exact .pure 0 rfl hk
    rw [pow_eq_zero_of_le (not_lt.mp hk) hx]
    exact .zero
  refine columns ψ X Y len col (by simp [Fin.sum_univ_succ,len])
    (.start 0 (Nat.succ_pos _)) ?_ ?_
  · intro i
    fin_cases i
    · change Known _ _ _ _ (X^(e+1)*1);rw [hx,zero_mul];exact .zero
    · change Known _ _ _ _ (X^3*Y);rw [hz];exact .zero
    change Known _ _ _ _ (X^1*Y^2);rw [pow_one,hy]
    exact .add (.add (.mul _ hh) (.mul _ hg)) (.mul _ ht)
  intro i
  fin_cases i
  · change Known _ _ _ _ (Y*1)
    rw [mul_one];exact .start 1 (by simp [len])
  · change Known _ _ _ _ (Y*Y)
    rw [← sq];exact .start 2 (by simp [len])
  change Known _ _ _ _ (Y*Y^2);rw [← pow_succ',hw]
  exact .add (.add (.mul _ hh) (.mul _ hg)) (.mul _ ht)

set_option maxHeartbeats 700000 in
theorem Form.low (h : Form A x y 0 b c d 0 0) (ha : HasHilbert A [1,2,3,2])
    (hD : Leibniz D) (G H U : ℂ) (hU : 2*U = (3*b-c)*G)
    (hb : D b = 2*H*b+d*G) (hc : D c = 2*H*c-3*d*G)
    (hd : D d = 3*H*d+(3*b-c)*U-2*b*c*G) : Lifts A D := by
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  have hd' : finrank ℂ A.carrier = 3+5 := ha.finrank_sum
  let S := φ G*y
  let T := φ H*y+φ U*x
  have hs := Deep.start h.gen.left (Ideal.mul_mem_left _ (φ G) h.gen.right)
  have ht := Deep.start h.gen.right (Ideal.add_mem _
    (Ideal.mul_mem_left _ (φ H) h.gen.right) (Ideal.mul_mem_left _ (φ U) h.gen.left))
  have he := h.first
  have hf := h.second
  simp only [map_zero,zero_mul,add_zero,zero_add] at he hf
  apply binary h.gen (e := 3) hn hd' hD S T
  apply size _ (a := 0) (b := b) (c := c) (d := d) (u := 0) (v := 0) le_rfl
  · exact Deep.zero hn (hs.pow 4)
  · exact Deep.zero hn ((hs.pow 3).mul ht)
  · refine TrivSqZeroExt.ext h.first ?_
    have hu := congrArg φ hU
    simp only [S,T,fst_pow,fst_mul,snd_pow,snd_mul,tau_fst,tau_snd,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,Nat.cast_ofNat,
    fst_add,snd_add,twF,twS,Nat.pred_succ,
      hb,map_zero,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_add,map_ofNat,map_sub] at hu ⊢
    linear_combination φ G*hf+2*φ H*he+x^2*y*hu
  refine TrivSqZeroExt.ext h.second ?_
  simp only [S,T,fst_pow,fst_mul,snd_pow,snd_mul,tau_fst,tau_snd,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,Nat.cast_ofNat,
    fst_add,snd_add,twF,twS,Nat.pred_succ,
    hc,hd,map_zero,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_add,map_ofNat,map_sub]
  linear_combination 3*φ H*hf+(3*φ U-2*φ c*φ G)*he

theorem shortUpper : ModalityAtMost [1,2,3,2] 1 := by
  apply intrinsic
  intro A ha
  obtain ⟨x,y,b,c,d,h⟩ := short ha
  by_cases hd : d = 0
  · subst d
    by_cases hh : b = 0 ∧ c = 0
    · obtain ⟨rfl,rfl⟩ := hh
      apply oneParameter 0
      intro D hD _
      apply h.low ha hD 0 0 0 <;> simp
    apply twoRates (atRate b) (atRate c) (2*b) (2*c) (by
      simp only [ne_eq,mul_eq_zero,OfNat.ofNat_ne_zero,false_or]
      tauto)
    intro D hD H hb hc
    apply h.low ha hD 0 H 0 (by ring) _ _ (by simp)
    · rw [← atRate_apply];linear_combination hb
    rw [← atRate_apply];linear_combination hc
  let H : Constraint := (2:ℂ)⁻¹ • rate (c+3*b)
  let G : Constraint := d⁻¹ • (atRate b - (2*b) • H)
  let U : Constraint := ((3*b-c)/2) • G
  apply equation (atRate d - ((3*d) • H + (3*b-c) • U - (2*b*c) • G))
  intro D hD h0
  have hb : D b = 2*H D*b+d*G D := by
    simp only [G,LinearMap.smul_apply,LinearMap.sub_apply,atRate_apply,smul_eq_mul]
    field_simp
    ring
  apply h.low ha hD (G D) (H D) (U D) _ hb
  · have hc : 2*H D*(c+3*b) = D c+3*D b := by
      have hh := recover D (c+3*b)
      rw [show 3*b = b+b+b by ring,map_add,map_add,map_add] at hh
      simp only [H,LinearMap.smul_apply,smul_eq_mul,show 3*b = b+b+b by ring]
      linear_combination hh
    linear_combination -hc-3*hb
  · simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,atRate_apply,
      smul_eq_mul] at h0
    linear_combination h0
  simp only [U,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem Form.fourth (h : Form A x y a b c d u v) (hn : maximal A^5 = ⊥)
    (hx : x^4 ≠ 0) : d = a*b ∧ x^2*y^2 = φ b*x^4 ∧ x*y^3 = φ (a*b)*x^4 := by
  have hz := h.cross
  have hh := (h.gen.vanish (e := 4) hn)
  have hb : x^2*y^2 = φ b*x^4 := by
    linear_combination x*h.first+φ a*hz+φ u*hh.1
  have hd : x*y^3 = φ d*x^4 := by
    linear_combination x*h.second+φ c*hz+φ v*hh.1
  have he : x*y^3 = φ (a*b)*x^4 := by
    rw [map_mul]
    linear_combination y*h.first+φ a*hb+φ b*hz+φ u*hh.2
  refine ⟨?_,hb,he⟩
  apply (smul_left_injective ℂ hx)
  simp only [Algebra.smul_def]
  exact hd.symm.trans he

set_option maxHeartbeats 3000000 in
theorem Form.high (h : Form A x y a b c (a*b) u v) (ha : HasHilbert A [1,2,3,2,1])
    (hx : x^4 ≠ 0) (hD : Leibniz D) (F G H p q m : ℂ) (da : D a = H*a+(c-2*a^2-9*b)*G)
    (db : D b = 2*H*b+2*a*b*G) (dc : D c = 2*H*c-2*a*(c+6*b)*G)
    (du : D u = (-F+2*H-2*a*G)*u+G*v-2*b*p-a*b*q-a*m)
    (dv : D v = (-F+3*H)*v-(9*b+2*c)*G*u-3*a*b*p-2*b*c*q+(3*b-c)*m) :
    Lifts A D := by
  have hn : maximal A^5 = ⊥ := ha.2.2.1
  have hd : finrank ℂ A.carrier = 4+5 := ha.finrank_sum
  let S := φ F*x+φ G*y+φ p*x^2+φ q*(x*y)
  let T := (φ F+φ H)*y-3*φ b*φ G*x+φ m*x^2
  have hs := Deep.start h.gen.left (show S ∈ maximal A from Ideal.add_mem _
    (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h.gen.left)
    (Ideal.mul_mem_left _ _ h.gen.right))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ h.gen.left 2 (by decide))))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h.gen.right)))
  obtain ⟨_,hb,hd'⟩ := h.fourth hn hx
  have he := h.first
  have hf := h.second
  have hz := h.cross
  have ⟨hl,hk⟩ := h.gen.vanish (e := 4) hn
  have hw : x^3*y^2 = 0 := by linear_combination y*hz
  rw [map_mul] at hf hd'
  apply binary h.gen (e := 4) hn hd hD S T
  apply size _ (a := a) (b := b) (c := c) (d := a*b) (u := u) (v := v) (by decide)
  · exact Deep.zero hn (hs.pow 5)
  · refine TrivSqZeroExt.ext hz ?_
    simp only [S,T,fst_pow,fst_mul,snd_pow,snd_mul,tau_fst,tau_snd,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,Nat.cast_ofNat,
    fst_add,snd_add,twF,twS,Nat.pred_succ,snd_zero]
    linear_combination (4*φ F+φ H)*hz+3*φ G*hb+φ m*hl+3*φ p*hk+3*φ q*hw
  · refine TrivSqZeroExt.ext he ?_
    simp only [S,T,fst_pow,fst_mul,snd_pow,snd_mul,tau_fst,tau_snd,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,Nat.cast_ofNat,
    fst_add,snd_add,twF,twS,Nat.pred_succ,
      da,db,du,map_add,map_mul,map_neg,map_sub,map_ofNat,map_pow]
    linear_combination (3*φ F+2*φ H-2*φ a*φ G)*he+φ G*hf+(φ p-2*φ a*φ q)*hb+
      φ q*hd'+(2*φ m-2*φ a*φ p-3*φ b*φ q-4*φ u*φ G)*hz-4*φ u*φ p*hl-4*φ u*φ q*hk
  refine TrivSqZeroExt.ext h.second ?_
  simp only [S,T,fst_pow,fst_mul,snd_pow,snd_mul,tau_fst,tau_snd,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,nsmul_eq_mul,Nat.cast_ofNat,
    fst_add,snd_add,twF,twS,Nat.pred_succ,
    hD a b,da,db,dc,dv,map_add,map_mul,map_neg,map_sub,map_ofNat,map_pow]
  linear_combination (3*φ F+3*φ H)*hf-(9*φ b+2*φ c)*φ G*he+(3*φ m-2*φ c*φ q)*hb+
    (-2*φ c*φ p-3*φ a*φ b*φ q-4*φ v*φ G)*hz-4*φ v*φ p*hl-4*φ v*φ q*hk
end ShortPair
end HilbertModality.Binary.Lifting
