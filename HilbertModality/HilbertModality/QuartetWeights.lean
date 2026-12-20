import HilbertModality.QuartetScale

/-! Explicit solutions of the scaling equations for the reduced supports. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {n : ℕ}
local notation (name := phiQWeights) "φ" => algebraMap ℂ A.carrier
variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten

section
open Complex (exp log)

def need (a : ℂ) := -log a

theorem bit_need (a : ℂ) : Ternary.Bit (exp (need a)*a) := by
  by_cases ha : a = 0
  · exact .inl (by rw [ha,mul_zero])
  exact .inr (by rw [need,Complex.exp_neg,Complex.exp_log ha,inv_mul_cancel₀ ha])

theorem expScale {p q u v a : ℂ} (hv : p+q = u+v) :
    exp p*exp q*a = exp u*(exp v*a) := by
  rw [← mul_assoc,← Complex.exp_add,← Complex.exp_add,hv]

def K (n : ℕ) : ℂ := n+3

def L (s : Bool) (n : ℕ) (r t : ℂ) :=
  if s then K n*t else (K n-1)*r+t

def U (s : Bool) (r t : ℂ) := if s then r else t

theorem Realize.rescale (H : Realize A s n a b c l m h d f i j) (r t p q : ℂ) :
    Realize A s n (exp (2*p-K n*r)*a) (exp (p+q-K n*r)*b) (exp (2*q-K n*r)*c)
      (exp (2*p-L s n r t)*l) (exp (p+q-L s n r t)*m) (exp (2*q-L s n r t)*h)
      (exp (p+t-K n*r)*d) (exp (q+t-K n*r)*f)
      (exp (p+U s r t-L s n r t)*i) (exp (q+U s r t-L s n r t)*j) := by
  have hr : exp r^(n+3) = exp (K n*r) := by
    rw [← Complex.exp_nat_mul]
    simp [K]
  have hl : leftWeight s n (exp r) (exp t) = exp (L s n r t) := by
    cases s
    · change exp r^(n+2)*exp t = exp ((K n-1)*r+t)
      rw [← Complex.exp_nat_mul,← Complex.exp_add]
      simp only [Nat.cast_add,Nat.cast_ofNat,K]
      congr 1
      ring
    change exp t^(n+3) = exp (K n*t)
    rw [← Complex.exp_nat_mul]
    simp [K]
  have hu : midWeight s (exp r) (exp t) = exp (U s r t) := by cases s <;> rfl
  apply H.scale (Complex.exp_ne_zero r) (Complex.exp_ne_zero t)
    (Complex.exp_ne_zero p) (Complex.exp_ne_zero q) <;>
    simp only [hr,hl,hu,pow_two] <;> apply expScale <;> ring

end

def Entry (s : Bool) (u a : ℂ) : Prop := Ternary.Bit a ∨ s = true ∧ a = u

def Fitted (A : LocalModel) (s : Bool) (n : ℕ) : Prop :=
  ∃ u a b c l m h d f i j, Realize A s n a b c l m h d f i j ∧
    Entry s u a ∧ Entry s u b ∧ Entry s u c ∧ Entry s u l ∧ Entry s u m ∧
    Entry s u h ∧ Entry s u d ∧ Entry s u f ∧ Entry s u i ∧ Entry s u j

theorem Realize.fit (H : Realize A s n a b c l m h d f i j) (u : ℂ)
    (ha : Entry s u a) (hb : Entry s u b) (hc : Entry s u c)
    (hl : Entry s u l) (hm : Entry s u m) (hh : Entry s u h)
    (hd : Entry s u d) (hf : Entry s u f) (hi : Entry s u i) (hj : Entry s u j) :
    Fitted A s n := ⟨_,_,_,_,_,_,_,_,_,_,_,H,ha,hb,hc,hl,hm,hh,hd,hf,hi,hj⟩

theorem Entry.zero {u r : ℂ} : Entry s u (Complex.exp r*0) := .inl (.inl (mul_zero _))

theorem Entry.vary {u : ℂ} : Entry true u u := .inr ⟨rfl,rfl⟩

theorem Entry.one {u r : ℂ} (hv : r = need a) : Entry s u (Complex.exp r*a) :=
  .inl (hv.symm ▸ bit_need a)

theorem Knz (n : ℕ) : K n ≠ 0 := by unfold K;exact_mod_cast Nat.succ_ne_zero (n+2)
theorem Ksub (n : ℕ) : K n-2 ≠ 0 := by
  rw [K,show (n:ℂ)+3-2=n+1 by ring]
  exact_mod_cast Nat.succ_ne_zero n
theorem Kadd (n : ℕ) : K n+1 ≠ 0 := by unfold K;exact_mod_cast Nat.succ_ne_zero (n+3)

theorem flatBLH (H : Realize A false n 0 b 0 l 0 h 0 0 0 0) :
    Fitted A false n := by
  let r : ℂ := 0
  let p : ℂ := (need b)/2+((need l)-(need h))/4
  let q : ℂ := (need b)-p
  let t : ℂ := (need b)-((need l)+(need h))/2
  refine (H.rescale r t p q).fit 0
    Entry.zero (Entry.one ?_) Entry.zero (Entry.one ?_) Entry.zero
    (Entry.one ?_) Entry.zero Entry.zero Entry.zero Entry.zero
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals ring

theorem flatAHF (H : Realize A false n a 0 0 0 0 h 0 f 0 0) :
    Fitted A false n := by
  let r : ℂ := 0
  let p : ℂ := (need a)/2
  let q : ℂ := ((need h)+(need f))/3
  let t : ℂ := (need f)-q
  refine (H.rescale r t p q).fit 0
    (Entry.one ?_) Entry.zero Entry.zero Entry.zero Entry.zero
    (Entry.one ?_) Entry.zero (Entry.one ?_) Entry.zero Entry.zero
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals ring

theorem flatMDF (H : Realize A false n 0 0 0 0 m 0 d f 0 0) :
    Fitted A false n := by
  let r : ℂ := 0
  let t : ℂ := ((need d)+(need f)-(need m))/3
  let p : ℂ := (need d)-t
  let q : ℂ := (need f)-t
  refine (H.rescale r t p q).fit 0
    Entry.zero Entry.zero Entry.zero Entry.zero (Entry.one ?_)
    Entry.zero (Entry.one ?_) (Entry.one ?_) Entry.zero Entry.zero
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals ring

theorem flatAMFJ (H : Realize A false n a 0 0 0 m 0 0 f 0 j) :
    Fitted A false n := by
  let r : ℂ := (2*((need m)+(need f)-2*(need j))-(need a))/(K n-2)
  let q : ℂ := (need j)+(K n-1)*r
  let t : ℂ := (need f)-(need j)+r
  let p : ℂ := (need m)-(need j)+t
  refine (H.rescale r t p q).fit 0
    (Entry.one ?_) Entry.zero Entry.zero Entry.zero (Entry.one ?_)
    Entry.zero Entry.zero (Entry.one ?_) Entry.zero (Entry.one ?_)
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals field_simp [Ksub] <;> ring

theorem flatLDFJ (H : Realize A false n 0 0 0 l 0 0 d f 0 j) :
    Fitted A false n := by
  let r : ℂ := ((need l)-2*(need d)+3*(need f)-3*(need j))/(K n-2)
  let q : ℂ := (need j)+(K n-1)*r
  let t : ℂ := (need f)-(need j)+r
  let p : ℂ := (need d)+K n*r-t
  refine (H.rescale r t p q).fit 0
    Entry.zero Entry.zero Entry.zero (Entry.one ?_) Entry.zero
    Entry.zero (Entry.one ?_) (Entry.one ?_) Entry.zero (Entry.one ?_)
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals field_simp [Ksub] <;> ring

theorem splitALHIF (H : Realize A true n a 0 0 l 0 h 0 f i 0) :
    Fitted A true n := by
  let r : ℂ := (2*(need l)-(need a)-2*(need i))/(K n-2)
  let t : ℂ := ((need a)+K n*r-(need l))/K n
  let p : ℂ := (K n*r+(need a))/2
  let q : ℂ := (K n*t+(need h))/2
  refine (H.rescale r t p q).fit _
    (Entry.one ?_) Entry.zero Entry.zero (Entry.one ?_) Entry.zero
    (Entry.one ?_) Entry.zero Entry.vary (Entry.one ?_) Entry.zero
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals field_simp [Ksub,Knz];ring

theorem splitALMJF (H : Realize A true n a 0 0 l m 0 0 f 0 j) :
    Fitted A true n := by
  let r : ℂ := (2*(need m)-(need a)-2*(need j))/(K n-2)
  let t : ℂ := ((need a)+K n*r-(need l))/K n
  let p : ℂ := (K n*r+(need a))/2
  have hr : r*(K n-2) = 2*need m-need a-2*need j := div_mul_cancel₀ _ (Ksub n)
  have ht : t*K n = need a+K n*r-need l := div_mul_cancel₀ _ (Knz n)
  let q : ℂ := (need m)-p+K n*t
  refine (H.rescale r t p q).fit _
    (Entry.one ?_) Entry.zero Entry.zero (Entry.one ?_) (Entry.one ?_)
    Entry.zero Entry.zero Entry.vary Entry.zero (Entry.one ?_)
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,p,q]
  · ring
  · linear_combination -ht
  · ring
  · linear_combination -hr/2

theorem splitDFJI (H : Realize A true n 0 0 0 0 0 0 d f i j) :
    Fitted A true n := by
  let t : ℂ := 0
  let r : ℂ := ((need j)-(need f))/(K n+1)
  let p : ℂ := (need d)+K n*r
  let q : ℂ := (need f)+K n*r
  refine (H.rescale r t p q).fit _
    Entry.zero Entry.zero Entry.zero Entry.zero Entry.zero
    Entry.zero (Entry.one ?_) (Entry.one ?_) Entry.vary (Entry.one ?_)
  all_goals simp only [L,U,Bool.false_eq_true,if_false,if_true,r,t,p,q]
  all_goals field_simp [Kadd] <;> ring

theorem splitBLHJM (H : Realize A true n 0 b 0 l m h 0 0 0 j) : Fitted A true n := by
  let v := ((need l+need h)/2-need b)/K n
  have hv : v*K n = (need l+need h)/2-need b := div_mul_cancel₀ _ (Knz n)
  let t := (need h+2*v-2*need j)/(K n-2)
  have ht : t*(K n-2) = need h+2*v-2*need j := div_mul_cancel₀ _ (Ksub n)
  let p := (need l+K n*t)/2
  let q := (need h+K n*t)/2
  refine (H.rescale (t+v) t p q).fit _
    Entry.zero (Entry.one ?_) Entry.zero (Entry.one ?_) Entry.vary
    (Entry.one ?_) Entry.zero Entry.zero Entry.zero (Entry.one ?_)
  all_goals simp only [L,U,if_true,p,q]
  · linear_combination -hv
  · ring
  · ring
  · linear_combination -ht/2

theorem splitBJI (H : Realize A true n 0 b 0 0 0 0 0 0 i j) : Fitted A true n := by
  refine (H.rescale 0 0 (need b-need j) (need j)).fit _
    Entry.zero (Entry.one ?_) Entry.zero Entry.zero Entry.zero
    Entry.zero Entry.zero Entry.zero Entry.vary (Entry.one ?_)
  all_goals simp [L,U]
end HilbertModality.Quartet
