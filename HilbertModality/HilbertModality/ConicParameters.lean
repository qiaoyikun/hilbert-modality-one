import HilbertModality.ConicMoments
import HilbertModality.LineModality
import HilbertModality.OrbitPaths

/-! A two-dimensional family of conic points or of additional moment functionals. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {d : ℕ}
open Infinitesimal

namespace Tangent
variable {i j : ℕ} {D : ℂ →+ ℂ}

namespace Curve
open scoped Classical
variable {A : Change} {m : ℕ} {q : ℕ} {a : Vec 2}

def perm (i : ℕ) := if i < 2 then i else if i = 2 then 4 else if i ≤ 4 then i-1 else i

def nodes (a : Vec 2) (i : ℕ) := LineVar.posn a (perm i)

theorem mark (a : Vec 2) :
    nodes a 0 = 0 ∧ nodes a 1 = 1 ∧ nodes a 2 = 4 ∧ nodes a 3 = a 0 ∧ nodes a 4 = a 1 := by
  norm_num [nodes,perm,LineVar.posn]

def domain (m : ℕ) := LineVar.good 2 (m+6)

theorem domain_set (m : ℕ) :
    ConstructibleSet (domain m) ∧ natDim 2 ≤ affineDim (domain m) := by
  have h : AlgebraicSet (domain m)ᶜ := LineVar.good_open _ _
  refine ⟨by simpa using h.constructible.compl,?_⟩
  rw [Quad.dim_of_algebraic_compl h (LineVar.sample _ _),Fintype.card_fin]

theorem unique (ha : a ∈ domain m) (hn : q ≤ m+3) :
    Function.Injective (fun i : Fin q ↦ nodes a i.val) := by
  intro i j he
  change LineVar.posn a (perm i) = LineVar.posn a (perm j) at he
  let s (i : Fin q) : Fin (m+6) := ⟨perm i + 1,by unfold perm;split_ifs <;> omega⟩
  have hp : (s i).val = (s j).val := by
    by_contra hn
    obtain ⟨u,v,hv⟩ := (show Distinct _ from ha).apart (s i) (s j)
      (fun h ↦ hn (congrArg Fin.val h))
    simp [s,LineVar.pt,he,mul_comm] at hv
  simp only [s,perm] at hp
  split_ifs at hp <;> omega

theorem polynomial (i) : PolyOn id (fun a : Vec 2 ↦ nodes a i) := by
  unfold nodes
  generalize perm i = j
  match j with
  | 0 => exact .const _ _
  | 1 => exact .const _ _
  | i+2 =>
    by_cases hi : i < 2
    · simp only [LineVar.posn,dif_pos hi];exact PolyOn.coord id _
    simp only [LineVar.posn,dif_neg hi];exact .const _ _

def extra (m : ℕ) (a : Vec 2) : Seq :=
  match m with
  | 0 => fun t ↦ if t = 0 ∨ t = 6 then 1 else if t = 2 then a 0 else if t = 3 then a 1 else 0
  | 1 => fun t ↦ if t = 2 ∨ t = 4 then 1 else if t = 5 then a 0 else if t = 6 then a 1 else 0
  | 2 => fun t ↦ if t = 5 then 1 else if t = 2 then a 0 else if t = 3 then a 1 else 0
  | 3 => fun t ↦ if t = 6 then 1+40*a 1-16*a 0 else
      if t = 2 then a 0 else if t = 3 then a 1 else 0
  | _ => fun t ↦ if t = 2 then 1 else if t = 3 then a 1 else 0

theorem extra_poly (m t : ℕ) : PolyOn id (fun a : Vec 2 ↦ extra m a t) := by
  rcases m with _|_|_|_|m <;> simp only [extra]
  all_goals
    split_ifs
    all_goals
      repeat' first
        | apply PolyOn.const
        | apply PolyOn.coord
        | apply PolyOn.sub
        | apply PolyOn.mul
        | apply PolyOn.add

def combo (a : Vec 2) (c : Vec m) (t : ℕ) := ∑ i, c i * nodes a i.val ^ t

/-- The last vector is independent even after including a tangent
to any one of the given powers. -/
theorem free (hm : m ≤ 3) (c b : Vec m) (l : ℂ)
    (h : ∀ t, 2 ≤ t → t ≤ 6 →
      l * extra m a t = combo a c t + (t:ℂ)*combo a b t) :
    l = 0 := by
  obtain ⟨hn,ho,ht,_,_⟩ := mark a
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  interval_cases m <;>
    norm_num [combo,Fin.sum_univ_succ,hn,ho,ht,extra] at h2 h3 h4 h5 h6
  · exact h6
  · exact h2
  · linear_combination h5-(h4+h6)/2
  linear_combination h6-10*h5+33*h4-40*h3+16*h2

theorem closed_form (A : Change) (hD : Leibniz D) (x : ℂ) (d t : ℕ) :
    diff A D d (power x) t =
      diff A D d (power x) 0*x^t + t*speed A D x*x^(t-1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := recurrence A hD d x t
    rw [ih] at he
    cases t
    · norm_num at he ⊢;linear_combination he
    simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one] at he ⊢
    linear_combination he

theorem exact_speed (hD : Leibniz D) (hd : 3 ≤ d) (hm : m ≤ 3)
    (ha : a ∈ domain m) (i : Fin m) (c : Vec m) (l : ℂ)
    (h : ∀ t, t ≤ 2*d →
      diff A D d (power (nodes a i)) t = combo a c t + l * extra m a t) :
    speed A D (nodes a i) = 0 := by
  let x := nodes a i
  let U := diff A D d (power x) 0
  let V := speed A D x / x
  have hl : l = 0 := by
    apply free (a := a) hm (Pi.single i U - c) (Pi.single i V)
    intro t ht ht'
    have he := h t (by omega)
    rw [closed_form _ hD] at he
    have hu : combo a (Pi.single i U-c) t = U*x^t-combo a c t := by
      simp [combo,Pi.single_apply,sub_mul,Finset.sum_sub_distrib,x,ite_mul]
    have hv : combo a (Pi.single i V) t = V*x^t := by
      simp [combo,Pi.single_apply,x,ite_mul]
    rw [hu,hv]
    have hx : speed A D x*x^(t-1) = V*x^t := by
      by_cases hx : x = 0
      · simp [V,hx,zero_pow (show t-1 ≠ 0 by omega)]
      rw [← Nat.sub_add_cancel (show 1 ≤ t by omega),pow_succ]
      unfold V
      field_simp
      ring
    change U*x^t + t*speed A D x*x^(t-1) = _ at he
    linear_combination -he+t*hx
  apply fixed (unique ha (by omega)) (by omega : m ≤ 2*d) hD i c
  intro t ht;simpa [hl] using h t ht

variable {c : Vec m} {l : ℂ}

def Tested (A : Change) (D : ℂ →+ ℂ) (d m : ℕ) (a : Vec 2) (c : Vec m) (l : ℂ) :=
  ∀ t, m = 0 ∨ 2 ≤ t → t ≤ 6 →
    diff A D d (extra m a) t = combo a c t + l*extra m a t

theorem first (_hd : 3 ≤ d) (hD : Leibniz D)
    {c : Vec 0} (h : Tested A D d 0 a c l) :
    D (a 0) = 0 ∧ D (a 1) = 0 := by
  have h0 := h 0 (by decide) (by decide)
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num [extra,combo,Fin.sum_univ_succ,diff,hD.one]
    at h0 h1 h2 h3 h5 h6
  have hu : up A = 0 := by
    have ht : (2*d-5:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2*d ≠ 5 by omega))
    exact h5.resolve_left ht
  rw [hu] at h1 h2
  constructor
  · linear_combination h2-(a 0)*((2*h0+h6)/3)
  linear_combination h3-(a 1)*(h0+h6)/2-3*(a 0)*h1

theorem one (hD : Leibniz D) (hw : down A = 0)
    {c : Vec 1} (h : Tested A D d 1 a c l) :
    D (a 0) = 0 ∧ D (a 1) = 0 := by
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num [extra,combo,Fin.sum_univ_succ,diff,hD.one,hw,(mark a).1]
    at h2 h3 h4 h5 h6
  have hu : up A = 0 :=
    h3.resolve_left (sub_ne_zero.mpr (by exact_mod_cast (show 2*d ≠ 3 by omega)))
  rw [hu] at h4 h5
  constructor
  · linear_combination h5-a 0*(3*h4-h2)/2
  linear_combination h6-a 1*(2*h4-h2)

theorem two (hd : 3 ≤ d) (hD : Leibniz D) (hw : down A = 0) (he : skew A = up A)
    {c : Vec 2} (h : Tested A D d 2 a c l) :
    D (a 0) = 0 ∧ D (a 1) = 0 := by
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num [extra,combo,Fin.sum_univ_succ,diff,hD.one,hw,he,(mark a).1,(mark a).2.1]
    at h2 h3 h4 h5 h6
  have hu : up A = 0 := by
    have ht : (2*d-4:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2*d ≠ 4 by omega))
    apply mul_left_cancel₀ ht
    rw [mul_zero]
    linear_combination h6-h4
  rw [hu] at h2 h3 h5
  constructor
  · linear_combination h2-h6-a 0*(h5-h6)
  linear_combination h3-h6-a 1*(h5-h6)

structure Still (A : Change) : Prop where
  low : down A = 0
  high : up A = 0
  middle : skew A = 0

theorem three (hD : Leibniz D) (hs : Still A)
    {c : Vec 3} (h : Tested A D d 3 a c l) :
    D (a 0) = 0 ∧ D (a 1) = 0 := by
  have ht (n : ℕ) (x : ℂ) : D (n*x) = n*D x := by
    simpa only [nsmul_eq_mul] using map_nsmul D n x
  have h40 (x : ℂ) : D (40*x) = 40*D x := by simpa using ht 40 x
  have h16 (x : ℂ) : D (16*x) = 16*D x := by simpa using ht 16 x
  obtain ⟨hn,ho,hu,_,_⟩ := mark a
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num [extra,combo,Fin.sum_univ_succ,diff,hD.one,hs.low,hs.high,hs.middle,hn,ho,hu,h40,h16]
    at h2 h3 h4 h5 h6
  have he : d*diag A+l = 0 := by
    linear_combination -(h6-10*h5+33*h4-40*h3+16*h2)
  constructor
  · linear_combination h2+a 0*he-(21*h4-5*h5)/16
  linear_combination h3+a 1*he-(5*h4-h5)/4

theorem four (ha : a ∈ domain 4) (hD : Leibniz D) (hs : Still A)
    {c : Vec 4} (h : Tested A D d 4 a c l) : D (a 1) = 0 := by
  obtain ⟨hn,ho,hu,hv,_⟩ := mark a
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num [extra,combo,Fin.sum_univ_succ,diff,hD.one,hs.low,hs.high,hs.middle,hn,ho,hu,hv]
    at h2 h3 h4 h5 h6
  have hi := unique ha (by decide : 4 ≤ 4+3)
  have h0 : a 0 ≠ 0 := by simpa [hv,hn] using hi.ne (show (3:Fin 4) ≠ 0 by decide)
  have h1 : a 0 ≠ 1 := by simpa [hv,ho] using hi.ne (show (3:Fin 4) ≠ 1 by decide)
  have h4' : a 0 ≠ 4 := by simpa [hv,hu] using hi.ne (show (3:Fin 4) ≠ 2 by decide)
  have hz : c (Fin.succ 2) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 h0)
      (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h4')))
    rw [mul_zero]
    linear_combination -(h6-5*h5+4*h4)
  simp only [hz] at h2 h3 h4 h5
  linear_combination h3-a 1*(h2-(21*h4-5*h5)/16)-(5*h4-h5)/4

def Locked (A : Change) (D : ℂ →+ ℂ) (m : ℕ) (a : Vec 2) :=
  ∀ i, i < m → speed A D (nodes a i) = 0

theorem still (hD : Leibniz D) (hm : 3 ≤ m) (hh : Locked A D m a) : Still A := by
  obtain ⟨hn,ho,hu,_,_⟩ := mark a
  have h0 := hh 0 (by omega)
  have h1 := hh 1 (by omega)
  have h2 := hh 2 (by omega)
  have h4 : D 4 = 0 := by
    simpa [hD.one] using map_nsmul D 4 (1:ℂ)
  simp [hn,ho,hu,speed,hD.one,h4] at h0 h1 h2
  rw [h0] at h1 h2
  exact ⟨h0,by linear_combination (h2-4*h1)/12,by linear_combination (h2-16*h1)/12⟩

theorem static (hd : 3 ≤ d) (ha : a ∈ domain m) (hD : Leibniz D) (hh : Locked A D m a)
    (hc : m < 5 → ∃ c : Vec m, ∃ l, Tested A D d m a c l) :
    ∀ i, D (a i) = 0 := by
  suffices D (a 0) = 0 ∧ D (a 1) = 0 by
    intro i;fin_cases i
    · exact this.1
    exact this.2
  by_cases hs : 3 ≤ m
  · have h := still hD hs hh
    have h0 : 4 ≤ m → D (a 0) = 0 := by
      intro hm
      simpa [speed,(mark a).2.2.2.1,h.low,h.high,h.middle] using hh 3 hm
    by_cases hm : 5 ≤ m
    · exact ⟨h0 (by omega),by
        simpa [speed,(mark a).2.2.2.2,h.low,h.high,h.middle] using hh 4 hm⟩
    obtain ⟨c,l,ht⟩ := hc (by omega)
    interval_cases m
    · exact three hD h ht
    exact ⟨h0 le_rfl,four ha hD h ht⟩
  obtain ⟨c,l,ht⟩ := hc (by omega)
  interval_cases m
  · exact first hd hD ht
  · exact one hD (by simpa [speed,(mark a).1] using hh 0 (by decide)) ht
  have hv : down A = 0 := by simpa [speed,(mark a).1] using hh 0 (by decide)
  exact two hd hD hv (by
    symm
    simpa [speed,(mark a).2.1,hD.one,hv,sub_eq_zero] using hh 1 (by decide)) ht
end Curve
end Tangent
end HilbertModality.Rows
