import HilbertModality.RowVelocities

/-! The action of a substitution along the smooth conic in moment coordinates. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι : Type} {k n d : ℕ}
open Infinitesimal

namespace Tangent
variable {R : System} {g : Row} {i j : ℕ} {D : ℂ →+ ℂ}

namespace Curve
open scoped Classical

abbrev Seq := ℕ → ℂ
variable {A : Change} {m t : ℕ}

def moment (d : ℕ) (u : Seq) : Row :=
  fun a ↦ if a.card = d ∧ fits 3 a then u a.sum else 0

theorem supported (d : ℕ) (u : Seq) : Supported d (moment d u) :=
  fun _ h ↦ if_neg (fun e ↦ h e.1)

theorem bounded (d : ℕ) (u : Seq) : Bounded 3 (moment d u) :=
  fun _ h ↦ if_neg (fun e ↦ h e.2)

theorem fit (i j k : ℕ) : fits 3 (mon i j k) := by
  intro l h
  simp only [mon,pure,Multiset.mem_add,Multiset.mem_replicate] at h
  omega

theorem eval (u : Seq) (h : i+j+k = d) :
    moment d u (mon i j k) = u (j+2*k) := by
  rw [moment,if_pos ⟨by rw [mon_card,h],fit i j k⟩]
  congr 1
  simp [mon,pure,mul_comm]

def pick (d t : ℕ) := mon (d-(t-t/2)) (t%2) (t/2)

theorem pick_card (ht : t ≤ 2*d) : (pick d t).card = d := by
  rw [pick,mon_card];omega

theorem apply_pick (u : Seq) (ht : t ≤ 2*d) : moment d u (pick d t) = u t := by
  rw [pick,eval _ (by omega),show t%2+2*(t/2) = t by omega]

theorem mass (a : W) (ha : fits 3 a) : a.sum ≤ 2*a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons i a h =>
    have hx := ha i (by simp)
    have hv := h (fun j hj ↦ ha j (by simp [hj]))
    rw [Multiset.sum_cons,Multiset.card_cons]
    omega

theorem step (u : Seq) (hk : 0 < k) (i : ℕ) :
    shift i (moment (k+1) u) =
      moment k (fun j ↦ if i < 3 then u (i+j) else 0) := by
  funext a
  have hf : fits 3 (i ::ₘ a) ↔ i < 3 ∧ fits 3 a := by
    simp only [fits,Multiset.mem_cons,or_imp,forall_and,forall_eq]
  by_cases ha : a = 0
  · simp [shift_eval,moment,ha,hk.ne',Ne.symm hk.ne']
  simp [shift_eval,ha,moment,hf]
  split_ifs <;> tauto

def atom (d : ℕ) (i : Fin (2*d+1)) := moment d (fun t ↦ if t = i.val then 1 else 0)
def full (d : ℕ) := Set.range (atom d)

theorem capacity (d : ℕ) : Sized d (2*d+1) (full d) := by
  refine ⟨_,rfl,full_pivots (fun i ↦ pick d i.val) (fun i ↦ pick_card (by omega)) ?_⟩
  intro i j
  rw [atom,apply_pick _ (by omega)]
  simp only [Fin.ext_iff]

theorem in_full (d : ℕ) (u : Seq) : moment d u ∈ Submodule.span ℂ (full d) := by
  rw [full,Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ u i.val,?_⟩
  funext a
  by_cases ha : a.card = d ∧ fits 3 a
  · have hu : a.sum < 2*d+1 := Nat.lt_succ_of_le (by rw [← ha.1];exact mass _ ha.2)
    let t : Fin (2*d+1) := ⟨a.sum,hu⟩
    have he (i : Fin (2*d+1)) : a.sum = i.val ↔ t = i := by rw [Fin.ext_iff]
    simp [Finset.sum_apply,atom,moment,ha,he,t]
  simp [Finset.sum_apply,atom,moment,ha]

theorem layered (hm : ∀ k, 0 < k → k ≤ m → coeff H k = 2*k+1) :
    Layered H m full := by
  constructor
  · intro k hk hu;rw [hm _ hk hu];exact capacity _
  · rintro k _ _ _ ⟨i,rfl⟩;exact supported _ _
  rintro k hk _ _ ⟨i,rfl⟩ l
  rw [atom,step _ hk];exact in_full _ _

theorem equal (hg : g ∈ Submodule.span ℂ (full 2)) :
    g (mon 1 0 1) = g (mon 0 2 0) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    rw [atom,eval _ (by decide),eval _ (by decide)]
  | zero => rfl
  | add _ _ _ _ hx hy => rw [Pi.add_apply,Pi.add_apply,hx,hy]
  | smul _ _ _ he => rw [Pi.smul_apply,Pi.smul_apply,he]

structure Conformal (A : Change) : Prop where
  right : lin A 0 2 = 0
  left : lin A 2 0 = 0
  up : lin A 0 1 = 2*lin A 1 2
  down : lin A 2 1 = 2*lin A 1 0
  diag : lin A 2 2 = 2*lin A 1 1 - lin A 0 0

theorem conformal (hv : Valid H R) (hm : Moves R A D) (h2 : R 2 = full 2) : Conformal A := by
  have h (i : Fin 5) :=
    hm.atLevel hv (by decide : 0 < 2)
      (show atom 2 i ∈ R 2 by rw [h2];exact Set.mem_range_self _)
  have e (i : Fin 5) :
      insertions A (mon 1 0 1) (atom 2 i) = insertions A (mon 0 2 0) (atom 2 i) := by
    obtain ⟨g,hg,he⟩ := h i
    rw [hull,h2] at hg
    have hu := equal hg
    rw [← he _ (by simp),← he _ (by simp),rate,rate,
      equal (Submodule.subset_span (show atom 2 i ∈ full 2 from Set.mem_range_self _))] at hu
    exact sub_right_inj.mp hu
  have v := e 0
  have w := e 1
  have x := e 2
  have y := e 3
  have z := e 4
  simp only [atom] at v w x y z
  simp (disch := simp) [formula,simple A (supported 2 _) (bounded 2 _),
    xstep,ystep,zstep,eval] at v w x y z
  exact ⟨z,v,y,w,by linear_combination x⟩

variable (A)

def diag := lin A 0 0
def skew := lin A 1 1 - lin A 0 0
def up := lin A 1 2
def down := lin A 1 0

def diff (D : ℂ →+ ℂ) (d : ℕ) (u : Seq) (t : ℕ) :=
  D (u t) - ((d*diag A+t*skew A)*u t + t*down A*u (t-1) +
    (2*d-t:ℂ)*up A*u (t+1))

variable {A}

set_option maxHeartbeats 700000 in
theorem rate_eq (h : Conformal A) (D : ℂ →+ ℂ) (u : Seq) (hd : i+j+k = d) :
    rate A D (moment d u) (mon i j k) = diff A D d u (j+2*k) := by
  subst d
  have hx : i * orbit A 0 (i-1) j k (moment (i+j+k) u) =
      i * (diag A*u (j+2*k)+2*up A*u (j+2*k+1)) := by
    cases i
    · simp
    simp (disch := omega) [orbit,h.up,h.right,eval,diag,up,show j+1+2*k = j+2*k+1 by omega]
  have hy : j * orbit A 1 i (j-1) k (moment (i+j+k) u) = j *
      (down A*u (j+2*k-1)+(skew A+diag A)*u (j+2*k)+up A*u (j+2*k+1)) := by
    cases j with
    | zero => simp
    | succ j =>
      simp (disch := omega) [orbit,eval,diag,up,down,skew,show j+1+2*k-1 = j+2*k by omega,
        show j+2*(k+1) = j+1+2*k+1 by omega]
  have hz : k * orbit A 2 i j (k-1) (moment (i+j+k) u) =
      k * (2*down A*u (j+2*k-1)+(2*skew A+diag A)*u (j+2*k)) := by
    cases k with
    | zero => simp
    | succ k =>
      simp (disch := omega) [orbit,eval,h.left,h.down,h.diag,diag,down,skew,
        show j+2*(k+1)-1 = j+1+2*k by omega]
      ring_nf
      simp
  rw [top A D (supported _ _) (bounded _ _) rfl,hx,hy,hz,eval _ rfl,diff]
  push_cast
  ring

def power (x : ℂ) : Seq := fun t ↦ x ^ t

theorem test_rate (h : Conformal A) (D : ℂ →+ ℂ) (u : Seq) (ht : t ≤ 2*d) :
    rate A D (moment d u) (pick d t) = diff A D d u t := by
  rw [pick,rate_eq h _ _ (by omega),show t%2+2*(t/2) = t by omega]

def ray (x : ℂ) : Point := fun i ↦ if i < 3 then x^i else 0

theorem ray_zero : ray 0 = axis 0 := by
  funext i
  by_cases hi : i = 0
  · simp [ray,axis,hi]
  simp [ray,axis,hi,zero_pow]

theorem ev_ray (x : ℂ) (a : W) :
    ev (ray x) a = if fits 3 a then x ^ a.sum else 0 := by
  induction a using Multiset.induction_on with
  | empty => simp [ev,fits]
  | cons i a ih =>
    have hf : fits 3 (i ::ₘ a) ↔ i < 3 ∧ fits 3 a := by
      simp only [fits,Multiset.mem_cons,or_imp,forall_and,forall_eq]
    rw [ev_cons,ih,hf,Multiset.sum_cons,pow_add]
    by_cases hi : i < 3 <;> by_cases ha : fits 3 a <;> simp [ray,hi,ha]

theorem power_row (x : ℂ) (d : ℕ) : point (ray x) d = moment d (power x) := by
  funext a
  simp only [point,atDeg,moment,power,ev_ray,ite_and]

theorem separate_powers {ι : Type} {x : ι → ℂ} (hx : Function.Injective x)
    {s : Finset ι} (hs : s.card ≤ k+1) (c : ι → ℂ)
    (he : ∀ t, t ≤ k → ∑ i ∈ s, c i * x i ^ t = 0) (i) (hi : i ∈ s) : c i = 0 := by
  have hd : Distinct (fun i j ↦ if j = 0 then 1 else x i) := by
    constructor
    · intro i h;simpa using congrFun h 0
    intro i j hij
    exact ⟨0,1,by simpa using hx.ne hij.symm⟩
  apply hd.indep s hs c _ i hi
  intro a ha
  have h : ∃ t ≤ a.card, ∀ j, ev (fun b ↦ if b = 0 then 1 else x j) a = x j ^ t := by
    clear ha
    induction a using Multiset.induction_on with
    | empty => exact ⟨0,le_rfl,by simp [ev]⟩
    | cons j a ih =>
      obtain ⟨t,ht,ht'⟩ := ih
      by_cases hj : j = 0
      · exact ⟨t,by simp;omega,by simp [ev_cons,ht',hj]⟩
      exact ⟨t+1,by simpa using ht,by simp [ev_cons,ht',hj,pow_succ',mul_comm]⟩
  obtain ⟨t,ht,ht'⟩ := h
  simp only [ht']
  exact he t (by omega)

theorem size {x : Seq} (hx : Function.Injective (fun i : Fin m ↦ x i.val))
    (hm : m ≤ 2*d+1) : Sized d m (points (ray ∘ x) d m) := by
  refine ⟨_,rfl,full_of_coeff ?_⟩
  intro c h i
  refine separate_powers hx (s := Finset.univ) (k := 2*d) (by simpa) c ?_ i (Finset.mem_univ _)
  intro t ht
  simpa only [Function.comp_apply,power_row,apply_pick _ ht,power] using
    h (pick d t) (pick_card ht)

def speed (A : Change) (D : ℂ →+ ℂ) (x : ℂ) :=
  D x - (down A + x*skew A - x^2*up A)

theorem recurrence (A : Change) (hD : Leibniz D) (d : ℕ) (x : ℂ) (t : ℕ) :
    diff A D d (power x) (t+1) - x*diff A D d (power x) t = speed A D x * x^t := by
  unfold diff power speed
  rw [pow_succ,hD (x^t) x]
  cases t
  · norm_num;ring
  simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem fixed {x : Seq} (hx : Function.Injective (fun i : Fin m ↦ x i.val))
    (hm : m ≤ 2*d) (hD : Leibniz D) (i : Fin m) (c : Vec m)
    (h : ∀ t, t ≤ 2*d → diff A D d (power (x i)) t = ∑ j, c j*x j.val^t) :
    speed A D (x i) = 0 := by
  let v := fun j : Fin m ↦ c j * (x j - x i) - if i = j then speed A D (x i) else 0
  have hi := i.isLt
  have hv : v i = 0 := by
    apply separate_powers hx (s := Finset.univ) (k := 2*d-1) (by simp;omega)
      v _ i (Finset.mem_univ i)
    intro t ht
    have hu := recurrence A hD d (x i) t
    rw [h (t+1) (by omega),h t (by omega),Finset.mul_sum,← Finset.sum_sub_distrib] at hu
    simp only [v,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    rw [sub_eq_zero,← hu]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ];ring
  simpa [v] using hv
end Curve
end Tangent
end HilbertModality.Rows
