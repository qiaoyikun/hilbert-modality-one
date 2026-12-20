import HilbertModality.FanScale

/-! Detect a projective frame in the last layer before a drop. -/
noncomputable section
namespace HilbertModality.Rows.Frame
open TopLayer Lex
variable {H : HF} {R : System} {k n b i j : ℕ}

def one (n : ℕ) : Point := fun j ↦ if j < n then 1 else 0
def pt (n i : ℕ) := if i < n then axis i else one n

theorem active (n i) : Active n (pt n i) := by
  rw [pt];split
  · exact axis_active (by assumption)
  exact fun j hj ↦ if_neg hj.not_gt

theorem nonzero (hn : 0 < n) (i) : pt n i ≠ 0 := by
  rw [pt];split
  · exact axis_ne _
  intro hh
  simpa [one,hn] using congrFun hh 0

theorem ax (hi : i < n) : pt n i = axis i := if_pos hi

@[simp] theorem last (n) : pt n n = one n := if_neg (lt_irrefl _)

theorem diffAxis (q : ℕ) : Distinct (fun i : Fin q ↦ axis i.val) := by
  refine ⟨fun _ ↦ axis_ne _,fun i j hij ↦ ⟨i.val,j.val,?_⟩⟩
  have hm : i.val ≠ j.val := fun e ↦ hij (Fin.ext e)
  simp [axis,hm]

theorem mixed (n i k : ℕ) (hn : 2 ≤ n) (hi : i ≤ n) :
    ev (pt n i) (0 ::ₘ 1 ::ₘ pure 0 k) = if i = n then 1 else 0 := by
  rcases hi.eq_or_lt with rfl|hh
  · simp [one,ev_cons,show 0 < i by omega,show 1 < i by omega]
  rw [ax hh,if_neg hh.ne,ev_cons,ev_cons]
  by_cases h0 : i = 0
  · simp [h0,axis]
  simp [axis,Ne.symm h0]

theorem full (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Full k (fun i : Fin (n+1) ↦ point (pt n i.val) k) := by
  apply full_of_coeff
  intro c hc
  let z : Fin (n+1) := ⟨n,by omega⟩
  have hz : c z = 0 := by
    have he := hc (0 ::ₘ 1 ::ₘ pure 0 (k-2)) (by simp;omega)
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _),point_at _ (by simp;omega),
      mixed _ _ _ hn le_rfl,if_pos rfl,mul_one] at he
    · exact he
    intro i _ hi
    rw [point_at _ (by simp;omega),mixed _ _ _ hn (by omega),
      if_neg (fun e ↦ hi (Fin.ext e)),mul_zero]
  intro i
  by_cases hi : i = z
  · rwa [hi]
  have hn' : i.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e ↦ hi (Fin.ext e))
  have he := hc (pure i.val k) (by simp)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
  · simpa [point_at _ (pure_card _ _),ax hn',axis] using he
  intro j _ hj
  by_cases hj' : j = z
  · rw [hj',hz,zero_mul]
  have hl : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun e ↦ hj' (Fin.ext e))
  simp [point_at _ (pure_card _ _),ax hl,axis,show i.val ≠ j.val from fun e ↦ hj (Fin.ext e.symm),
    show k ≠ 0 by omega]

def Mixed (n : ℕ) (a : W) := fits n a ∧ ∀ i, ev (axis i) a = 0

theorem ev_one {a : W} (ha : fits n a) : ev (one n) a = 1 := by
  induction a using Multiset.induction_on with
  | empty => rfl
  | cons i a ih =>
    rw [ev_cons,ih (fun _ hh ↦ ha _ (Multiset.mem_cons_of_mem hh)),one,
      if_pos (ha i (Multiset.mem_cons_self _ _)),one_mul]

theorem common {a a' : W} (ha : Mixed n a) (hb : Mixed n a') (hc : a.card = k)
    (hc' : a'.card = k) {v} (hv : v ∈ Submodule.span ℂ (points (pt n) k (n+1))) :
    v a = v a' := by
  induction hv using Submodule.span_induction with
  | mem v hm =>
    obtain ⟨i,rfl⟩ := hm
    dsimp only
    rw [point_at _ hc,point_at _ hc',pt]
    split
    · rw [ha.2,hb.2]
    rw [ev_one ha.1,ev_one hb.1]
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply,hx,hy]
  | smul c x _ hx => simp only [Pi.smul_apply,hx]

theorem pair {a : W} (hi : i < n) (hj : j < n) (hd : i ≠ j) (ha : fits n a) :
    Mixed n (i ::ₘ j ::ₘ a) := by
  constructor
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|hx
    · exact hi
    · exact hj
    exact ha _ hx
  intro x
  rw [ev_cons,ev_cons]
  by_cases he : i = x
  · subst x;simp [axis,Ne.symm hd]
  simp [axis,he]

theorem onFrame {q : Point} (ha : Active n q) (hn : q ≠ 0) (hd : 2 ≤ k)
    (hmore : 3 ≤ k ∨ 3 ≤ n)
    (he : ∀ a a' : W, Mixed n a → Mixed n a' → a.card = k → a'.card = k →
      ev q a = ev q a') :
    ∃ i : Fin (n+1), ∃ c : ℂ, c ≠ 0 ∧ q = c • pt n i.val := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change q x ≠ 0 at hx
  have hix : x < n := lt_of_not_ge (fun h ↦ hx (ha x h))
  by_cases hy : ∀ y, x ≠ y → q y = 0
  · refine ⟨⟨x,by omega⟩,q x,hx,?_⟩
    change q = q x • pt n x
    rw [ax hix]
    funext j
    by_cases hj : j = x
    · simp [axis,hj]
    simp [axis,hj,hy j (Ne.symm hj)]
  obtain ⟨y,h'⟩ := not_forall.mp hy
  obtain ⟨hxy,hy⟩ := _root_.not_imp.mp h'
  have hiy : y < n := lt_of_not_ge (fun h ↦ hy (ha y h))
  have all (z) (hz : z < n) (hzx : x ≠ z) : q y = q z := by
    have hf := (mem_box.mp (axis_box (k-2) hix)).2
    have hh := he _ _ (pair hix hiy hxy hf) (pair hix hz hzx hf) (by simp;omega) (by simp;omega)
    simp only [ev_cons,ev_pure] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ hx) (mul_left_cancel₀ hx hh)
  have hq : q x = q y := by
    rcases hmore with hk|hs
    · have hf (z) (hz : z < n) : fits n (z ::ₘ pure x (k-3)) := by
        intro a ha
        rcases Multiset.mem_cons.mp ha with rfl|hh
        · exact hz
        exact (mem_box.mp (axis_box (k-3) hix)).2 _ hh
      have hh := he _ _ (pair hix hiy hxy (hf x hix)) (pair hix hiy hxy (hf y hiy))
        (by simp;omega) (by simp;omega)
      simp only [ev_cons,ev_pure] at hh
      exact mul_right_cancel₀ (pow_ne_zero _ hx) (mul_left_cancel₀ hy (mul_left_cancel₀ hx hh))
    have hz : ∃ z, z < n ∧ x ≠ z ∧ y ≠ z := by
      by_cases h : x = 0 ∨ y = 0
      · by_cases h' : x = 1 ∨ y = 1
        · exact ⟨2,by omega,by omega,by omega⟩
        exact ⟨1,by omega,by omega,by omega⟩
      exact ⟨0,by omega,by omega,by omega⟩
    obtain ⟨z,hz,hxz,hyz⟩ := hz
    have hf := (mem_box.mp (axis_box (k-2) hiy)).2
    have hh := he _ _ (pair hiy hix (Ne.symm hxy) hf) (pair hiy hz hyz hf)
      (by simp;omega) (by simp;omega)
    simp only [ev_cons,ev_pure] at hh
    exact (mul_right_cancel₀ (pow_ne_zero _ hy)
      (mul_left_cancel₀ hy hh)).trans (all z hz hxz).symm
  refine ⟨⟨n,by omega⟩,q x,hx,?_⟩
  change q = q x • pt n n
  rw [last]
  funext z
  by_cases hz : z < n
  · rw [Pi.smul_apply,one,if_pos hz,smul_eq_mul,mul_one]
    by_cases h : x = z
    · rw [h]
    exact (hq.trans (all z hz h)).symm
  simp [ha _ (by omega : n ≤ z),one,hz]

theorem rigid {A : Subst n}
    (he : ∀ j : Fin (n+1), ∃ c : ℂ, c ≠ 0 ∧ act A (pt n j.val) = c • pt n j.val) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j, j < n → act A (axis j) = c • axis j := by
  obtain ⟨c,hc,hz⟩ := he ⟨n,by omega⟩
  change act A (pt n n) = c • pt n n at hz
  rw [last] at hz
  refine ⟨c,hc,fun j hj ↦ ?_⟩
  obtain ⟨a,_,ha⟩ := he ⟨j,by omega⟩
  change act A (pt n j) = a • pt n j at ha
  rw [ax hj] at ha
  have hh := congrFun hz j
  rw [act,Finset.sum_eq_single_of_mem (⟨j,hj⟩ : Fin n) (Finset.mem_univ _)] at hh
  · rw [← act_axis A,show (⟨j,hj⟩ : Fin n).val = j from rfl,ha] at hh
    simp [one,hj,axis] at hh
    exact hh ▸ ha
  intro l _ hl
  obtain ⟨v,_,hv⟩ := he l.castSucc
  change act A (pt n l.val) = v • pt n l.val at hv
  rw [ax l.isLt] at hv
  rw [← act_axis A,hv]
  simp [axis,show j ≠ l.val from fun e ↦ hl (Fin.ext e.symm)]

structure Setup (H : HF) (R : System) (n k b : ℕ) : Prop where
  adm : Admissible H
  dim : 2 ≤ n
  deg : 2 ≤ k
  more : 3 ≤ k ∨ 3 ≤ n
  low : R 1 = plain (box n 1)
  top : R k = points (pt n) k (n+1)
  base : Layered H k R
  pos : 0 < b
  size : b ≤ n
  small : b ≤ k+1
  count : coeff H (k+1) = b

variable (h : Setup H R n k b)
include h

theorem mark (S : ℕ → System) (hv : ∀ s, Valid H (S s))
    (hs : ∀ s l, l ≤ k → S s l = R l) (hl : ∀ s, ∀ B : Model H (S s), B.letters n)
    (hi : ∀ s t, ∀ B : Model H (S s), ∀ C : Model H (S t),
      ∀ u : Arrow B C, ∀ A : Subst n, u.Has A → ∀ c : ℂ, c ≠ 0 →
      (∀ j, j < n → act A (axis j) = c • axis j) → s = t) : ModalityAtLeast H 1 := by
  have := h.dim;have := h.deg
  let p := fun (_ : ℕ) (i : Fin (n+1)) ↦ pt n i.val
  have h1 (s) := (hs s 1 (by omega)).trans h.low
  have hk (s) := (hs s k le_rfl).trans h.top
  refine labeled S hv h1 hl p (fun _ _ ↦ active _ _) p ?_ ?_
  · intro s t B C u A hu i
    have hp := active n i.val
    have hn := nonzero (by omega : 0 < n) i.val
    refine onFrame (Arrow.active hu (hl _ B) (h1 _) hp)
      (Arrow.act_ne hu (hl _ B) (hl _ C) (h1 _) hp hn) h.deg h.more ?_
    have ht : point (pt n i.val) k ∈ S t k := by rw [hk];exact ⟨i,rfl⟩
    obtain ⟨f,hf,he⟩ := u.transport hu (hv s) (by omega : 0 < k) (read (by omega) ht)
      (fun _ ha ↦ point_support _ _ _ ha.ne')
    rw [hk] at hf
    intro a a' ha ha' hc hc'
    rw [← pull_point _ _ hc,← pull_point _ _ hc',he _ hc,he _ hc',common ha ha' hc hc' hf]
  intro s t B C u A hu he
  obtain ⟨c,hc,ha⟩ := rigid he
  exact hi s t B C u A hu c hc ha
end HilbertModality.Rows.Frame
