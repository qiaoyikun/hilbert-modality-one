import HilbertModality.PairTail

noncomputable section
namespace HilbertModality.Rows.Pair.Strict
open Lex TopLayer
variable {H : HF} {d q t : ℕ}

abbrev Label := Bool × Fin 3
def dim (q : ℕ) : ℕ := if q ≤ 1 then 5 else 3
def line (b : Bool) : Vec 3 := if b then ![0,1,-1] else ![1,0,0]

def bottom (q : ℕ) (l : Fin 3) (x : Vec (dim q)) (j : Fin 3) :=
  if q ≤ 1 then Tail.get x (2+j.val) else if j = l then Tail.get x 2 else 0

def mat (q : ℕ) (s : Label) (x : Vec (dim q)) : Subst 3 := fun i j ↦
  if i = 0 then Tail.get x 0 * line s.1 j
  else if i = 1 then Tail.get x 1 * line (!s.1) j + bottom q s.2 x j
  else bottom q s.2 x j

theorem poly {Ω α : Type} {z : Ω → α → ℂ} {v : Ω → Vec (dim q)}
    (hv : ∀ i, PolyOn z (fun x ↦ v x i)) (s : Label) (i : ℕ) (j : Fin 3) :
    PolyOn z (fun x ↦ mat q s (v x) i j) := by
  have hg (k) : PolyOn z (fun x ↦ Tail.get (v x) k) := by
    by_cases hk : k < dim q
    · simp only [Tail.get,dif_pos hk];exact hv _
    simp only [Tail.get,dif_neg hk];exact PolyOn.const _ _
  have ht : PolyOn z (fun x ↦ bottom q s.2 (v x) j) := by
    by_cases hq : q ≤ 1
    · simp only [bottom,if_pos hq];exact hg _
    simp only [bottom,if_neg hq]
    by_cases hj : j = s.2
    · simp only [if_pos hj];exact hg _
    simp only [if_neg hj];exact PolyOn.const _ _
  by_cases hi : i = 0
  · simp only [mat,if_pos hi];exact (hg _).mul (PolyOn.const _ _)
  simp only [mat,if_neg hi]
  by_cases hi' : i = 1
  · simp only [if_pos hi'];exact ((hg _).mul (PolyOn.const _ _)).add ht
  simp only [if_neg hi'];exact ht

theorem scale (s : Label) (x : Vec (dim q)) (c : ℂ) :
    mat q s (fun i ↦ c*x i) = fun i ↦ c • mat q s x i := by
  have hg (k) : Tail.get (fun i ↦ c*x i) k = c * Tail.get x k := by
    by_cases hk : k < dim q <;> simp [Tail.get,hk]
  have ht (j) : bottom q s.2 (fun i ↦ c*x i) j = c * bottom q s.2 x j := by
    simp only [bottom,hg,mul_ite,mul_zero]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,mat,hg,ht,mul_ite,mul_add,mul_assoc]

section
variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Subst 3}

variable (h : Action u A)
include h

theorem lines : ∃ (b : Bool) (a c : ℂ), ∀ j, A 0 j = a * line b j ∧
    diff A j = c * line (!b) j := by
  rcases branches h with ⟨hx,hy,hz,he⟩|⟨hx,he,hy,hz⟩
  · refine ⟨false,A 0 0,diff A 1,?_⟩
    have ht : diff A 2 = -diff A 1 := by linear_combination he
    intro j
    fin_cases j <;> simp [line,hx,hy,hz,ht]
  refine ⟨true,A 0 1,diff A 0,?_⟩
  have ht : A 0 2 = -A 0 1 := by linear_combination he
  intro j
  fin_cases j <;> simp [line,hx,hy,hz,ht]

theorem pack (hu : q ≤ 3) (hm : Mark A q) :
    ∃ s : Label, ∃ x : Vec (dim q), (∃ i, x i ≠ 0) ∧
      ∀ i, i < 3 → ∀ j, A i j = mat q s x i j := by
  obtain ⟨b,a,c,he⟩ := lines h
  obtain ⟨j,hj⟩ := h.has.row h.first (by decide : 0 < 3)
  have ha : a ≠ 0 := left_ne_zero_of_mul ((he j).1 ▸ hj)
  have hh (x : Vec (dim q)) (l) (h0 : Tail.get x 0 = a) (h1 : Tail.get x 1 = c)
      (h2 : ∀ j, bottom q l x j = A 2 j) :
      (∃ i, x i ≠ 0) ∧ ∀ i, i < 3 → ∀ j, A i j = mat q (b,l) x i j := by
    have hp : 0 < dim q := by unfold dim;split <;> decide
    refine ⟨⟨⟨0,hp⟩,?_⟩,?_⟩
    · rw [Tail.get,dif_pos hp] at h0; exact h0.trans_ne ha
    intro i hi j
    interval_cases i
    · simpa [mat,h0] using (he j).1
    · have h' := (he j).2
      rw [diff,sub_eq_iff_eq_add] at h'
      simpa [mat,h1,h2] using h'
    simp [mat,h2]
  by_cases hq : q ≤ 1
  · let x : Vec (dim q) := fun i ↦ if i.val = 0 then a else if i.val = 1 then c
      else A 2 ⟨i.val-2,by have h' : dim q = 5 := if_pos hq;omega⟩
    refine ⟨(b,0),x,hh x 0 ?_ ?_ ?_⟩
    · simp [Tail.get,dim,hq,x]
    · simp [Tail.get,dim,hq,x]
    intro j
    fin_cases j <;> simp [bottom,hq,Tail.get,dim,x]
  obtain ⟨l,hl⟩ := last_row h (by omega) hu hm
  let x : Vec (dim q) := fun i ↦ if i.val = 0 then a else if i.val = 1 then c else A 2 l
  refine ⟨(b,l),x,hh x l ?_ ?_ ?_⟩
  · simp [Tail.get,dim,hq,x]
  · simp [Tail.get,dim,hq,x]
  intro j
  by_cases hj : j = l
  · simp [bottom,hq,Tail.get,dim,x,hj]
  simp [bottom,hq,hj,hl _ hj]

end

abbrev X (d t : ℕ) := Fin t × Slot d → ℂ

def family (q : ℕ) (x : X d t) : Fin q ⊕ Fin t → Row :=
  Sum.elim (fun i ↦ point (axis i.val) d) (fun i ↦ elem d (fun j ↦ x (i,j)))
def good (d q t : ℕ) := {x : X d t | Full d (family q x)}

theorem normal (hd : 0 < d) (hq : q ≤ 3) (x : X d t) (i) :
    Normal d (family q x i) := by
  rcases i with i|i
  · exact normal_axis (i.isLt.trans_le hq) d
  exact elem_normal hd (fun j ↦ x (i,j))

theorem pure_chart (hd : 0 < d) {i : ℕ} (hi : i < 3) : pure i d ∈ chart d := by
  have hm := normalized hd (axis_box d hi)
  have he : norm (pure i d) = pure i d := by
    by_cases hn : i = 0
    · subst i
      rw [norm,small (mem_box.mp (axis_box d (by decide : 0 < 2))).2,ite_self]
    exact if_neg (fun h ↦ hn (Multiset.mem_replicate.mp h).2.symm)
  rwa [he] at hm

theorem nonempty (hd : 0 < d) (hq : q ≤ 3) (ht : q+t ≤ 2*d+1) :
    (good d q t).Nonempty := by
  have hh : (pureSet q d).card + t ≤ (chart d).card := by
    rw [count hd];exact (Nat.add_le_add_right pure_bound _).trans ht
  obtain ⟨a,ha,he⟩ := select _ _ hh
  let x : X d t := fun p ↦ delta (a p.1) p.2.val
  let w : Fin q ⊕ Fin t → W := Sum.elim (fun i ↦ pure i.val d) a
  have hneq (i : Fin q) (j : Fin t) : a j ≠ pure i.val d :=
    fun h ↦ (he j).2 (h ▸ pure_mem i.isLt)
  have hw : Function.Injective w := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Fin.ext (not_ne_iff.mp fun h' ↦ pure_ne hd h' h))
    · exact (hneq i j h.symm).elim
    · exact (hneq j i h).elim
    exact congrArg Sum.inr (ha h)
  have hm (i) : w i ∈ chart d := by
    rcases i with i|i
    · exact pure_chart hd (i.isLt.trans_le hq)
    exact (he i).1
  refine ⟨x,full_pivots w (fun i ↦ (mem_box.mp (info hd (hm i)).1).1) ?_⟩
  intro i j
  have hj : family q x j (w i) = delta (w j) (w i) := by
    rcases j with j|j
    · exact congrFun (point_axis _ _) _
    exact elem_at hd (fun l ↦ x (j,l)) ⟨w i,hm i⟩
  simp only [hj,delta,hw.eq_iff]

theorem dimension (hd : 0 < d) (hq : q ≤ 3) (ht : q+t ≤ 2*d+1) :
    affineDim (good d q t) = natDim (t * (2*d+1)) := by
  have hp (i) (a : W) : PolyOn id (fun x : X d t ↦ family q x i a) := by
    rcases i with i|i
    · exact PolyOn.const id _
    change PolyOn id (fun x : X d t ↦ elem d (fun j ↦ x (i,j)) a)
    by_cases ha : a ∈ box 3 d
    · simp only [elem,dif_pos ha];exact PolyOn.coord id _
    simp only [elem,dif_neg ha];exact PolyOn.const id _
  rw [good,Quad.dim_of_algebraic_compl (full_open hp d) (nonempty hd hq ht),Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,count hd]
end HilbertModality.Rows.Pair.Strict
