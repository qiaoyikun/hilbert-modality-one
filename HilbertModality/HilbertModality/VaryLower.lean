import HilbertModality.RowChoice
import HilbertModality.RowSparse
import HilbertModality.CubicResult

noncomputable section
namespace HilbertModality.Rows.Vary
open TopLayer

structure Shape (H : HF) (n d q t : ℕ) : Prop where
  adm : Admissible H
  depth : 2 ≤ d
  len : d ≤ lastDegree H
  pos : 0 < n
  upper : n ≤ embDim H
  space : monomialCount n (d-1) ≤ coeff H (d-1)
  marked : q ≤ n
  tail : q ≤ d+1
  rank : coeff H d = q+t
  after : coeff H (d+1) = q
  bound : q+t ≤ monomialCount n d

variable {H : HF} {n d q t : ℕ} (h : Shape H n d q t)
def data (H : HF) (q : ℕ) (x : Coeff n d t) :=
  extend H (place (lex H) d (Set.range (family q x))) d axis

include h
theorem at_d (x : Coeff n d t) : data H q x d = Set.range (family q x) := by
  rw [data,initial h.len le_rfl,place,if_pos rfl]

theorem low (x : Coeff n d t) : data H q x 1 = plain (Lex.box (embDim H) 1) := by
  have := h.depth
  rw [data,initial h.len (by omega),place,if_neg (by omega),lex_first]

theorem valid {x : Coeff n d t} (hx : x ∈ good n d q t) : Valid H (data H q x) := by
  have ht := h.depth
  apply axes h.adm (by omega) (h.after.trans_le h.tail)
  · apply lex_insert h.adm ht h.space _ (by
      rintro _ ⟨i,rfl⟩;exact Vary.bound h.marked x i)
    exact sized _ (by simp [h.rank]) hx
  intro i hi
  rw [h.after] at hi
  rw [hull,place,if_pos rfl]
  exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩

theorem hom (x : Coeff n d t) (k : ℕ) (hk : 0 < k) (f) (hf : f ∈ data H q x k) :
    Supported k f := by
  rcases lt_trichotomy k d with hk'|rfl|hk'
  · rw [data,initial h.len hk'.le,place,if_neg hk'.ne] at hf
    exact (lex_layered h.adm d).homogeneous _ hk hk'.le _ hf
  · rw [at_d h] at hf
    obtain ⟨i,rfl⟩ := hf
    exact (Vary.bound h.marked x i).1
  by_cases he : k ≤ lastDegree H
  · rw [data,later he hk'] at hf
    obtain ⟨i,rfl⟩ := hf
    exact point_support _ _
  simp [data,extend,stop,he] at hf

theorem letters {x : Coeff n d t} (B : Model H (data H q x)) : B.letters (embDim H) := by
  apply letters_box B (low h x)
  exact fun k hk f hf _ _ ↦ hom h x k (by omega) f hf _ (by simp;omega)

theorem sparse {x y : Coeff n d t} (hx : x ∈ good n d q t)
    {B : Model H (data H q x)} {C : Model H (data H q y)} {u : Arrow B C}
    {A : Mat (embDim H) (embDim H)} (hu : u.Has (sub A)) :
    Sparse q (part h.upper A) := by
  by_cases he : d+1 ≤ lastDegree H
  · have hh (z : Coeff n d t) : data H q z (d+1) = points axis (d+1) q := by
      rw [data,later he (by omega),h.after]
    exact Arrow.sparse hu (valid h hx) (by have := h.depth; omega) (hh x) (hh y) _
  have hz : q = 0 := h.after.symm.trans (beyond (by omega))
  exact fun _ _ _ hj ↦ by omega

end HilbertModality.Rows.Vary

/-! The free part of the degree-d quotient modulo changes of bases.
The contribution of each marked coordinate point removes n-1 entries. -/
namespace HilbertModality.Rows.Vary
open Lex TopLayer

variable {H : HF} {n d q t : ℕ}

theorem lower (h : Shape H n d q t)
    (hg : q + n*(n-q) ≤ t * (monomialCount n d - (q+t))) : ModalityAtLeast H 1 := by
  let w : Fin t × Box n d → W := fun i ↦ i.2.val
  have hw (i) : (w i).card = d := (mem_box.mp i.2.property).1
  let b := q + n*(n-q) + t*(q+t) - 1
  have hb : natDim (b+1) ≤ affineDim (good n d q t) := by
    have ht := h.depth
    rw [dim (by omega) h.bound,natDim_le_natDim]
    have hn := h.pos
    have h₁ : 0 < q + n*(n-q) := by
      by_cases hh : q = 0
      · simp [hh,Nat.mul_pos hn hn]
      omega
    unfold b
    rw [Nat.mul_sub t] at hg
    omega
  refine Rows.count _ (data H q) (fun x ↦ valid h) hb ?_
  intro y hy C
  refine ⟨Sparse.image n q w (family q y) Prod.fst,?_,?_⟩
  · simpa [b] using Sparse.dimension h.pos h.marked
      (show 0 < d by have := h.depth;omega) w hw (family q y) Prod.fst
  intro x hx B u
  obtain ⟨A,hA⟩ := u.matrix (letters h B) (letters h C)
  have hmem (i) : free x i ∈ reads (data H q x) := by
    apply read (k := d) (by have := h.depth;omega)
    rw [at_d h]
    exact ⟨.inr i,rfl⟩
  choose c hc using fun i ↦ Arrow.coefficients hA (valid h hy)
    (by have := h.depth;omega : 0 < d) (at_d h y) (hmem i) (free_hom x i).1
  refine ⟨part h.upper A,fun p ↦ c p.1 p.2,sparse h hx hA,?_⟩
  rintro ⟨i,a⟩
  rw [← free_at x i a,hc i a.val (mem_box.mp a.property).1]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (c i j * ·)
    (restrict_pull A h.upper a.val (mem_box.mp a.property).2 _ (Vary.bound h.marked y j).2)

end HilbertModality.Rows.Vary

namespace HilbertModality.Rows
variable {H : HF} {n d : ℕ}

theorem vary (ha : Admissible H) (hd : 2 ≤ d) (he : d ≤ lastDegree H)
    (hn : 0 < n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1)) (hq : coeff H (d+1) ≤ n)
    (ht : coeff H (d+1) ≤ d+1) (hr : coeff H (d+1) ≤ coeff H d)
    (hb : coeff H d ≤ monomialCount n d)
    (hg : coeff H (d+1) + n*(n-coeff H (d+1)) ≤
      (coeff H d - coeff H (d+1)) * (monomialCount n d - coeff H d)) :
    ModalityAtLeast H 1 := by
  have h : Vary.Shape H n d (coeff H (d+1)) (coeff H d - coeff H (d+1)) :=
    ⟨ha,hd,he,hn,hu,hm,hq,ht,by omega,rfl,by omega⟩
  apply Vary.lower h
  rwa [Nat.add_sub_of_le hr]

end HilbertModality.Rows

/-! Strict drops after complete lower layers, including spectator variables. -/
namespace HilbertModality.Rows
variable {n d q m D : ℕ} {H : HF}

theorem higher_count (hn : 3 ≤ n) (hd : 3 ≤ d) : n*n < monomialCount n d := by
  induction d, hd using Nat.le_induction with
  | base => have := CubicForm.count hn;omega
  | succ d _ ih =>
    rw [monomialCount,← Nat.multichoose_eq] at ih ⊢
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.multichoose_succ_succ]
    exact ih.trans_le (Nat.le_add_left _ _)

theorem binary_monomials (d : ℕ) : monomialCount 2 d = d+1 := by
  rw [monomialCount,show 2+d-1 = d+1 by omega]
  simp

theorem vary_ineq (hn : 2 ≤ n) (hq : q ≤ n) (h₁ : n*n < D) (h₂ : q < m) (h₃ : m < D) :
    q + n*(n-q) ≤ (m-q)*(D-m) := by
  have hh : n*(n-q) + n*q = n*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hq]
  have ht : q + q ≤ n*q := by simpa [two_mul] using Nat.mul_le_mul_right q hn
  have hp : 1 ≤ m-q := by omega
  have hr : 1 ≤ D-m := by omega
  nlinarith only [show q + n*(n-q) + 1 ≤ (m-q)+(D-m) by omega,hp,hr]

theorem strict_drop (ha : Admissible H) (hd : 3 ≤ d) (he : d ≤ lastDegree H)
    (hn : 2 ≤ n) (hu : n ≤ embDim H)
    (hc : 3 ≤ n ∨ 4 ≤ d)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : coeff H (d+1) ≤ n) (ht : coeff H (d+1) ≤ d+1) (hr : coeff H (d+1) < coeff H d)
    (hb : coeff H d < monomialCount n d) : ModalityAtLeast H 1 := by
  refine vary ha (by omega) he (by omega) hu hm hq ht hr.le hb.le (vary_ineq hn hq ?_ hr hb)
  by_cases h : n = 2
  · subst n;rw [binary_monomials];omega
  exact higher_count (by omega) hd

theorem ternary_drop (ha : Admissible H) (he : 3 ≤ lastDegree H) (hn : 3 ≤ embDim H)
    (hm : 6 ≤ coeff H 2) (hb : coeff H 3 < 10)
    (hc : coeff H 4 ≤ 3) (hd : coeff H 4 < coeff H 3) : ModalityAtLeast H 1 :=
  strict_drop ha (by decide : 3 ≤ 3) he (by decide : 2 ≤ 3) hn (.inl le_rfl)
    hm hc (hc.trans (by decide)) hd hb

theorem quad_twice (n : ℕ) : monomialCount n 2 * 2 = n*(n+1) := by
  simpa [monomialCount,Nat.mul_comm] using (Nat.succ_mul_choose_eq n 1).symm

theorem quad_drop_ineq (hn : 4 ≤ n) (hq : 1 ≤ q) (ht : q ≤ 3) (hm : 6 ≤ m)
    (hb : m + 2 ≤ monomialCount n 2) :
    q + n*(n-q) ≤ (m-q)*(monomialCount n 2-m) := by
  have hu := quad_twice n
  have hh : n*(n-q) + n*q = n*n := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have hp : 2 ≤ m-q := by omega
  have hr : 2 ≤ monomialCount n 2-m := by omega
  have ht' : 4*q ≤ n*q := Nat.mul_le_mul_right q hn
  have h₀ : q + n*(n-q) + 4 ≤ 2*((m-q)+(monomialCount n 2-m)) := by
    rw [Nat.mul_add n n 1,mul_one] at hu
    omega
  nlinarith only [h₀,hp,hr]

theorem quadratic_drop (ha : Admissible H) (he : 3 ≤ lastDegree H) (hn : 4 ≤ embDim H)
    (hm : 6 ≤ coeff H 2) (hb : coeff H 2 + 2 ≤ monomialCount (embDim H) 2)
    (hc : coeff H 3 ≤ 3) : ModalityAtLeast H 1 := by
  have hp := pos ha.wellFormed (by decide : 0 < 3) he
  exact vary ha (by decide : 2 ≤ 2) (by omega) (by omega) le_rfl
    (by simp [monomialCount,embDim]) (hc.trans (by omega)) hc (hc.trans (by omega)) (by omega)
    (quad_drop_ineq hn hp hc hm hb)

end HilbertModality.Rows
