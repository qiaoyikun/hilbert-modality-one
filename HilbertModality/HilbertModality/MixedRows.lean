import HilbertModality.LineLower
import HilbertModality.RowChoice
import HilbertModality.RowMissing

/-! A binary cubic layer together with a separate generator z. The generator
may also have a square and a cube. -/
noncomputable section
namespace HilbertModality.Rows.Mixed
open Lex TopLayer
variable {H : HF} {k i : ℕ}

structure Shape (H : HF) : Prop where
  adm : Admissible H
  first : embDim H = 3
  len : 3 ≤ lastDegree H
  shape : (coeff H 2 = 3 ∧ coeff H 3 = 4) ∨
    (coeff H 2 = 4 ∧ (coeff H 3 = 4 ∨ coeff H 3 = 5))
  tail : coeff H 4 ≤ 3

def pieces (H : HF) (k : ℕ) :=
  if k+1 < coeff H k then insert (pure 2 k) (box 2 k) else box 2 k

theorem piece {a : W} : a ∈ pieces H k ↔
    a ∈ box 2 k ∨ k+1 < coeff H k ∧ a = pure 2 k := by
  unfold pieces;split <;> simp_all [or_comm]

theorem full (H : HF) (k : ℕ) : plain (box 2 k) ⊆ plain (pieces H k) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := plain_mem hp
  exact delta_mem (piece.mpr (.inl ha))

theorem hom {p : Row} (hp : p ∈ plain (pieces H k)) : Supported k p ∧ Bounded 3 p := by
  obtain ⟨a,ha,rfl⟩ := plain_mem hp
  apply box_mem
  apply delta_mem
  rcases piece.mp ha with hh|⟨_,rfl⟩
  · obtain ⟨hc,hf⟩ := mem_box.mp hh
    exact mem_box.mpr ⟨hc,fun _ hh ↦ (hf _ hh).trans (by decide)⟩
  exact axis_box _ (by decide)

theorem van {p : Row} (hp : p ∈ plain (pieces H 2)) (hi : i < 2) : p {2,i} = 0 := by
  obtain ⟨a,ha,rfl⟩ := plain_mem hp
  rw [delta]
  apply if_neg
  intro he
  subst a
  rcases piece.mp ha with h|⟨_,h⟩
  · exact lt_irrefl 2 ((mem_box.mp h).2 2 (by simp))
  have := (Multiset.eq_replicate.mp h).2 i (by simp)
  omega

theorem size (hk : 0 < k) (ht : k+1 ≤ coeff H k) (hu : coeff H k ≤ k+2) :
    Sized k (coeff H k) (plain (pieces H k)) := by
  have he : (pieces H k).card = coeff H k := by
    have hc : (box 2 k).card = k+1 :=
      (Fintype.card_coe _).symm.trans ((box_count _ _).trans (binary_monomials k))
    rw [pieces];split
    · rw [Finset.card_insert_of_notMem,hc];omega
      intro hm
      exact lt_irrefl 2 ((mem_box.mp hm).2 2 (Multiset.mem_replicate.mpr ⟨hk.ne',rfl⟩))
    omega
  exact he ▸ plain_size (fun a ha ↦ by
    rcases piece.mp ha with h|⟨_,rfl⟩
    · exact (mem_box.mp h).1
    exact pure_card _ _)

def base (H : HF) := place (place (lex H) 2 (plain (pieces H 2))) 3 (plain (pieces H 3))
def rows (H : HF) := extend H (base H) 3 (Line.pt 0)

section
variable (h : Shape H)
include h

theorem low : rows H 1 = plain (box 3 1) := by
  rw [rows,initial h.len (by decide),base,place,if_neg (by decide),place,
    if_neg (by decide),lex_first,h.first]

theorem second : rows H 2 = plain (pieces H 2) := by
  rw [rows,initial h.len (by decide),base,place,if_neg (by decide),place,if_pos rfl]

theorem third : rows H 3 = plain (pieces H 3) := by
  rw [rows,initial h.len le_rfl,base,place,if_pos rfl]

theorem layered : Layered H (lastDegree H) (join H (base H) 3 (Line.pt 0)) := by
  have hp := h.shape
  refine join_layered h.adm (by decide) (h.tail.trans (by decide)) ?_ _ ?_ ?_
  · have h₂ := lex_insert (H := H) (n := 3) h.adm (by decide : 2 ≤ 2)
      (show monomialCount 3 (2-1) ≤ coeff H (2-1) from h.first.ge)
      (size (H := H) (by decide : 0 < 2) (by omega) (by omega)) (fun _ ↦ hom)
    apply h₂.insert (size (by decide) (by change 4 ≤ coeff H 3;omega)
      (by change coeff H 3 ≤ 5;omega)) (fun _ hp ↦ (hom hp).1)
    intro p hm i
    rw [hull,place,if_pos rfl]
    obtain ⟨a,ha,rfl⟩ := plain_mem hm
    change a ∈ pieces H 3 at ha
    rcases piece.mp ha with ha|⟨hh,rfl⟩
    · obtain ⟨hs,hb⟩ := box_mem (delta_mem ha)
      exact in_box (R := fun k ↦ plain (pieces H k)) (full H 2) (hs.shifted _) (hb.shifted _)
    rw [← point_axis,point_shift _ (by decide : 0 < 2),point_axis]
    apply Submodule.smul_mem
    exact Submodule.subset_span (delta_mem (piece.mpr (.inr ⟨by omega,rfl⟩)))
  · intro i _
    rw [hull,base,place,if_pos rfl]
    exact in_box (R := fun k ↦ plain (pieces H k)) (full H 3)
      (point_support _ _) ((Line.active _ _).bound _)
  intro k q hk hq
  have := h.tail
  change q ≤ coeff H 4 at hq
  exact ⟨_,rfl,(Line.distinct 0 q).full (by rw [Fintype.card_fin];omega)⟩

theorem valid : Valid H (rows H) := (layered h).valid h.adm.wellFormed

def w : Fin 2 → W := ![{0,0,1},{0,1,1}]

theorem equal (k) (hk : 3 < k) {p : Row} (hp : p ∈ rows H k) (a : W) :
    p (a+w 0) = p (a+w 1) := by
  by_cases he : k ≤ lastDegree H
  · rw [rows,later he hk] at hp
    obtain ⟨i,rfl⟩ := hp
    have hu := i.isLt.trans_le ((tail h.adm (by decide : 0 < 4)
      (h.tail.trans (by decide)) hk).trans h.tail)
    change point (Line.pt 0 i.val) k (a+w 0) = point (Line.pt 0 i.val) k (a+w 1)
    have ht : ev (Line.pt 0 i.val) (w 0) = ev (Line.pt 0 i.val) (w 1) := by
      generalize i.val = l at hu ⊢
      interval_cases l <;> norm_num [ev,w,Line.pt,Line.t,axis]
    simp [point,atDeg,ev_add,ht,show (w 0).card = 3 by simp [w],
      show (w 1).card = 3 by simp [w]]
  rw [(valid h).cut _ (by omega) (by omega)] at hp
  contradiction

end

def coeffs (s : ℕ) := (Line.t s 2 : ℂ)
def pair (s : ℕ) : Row := delta {2,0} + coeffs s • delta {2,1}
def terms (s : ℕ) : Fin 2 → Row := ![pair s,(-1:ℂ) • pair s]
def data (H : HF) (s : ℕ) := changed (rows H) w (terms s)

variable {s t : ℕ}
variable {B : Model H (data H s)} {C : Model H (data H t)}
variable {u : Arrow B C} {A : Subst 3}

theorem bounded (s : ℕ) (j) : Supported 2 (terms s j) ∧ Bounded 3 (terms s j) := by
  have h0 := box_mem (delta_box (by simp : ({2,0} : W).card = 2)
    (by simp [fits] : fits 3 {2,0}))
  have h1 := box_mem (delta_box (by simp : ({2,1} : W).card = 2)
    (by simp [fits] : fits 3 {2,1}))
  have hs : Supported 2 (pair s) := h0.1.add (h1.1.smul _)
  constructor
  · fin_cases j
    · exact hs
    exact hs.smul _
  intro a ha
  have hv : pair s a = 0 := by
    rw [pair,Pi.add_apply,Pi.smul_apply,h0.2 _ ha,h1.2 _ ha,smul_zero,add_zero]
  fin_cases j <;> simp [terms,hv]

variable (h : Shape H)
include h
theorem change (s : ℕ) : Bend H (rows H) 2 3 w (terms s) := by
  refine ⟨valid h,(layered h).hom,le_rfl,by decide,
    by intro i;fin_cases i <;> simp [w],fun i ↦ (bounded _ i).1,?_,?_⟩
  · intro i j
    exact in_box (k := 1) (low h).ge ((bounded s i).1.shifted _) ((bounded s i).2.shifted _)
  intro k hk p hp a _
  rw [Fin.sum_univ_two,equal h k hk hp a]
  simp [terms]

theorem letters (B : Model H (data H s)) : B.letters 3 := (change h s).letters (low h) B

theorem first (s) : data H s 1 = plain (box 3 1) :=
  ((change h s).same (by decide) (by decide)).trans (low h)

theorem quad (s) : data H s 2 = plain (pieces H 2) :=
  ((change h s).same (by decide) (by decide)).trans (second h)

theorem cubic {p} (hp : Active 2 p) (C : Model H (data H t)) :
    ∃ L, C.Records L (bend w (terms t) (point p 3)) := by
  apply C.observer
  apply Bend.read_map
  exact read_box (k := 3) (by decide) (by rw [third h];exact full _ _)
    (point_support _ _) (hp.bound _)

theorem rel (B : Model H (data H s)) (hi : i < 2) :
    B.val {2,i} = pair s {2,i} • (B.val (w 0) - B.val (w 1)) := by
  have hx (p) (hp : p ∈ rows H 2) : p {2,i} = 0 := by
    rw [second h] at hp;exact van hp hi
  rw [(change h s).rel B (by simp : ({2,i} : W).card = 2) hx]
  simp [Bend.vector,Fin.sum_univ_two,terms,smul_sub,sub_eq_add_neg]
end HilbertModality.Rows.Mixed

namespace HilbertModality.Rows
open TopLayer

theorem Arrow.active {H : HF} {R S : System} {n : ℕ} {B : Model H R} {C : Model H S}
    {u : Arrow B C} {A : Subst n} (hu : u.Has A) (hb : B.letters n)
    (hs : S 1 = plain (Lex.box n 1)) {p : Point} (hp : Active n p) : Active n (act A p) := by
  obtain ⟨L,hL,hl⟩ := point_read hs hp C
  intro i hi
  rw [← action hu hL hl,hb _ hi,map_zero,map_zero]

theorem Arrow.eqn {H : HF} {R S : System} {n k : ℕ} {B : Model H R} {C : Model H S}
    {u : Arrow B C} {A : Subst n} (hu : u.Has A) (hr : Valid H R) (hk : 0 < k)
    {p : Point} (hp : point p k ∈ reads S) {a : W} (ha : a.card = k)
    (hv : ∀ f ∈ R k, f a = 0) : ev (act A p) a = 0 := by
  obtain ⟨f,hf,he⟩ := u.transport hu hr hk hp (fun _ hh ↦ point_support _ _ _ (by omega))
  rw [← pull_point A p ha,he _ ha]
  clear he
  induction hf using Submodule.span_induction with
  | mem f hf => exact hv _ hf
  | zero => rfl
  | add x y _ _ hx hy => simp [hx,hy]
  | smul b f _ hf => simp [hf]

namespace Mixed
variable {H : HF} {k i s t : ℕ}
variable {B : Model H (data H s)} {C : Model H (data H t)}
variable {u : Arrow B C} {A : Subst 3}
variable (h : Shape H)
include h

theorem quadRead {p : Point} (hp : Active 2 p) (t : ℕ) : point p 2 ∈ reads (data H t) :=
  read_box (by decide) (by rw [quad h];exact full _ _) (point_support _ _) (hp.bound _)

theorem plane (hu : u.Has A) {p : Point} (hp : Active 2 p) (hi : i < 2) :
    act A p 2 * act A p i = 0 := by
  have hv := Arrow.eqn hu (change h s).valid (by decide) (quadRead h hp t)
    (by simp : ({2,i} : W).card = 2) (by rw [quad h];exact fun _ hm ↦ van hm hi)
  simpa [ev] using hv

end Mixed
end HilbertModality.Rows
