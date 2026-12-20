import HilbertModality.RowCounting

/-! Lower bounds from a free graded layer and from deformations of an axis. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι : Type} {r n d : ℕ}

namespace Vary
section
variable {q t : ℕ}

theorem poly (i) (a : W) : PolyOn id (fun x : Coeff n d t ↦ family q x i a) := by
  rcases i with i|i
  · exact PolyOn.const id _
  exact free_poly _ _

theorem locus (n d q t) : ConstructibleSet (good n d q t) := by
  have h := (full_open (poly (n := n) (q := q) (t := t) (d := d)) d).constructible
  simpa [good] using h.compl

theorem variation (h : Shape H n d q t) :
    Vary H (good n d q t) (data H q) := by
  intro k hk he
  by_cases hkd : k = d
  · subst k
    exact Listable.range (family q) (by simp [h.rank]) poly (fun x _ ↦ (at_d h x).symm)
  apply fixed (fun x ↦ valid h) hk he
  intro x y
  rcases lt_or_gt_of_ne hkd with h'|h'
  · rw [data,data,initial h.len h'.le,initial h.len h'.le,place,place,if_neg hkd,if_neg hkd]
  rw [data,data,later he h',later he h']

end

open Lex
variable {q t : ℕ}

theorem lower_rank (h : Shape H n d q t)
    (hg : q + n*(n-q) + r ≤ t * (monomialCount n d - (q+t)) + 1) : ModalityAtLeast H r := by
  let w : Fin t × Box n d → W := fun i ↦ i.2.val
  have hw (i) : (w i).card = d := (mem_box.mp i.2.property).1
  let b := q + n*(n-q) + t*(q+t) - 1
  have hb : natDim (r+b) ≤ affineDim (good n d q t) := by
    have ht := h.depth
    rw [dim (by omega) h.bound,natDim_le_natDim]
    have hn := h.pos
    have h₁ : 0 < q + n*(n-q) := by
      by_cases hh : q = 0
      · simp [hh,Nat.mul_pos hn hn]
      omega
    unfold b
    have := Nat.mul_le_mul_left t h.bound
    rw [Nat.mul_sub t] at hg
    omega
  refine countRows (locus _ _ _ _) (fun x ↦ valid h) (variation h) hb ?_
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
end Vary

theorem vary_rank (ha : Admissible H) (hd : 2 ≤ d) (he : d ≤ lastDegree H)
    (hn : 0 < n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1)) (hq : coeff H (d+1) ≤ n)
    (ht : coeff H (d+1) ≤ d+1) (hr : coeff H (d+1) ≤ coeff H d)
    (hb : coeff H d ≤ monomialCount n d)
    (hg : coeff H (d+1) + n*(n-coeff H (d+1)) + r ≤
      (coeff H d - coeff H (d+1)) * (monomialCount n d - coeff H d) + 1) :
    ModalityAtLeast H r := by
  have h : Vary.Shape H n d (coeff H (d+1)) (coeff H d - coeff H (d+1)) :=
    ⟨ha,hd,he,hn,hu,hm,hq,ht,by omega,rfl,by omega⟩
  apply Vary.lower_rank h
  rwa [Nat.add_sub_of_le hr]

theorem four_count (hn : 4 ≤ n) : 4 + n*n ≤ monomialCount n 3 := by
  rw [monomialCount,← Nat.multichoose_eq]
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.multichoose_eq];decide
  | succ n hn ih =>
    have h : (n+1+1)*(n+1) = Nat.multichoose (n+1) 2 * 2 := by
      simpa [Nat.multichoose_eq] using Nat.succ_mul_choose_eq (n+1) 1
    rw [Nat.multichoose_succ_succ n 2]
    nlinarith only [ih,h,hn]

theorem many (hn : 4 ≤ n) (hd : 3 ≤ d) :
    4 + n*n ≤ monomialCount n d := by
  induction d, hd using Nat.le_induction with
  | base => exact four_count hn
  | succ d _ ih => exact ih.trans (monomial_step (by omega) _).le

theorem vary_two_ineq {q m D : ℕ} (hq : q ≤ n)
    (h₁ : n*n+2*q+2 ≤ D+n*q) (h₂ : q < m) (h₃ : m < D) :
    q + n*(n-q) + 2 ≤ (m-q)*(D-m) + 1 := by
  have hh : n*(n-q) + n*q = n*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hq]
  have hp : 1 ≤ m-q := by omega
  have hr : 1 ≤ D-m := by omega
  nlinarith only [show q+n*(n-q)+2 ≤ (m-q)+(D-m) by omega,hp,hr]

theorem drop_two (ha : Admissible H) (hd : 3 ≤ d) (he : d ≤ lastDegree H)
    (hn : 2 ≤ n) (hu : n ≤ embDim H)
    (hc : 3 ≤ n ∨ 5 ≤ d)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : coeff H (d+1) ≤ n) (ht : coeff H (d+1) ≤ d+1) (hr : coeff H (d+1) < coeff H d)
    (hb : coeff H d < monomialCount n d) (hx : n = 3 → d = 3 → d < lastDegree H) :
    ModalityAtLeast H 2 := by
  refine vary_rank ha (by omega) he (by omega) hu hm hq ht hr.le hb.le
    (vary_two_ineq hq ?_ hr hb)
  have h₂ := Nat.mul_le_mul_right (coeff H (d+1)) hn
  by_cases h : n = 2
  · subst n;rw [binary_monomials];omega
  by_cases h₀ : n = 3
  · subst n
    by_cases hd' : d = 3
    · subst d
      have := pos ha.wellFormed (by decide : 0 < 4) (hx rfl rfl)
      change 3*3 + 2*coeff H 4 + 2 ≤ 10 + 3*coeff H 4
      omega
    have h := higher_count (le_refl 3) (show 3 ≤ d-1 by omega)
    have hh := monomial_step (by decide : 2 ≤ 3) (d-1)
    rw [Nat.sub_add_cancel (by omega)] at hh
    omega
  have hh := many (by omega : 4 ≤ n) hd
  omega

section
variable {q m : ℕ}

theorem quad_drop_ineq_two (hn : 4 ≤ n) (hq : 1 ≤ q) (ht : q ≤ 3) (hm : 6 ≤ m)
    (hb : m + 2 ≤ monomialCount n 2) :
    q + n*(n-q) + 2 ≤ (m-q)*(monomialCount n 2-m) + 1 := by
  have hu := quad_twice n
  have hh : n*(n-q) + n*q = n*n := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have hp : 2 ≤ m-q := by omega
  have hr : 2 ≤ monomialCount n 2-m := by omega
  have ht' : 4*q ≤ n*q := Nat.mul_le_mul_right q hn
  have h₀ : q + n*(n-q) + 5 ≤ 2*((m-q)+(monomialCount n 2-m)) := by
    rw [Nat.mul_add n n 1,mul_one] at hu
    omega
  nlinarith only [h₀,hp,hr]

theorem quadratic_drop_two (ha : Admissible H) (he : 3 ≤ lastDegree H) (hn : 4 ≤ embDim H)
    (hm : 6 ≤ coeff H 2) (hb : coeff H 2 + 2 ≤ monomialCount (embDim H) 2)
    (hc : coeff H 3 ≤ 3) : ModalityAtLeast H 2 := by
  have hp := pos ha.wellFormed (by decide : 0 < 3) he
  exact vary_rank ha (by decide : 2 ≤ 2) (by omega) (by omega) le_rfl
    (by simp [monomialCount,embDim]) (hc.trans (by omega)) hc (hc.trans (by omega)) (by omega)
    (quad_drop_ineq_two hn hp hc hm hb)

theorem scalar_two (hn : 4 ≤ n) (hw : 4 ≤ m) (hm : m ≤ monomialCount n 2) :
    ModalityAtLeast [1,n,m,1] 2 := by
  rcases le_total n m with h|h
  · exact CubicForm.lower (by omega) h hm ((Nat.add_le_add_right
      (show 2 ≤ 4 by decide) _).trans (four_count hn))
  have hq : m ≤ monomialCount m 2 := by
    rw [show monomialCount m 2 = m + m.choose 2 by
      simp [monomialCount,Nat.choose_succ_succ]]
    omega
  exact modality_mono_embedding (L := [m,1]) (CubicForm.lower (by omega) le_rfl hq
    ((Nat.add_le_add_right (show 2 ≤ 4 by decide) _).trans (four_count hw))) h

end

section
variable {t : ℕ}

theorem mix_poly (w : ι → W) [Fintype ι] (a : W) :
    PolyOn id (fun x ↦ mix w x a) := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact PolyOn.sum (f := fun (x : ι → ℂ) i ↦ x i * delta (w i) a)
    fun i ↦ (PolyOn.coord id _).mul (.const _ _)

namespace AxisPatch
variable {R : System}

theorem variation (h : Seed H d R) {w : Fin t → W} (ha : ∀ x, Allowed d R (mix w x)) :
    Vary H Set.univ (fun x ↦ system H d R (mix w x)) := by
  intro k hk he
  rcases he.eq_or_lt with rfl|he
  · refine ⟨fun x ↦ atTop H (mix w x),?_,fun x _ ↦ (top_rows _ _ _ _).symm⟩
    intro i a
    simp only [atTop,Pi.add_apply]
    apply (PolyOn.const _ _).add
    by_cases hi : i.val = 0
    · simp only [if_pos hi]
      exact mix_poly _ _
    simp only [if_neg hi]
    exact .const _ _
  apply fixed (fun x _ ↦ valid h (ha x)) hk he.le
  intro x y
  simp [system,stop,place,he.ne,he.le]

end AxisPatch

end

namespace AxisPatch
open Lex
variable {R : System} {t : ℕ}

theorem lower_rank (h : Seed H d R)
    (hu : n ≤ embDim H) (hq : coeff H d ≤ n)
    (w : Fin t → W) (hi : Function.Injective w)
    (hw : ∀ i, w i ∈ box n d) (he : ∀ i, Good (coeff H d) d (w i))
    (ha : ∀ x, Allowed d R (mix w x))
    (hg : coeff H d + n*(n-coeff H d) + r ≤ t) : ModalityAtLeast H r := by
  have hd := h.depth
  have hp := pos h.adm.wellFormed (show 0 < d by omega) h.len.le
  refine countRows constructible_univ (fun x _ ↦ valid h (ha x)) (variation h ha)
    (k := coeff H d + n*(n-coeff H d)) ?_ ?_
  · rw [Extra.univ_dim,Fintype.card_fin,natDim_le_natDim];omega
  intro y _ C
  refine ⟨Sparse.image n (coeff H d) w (fun _ : Unit ↦ mix w y) (fun _ ↦ ()),?_,?_⟩
  · simpa using Sparse.dimension (by omega : 0 < n) hq (by omega : 0 < d) w
      (fun i ↦ (he i).1) (fun _ : Unit ↦ mix w y) (fun _ ↦ ())
  intro x _ B u
  obtain ⟨A,hA⟩ := u.matrix (letters h (ha _) B) (letters h (ha _) C)
  obtain ⟨c,hc⟩ := invariant h (ha x) (ha y) hA
  refine ⟨part hu A,fun _ ↦ c^d,Arrow.sparse hA (valid h (ha _)) hd (mid h _) (mid h _) hu,?_⟩
  intro i
  simp only [Fintype.sum_unique]
  rw [← mix_at hi x i,hc _ (he i),
    restrict_pull A hu _ (mem_box.mp (hw i)).2 _ (mix_box y hw).2]
  rfl

theorem box_rank (ha : Admissible H) (hd : 2 ≤ d) (he : d < lastDegree H)
    (hu : n ≤ embDim H) (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : coeff H d ≤ n) (ht : coeff H d ≤ d)
    (hg : coeff H d + (n-1) + (coeff H d + n*(n-coeff H d)) + r ≤ monomialCount n d) :
    ModalityAtLeast H r := by
  have hp := pos ha.wellFormed (by omega : 0 < d) he.le
  have hc := lex_cover (by omega : 0 < d-1) hm
  have h : Seed H d (lex H) :=
    ⟨ha,hd,he,hq.trans hu,ht,lex_layered ha _,lex_first H,by
      intro i hi
      rw [point_axis]
      exact Submodule.subset_span (hc (delta_mem (axis_box _ (hi.trans_le hq))))⟩
  obtain ⟨w,hw,hw'⟩ := choose_words hp (by omega : 0 < n)
    (show coeff H d + (n-1) + (coeff H d + n*(n-coeff H d) + r) ≤ monomialCount n d by omega)
  have hw'' := fun i ↦ (hw' i).1
  refine lower_rank h hu hq w hw hw'' (fun i ↦ (hw' i).2) ?_ (by omega)
  intro x
  obtain ⟨hs,hb⟩ := mix_box x hw''
  refine ⟨hs,fun i ↦ in_box hc ?_ (hb.shifted _)⟩
  have hs' : Supported (d-1+1) (mix w x) := by rwa [Nat.sub_add_cancel (by omega)]
  exact hs'.shifted _

end AxisPatch

theorem plateau_two (ha : Admissible H) (hd : 3 ≤ d) (he : d < lastDegree H)
    (hn : 2 ≤ n) (hu : n ≤ embDim H)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hq : coeff H d ≤ n) (ht : coeff H d ≤ d)
    (hc : 3 ≤ n ∨ 6 ≤ d) (hx : n = 3 → d = 3 → 3 ≤ coeff H d) :
    ModalityAtLeast H 2 := by
  apply AxisPatch.box_rank ha (by omega) he hu hm hq ht
  have hp := pos ha.wellFormed (show 0 < d by omega) he.le
  have hh : n*(n-coeff H d) + n*coeff H d = n*n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hq]
  have h₀ : n + 2*coeff H d ≤ n*coeff H d + 2 := by nlinarith only [hp,hn]
  by_cases hb : n = 2
  · subst n;rw [binary_monomials];omega
  by_cases hb : n = 3
  · subst n
    by_cases h : d = 3
    · subst d
      have := hx rfl rfl
      rw [show monomialCount 3 3 = 10 from rfl]
      omega
    have ht : 15 ≤ monomialCount 3 d := by
      have h4 : 4 ≤ d := by omega
      exact (strictMono_nat_of_lt_succ (monomial_step (show 2 ≤ 3 by decide))).monotone h4
    omega
  have := many (show 4 ≤ n by omega) hd
  omega
end HilbertModality.Rows
